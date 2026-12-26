"""Gateway core: tokens, workspaces, safe file access, sandboxed jobs, git, Beam sessions, bank client.

The gateway runs as cascade-gw. It never executes research code itself: every Lean/Lab/Python execution goes
through `sudo cascade-job`, which sandboxes it as the workspace's own user. Workspace trees are treated as
hostile input: file access refuses symlinks at every path component, and git runs with an explicit,
gateway-private git directory and hooks/fsmonitor disabled, so nothing written by research code can make the
gateway execute it.
"""
from __future__ import annotations

import asyncio, contextvars, datetime, errno, fcntl, hashlib, hmac, json, os, re, secrets, shutil, socket, stat, subprocess, tempfile, threading, time, uuid
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path

from . import hold as H

ROOT = Path(os.environ.get("CASCADE_ROOT", "/srv/cascade"))
STATE = Path(os.environ.get("CASCADE_GW_STATE", ROOT / "state/gateway"))
WS_ROOT = ROOT / "workspaces"
MOUNTS = ROOT / "mounts"
FOUNDATIONS = ROOT / "shared/foundations"
DIRECTORY = ROOT / "shared/directory"
MIRROR = ROOT / "shared/mirror/repo.git"
REPO_SNAPSHOT = Path(os.environ.get("CASCADE_REPO_SNAPSHOT", "/opt/cascade/src"))
BANK_SOCK = os.environ.get("CASCADE_BANK_SOCKET", "/run/cascade-bank/bank.sock")
JOB_CMD = os.environ.get("CASCADE_JOB_CMD", "sudo -n /usr/local/sbin/cascade-job").split()
REPO_URL = os.environ.get("CASCADE_REPO_URL", "https://github.com/WillWhittakerDHP/Cascade-Development-Environment")
PROTECTED_BRANCHES = {"main"}
WS_RE = re.compile(r"^[a-z0-9][a-z0-9-]{0,30}$")
BRANCH_RE = re.compile(r"^(?!.*\.\.)(?!/)[A-Za-z0-9._/-]{1,120}(?<!/)$")
# Permissions, separately grantable (tokens and OAuth). `research` is shorthand for the first four.
SCOPES = ("inspect", "source", "experiment", "lean", "bank", "memory", "library", "lessons", "ops", "release", "admin",
          "research")
RESEARCH = {"inspect", "source", "experiment", "lean"}
SCOPE_DESCRIPTIONS = {
    "inspect": "search and inspect Cascade and Mathlib declarations, dependencies and versions (read-only)",
    "source": "read Cascade source and exposition of registered releases and historical versions (read-only)",
    "experiment": "run the Laboratory's instruments (CascadeLab) and Python experiments in sandboxed workspaces",
    "lean": "create workspaces, write files, elaborate Lean, use Lean Beam, publish branches",
    "bank": "draw from, open, add to and annotate the living case bank",
    "library": "search, read and register publications in CascadeLibrary",
    "memory": "commissions and their participants, reviews of declarations and first readings",
    "lessons": "issue and revoke lesson invitations and read readers' feedback (the Owner's)",
    "ops": "reach the operations tools (Cascade Ops); what each connection may do there is granted separately, by the "
           "Owner (access.py)",
    "release": "publish Cascade branches (candidate/*, port/*) from release workspaces (offered only to the Owner "
               "signed in on the approval page, or by cascade-admin: a token, or a connect code made with --release)",
    "admin": "server administration (never granted through OAuth)",
}
MAX_FILE = 2_000_000
PROTECTED_MARKERS = (b"CASCADELAB-READER-PACKET-1", b"CASCADELAB-BANK-SNAPSHOT-1", b"Cascade_Gen9_Case_Bank_Companion")


try:  # tool failures must reach the agent with their text; the MCP SDK hides any other exception's message
    from mcp.server.mcpserver.exceptions import ToolError as _ToolBase
except ImportError:  # pragma: no cover - CLI-only installs
    _ToolBase = Exception


# One rule for every request id the server takes (bank, library, commissions, reviews), stated once here and
# appended to every tool that takes one (app.document_request_ids). The services enforce the same pattern.
REQUEST_ID_RE = re.compile(r"^[A-Za-z][A-Za-z0-9._-]{5,63}$")
REQUEST_ID_RULE = ("Request ids (`request_id`, and a draw's id wherever one is named: `batch`, `evidence`): 6-64 characters of [A-Za-z0-9._-], starting with a letter, e.g. "
                   "b3a14-critic-001. Optional `request_id`s are generated when omitted and returned; retrying with "
                   "the same id after an interruption never repeats the write, and reusing an id for a different "
                   "call is refused.")


class GatewayError(_ToolBase):
    status = 400


class Forbidden(GatewayError):
    status = 403


class NotFound(GatewayError):
    status = 404


def now():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def atomic_json(path: Path, obj):
    tmp = path.with_name(f".{path.name}.{os.getpid()}.{uuid.uuid4().hex[:8]}.tmp")   # unique per writer, threads too
    with open(tmp, "w") as f:
        json.dump(obj, f, indent=1)
        f.flush(); os.fsync(f.fileno())
    os.replace(tmp, path)


STORE_LOCKS = STATE / "locks" / "store"


@contextmanager
def store_lock(name: str, timeout: float = 15.0):
    """Hold the exclusive, cross-process lock for one state file across a read-modify-write.

    atomic_json makes each write whole; it does nothing about two writers that both read, both modify their own
    copy and both write. The gateway serves from a single uvicorn worker, so its own handlers cannot interleave —
    but `cascade-admin` and the deploy and e2e scripts mutate the same files from their own processes (`token
    create`, `token revoke`, `connect-code`, `disconnect`, all through the `gw()` helper). Without this lock the
    later writer writes back a snapshot taken before the earlier one's change and silently discards it, which for
    tokens.json and oauth.json means a client's live credential vanishing from the server while the client still
    holds it. Every read-modify-write of those files takes this lock.

    Lock order, where more than one is needed, is always oauth, tokens, access (see oauth._issue, oauth.revoke, access._txn).
    """
    STORE_LOCKS.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(STORE_LOCKS / f"{name}.lock", os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW, 0o600)
    try:
        deadline = time.monotonic() + timeout
        while True:
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except OSError:
                if time.monotonic() >= deadline:
                    raise GatewayError(f"the {name} store stayed locked for {timeout:g}s; try again")
                time.sleep(0.01)
        yield
    finally:
        try:
            fcntl.flock(fd, fcntl.LOCK_UN)
        finally:
            os.close(fd)


# ----------------------------------------------------------------------------------------------- tokens
# Tokens are random 256-bit secrets shown once at creation; only their SHA-256 is stored.

def _tokens_path():
    return STATE / "tokens.json"


def load_tokens():
    p = _tokens_path()
    return json.loads(p.read_text()) if p.exists() else {}


def create_token(name: str, scopes: list[str], ttl: int | None = None, kind: str = "static", client_id=None,
                 owner: bool = False, family: str | None = None):
    """owner=True: an Owner token or connection (cascade-admin token create … --owner, connect-code --owner). Only
    these (and admin tokens, which the Owner creates on the server) may do what is the Owner's alone over MCP, e.g.
    library delivery decisions."""
    if not re.match(r"^[A-Za-z0-9._:-]{1,64}$", name):
        raise GatewayError("token name: 1-64 of [A-Za-z0-9._:-]")
    if not scopes or any(s not in SCOPES for s in scopes):
        raise GatewayError(f"scopes must be from {SCOPES}")
    with store_lock("tokens"):
        toks = load_tokens()
        tid = "t" + secrets.token_hex(4)
        secret = f"cgw_{tid}_{secrets.token_urlsafe(32)}"
        toks[tid] = {"name": name, "scopes": sorted(set(scopes)), "sha256": hashlib.sha256(secret.encode()).hexdigest(),
                     "created_at": now(), "revoked_at": None, "kind": kind, "client_id": client_id,
                     "owner": bool(owner), "family": family,
                     "expires_at": (time.time() + ttl) if ttl else None}
        if kind == "oauth":   # keep the store small: drop expired OAuth access tokens
            toks = {k: v for k, v in toks.items() if not (v.get("kind") == "oauth" and v.get("expires_at")
                                                          and v["expires_at"] < time.time() - 86400)}
        atomic_json(_tokens_path(), toks)
        os.chmod(_tokens_path(), 0o600)
        return tid, secret


def revoke_token(tid: str):
    with store_lock("tokens"):
        toks = load_tokens()
        if tid not in toks:
            raise NotFound("no such token")
        toks[tid]["revoked_at"] = now()
        atomic_json(_tokens_path(), toks)


def revoke_family(family: str) -> int:
    """Revoke every access token issued under one refresh-token family (oauth.reuse detection). Returns the count."""
    if not family:
        return 0
    with store_lock("tokens"):
        toks = load_tokens()
        hit = [t for t, v in toks.items() if v.get("family") == family and not v.get("revoked_at")]
        for t in hit:
            toks[t]["revoked_at"] = now()
        if hit:
            atomic_json(_tokens_path(), toks)
        return len(hit)


@dataclass
class Principal:
    token_id: str
    name: str
    scopes: list
    owner: bool = False
    connection: str = ""      # what grants belong to: the OAuth family, or a static token's own id (access.py)

    @property
    def is_owner(self) -> bool:
        """The Owner's own connection (issued with --owner) or an admin token (created by the Owner on the server)."""
        return bool(self.owner) or "admin" in self.scopes


def authenticate(header: str | None) -> Principal | None:
    if not header or not header.startswith("Bearer "):
        return None
    secret = header[7:].strip()
    m = re.match(r"^cgw_(t[0-9a-f]{8})_", secret)
    if not m:
        return None
    rec = load_tokens().get(m[1])
    if not rec or rec.get("revoked_at") or (rec.get("expires_at") and rec["expires_at"] < time.time()):
        return None
    if not hmac.compare_digest(rec["sha256"], hashlib.sha256(secret.encode()).hexdigest()):
        return None
    return Principal(m[1], rec["name"], rec["scopes"], bool(rec.get("owner")),
                     (rec.get("family") or "") if rec.get("kind") == "oauth" else m[1])


def has(p: Principal, scope: str):
    return scope in p.scopes or "admin" in p.scopes or (scope in RESEARCH and "research" in p.scopes)


# An investigator's call reaches the present: the adopted foundation, the current corpus and the work of the commission
# it names (present.py). ENGINEERING is set for the calls of a connection with release or operations work to do.
ENGINEERING: contextvars.ContextVar[bool] = contextvars.ContextVar("cascade_engineering", default=False)


def engineering(p: Principal | None) -> bool:
    return p is not None and any(has(p, s) for s in ("ops", "release"))


def require(p: Principal, scope: str):
    if scope == "research":       # legacy callers: any research-side permission
        if not any(has(p, s) for s in RESEARCH):
            raise Forbidden("token lacks research permissions")
        return
    if not has(p, scope):
        raise Forbidden(f"token lacks the '{scope}' scope")


# ------------------------------------------------------------------------------------------ foundations

def versions():
    return json.loads((REPO_SNAPSHOT / "VERSIONS.json").read_text())


def _cv():
    import importlib.util
    spec = importlib.util.spec_from_file_location("cascade_versions", REPO_SNAPSHOT / "scripts/cascade_versions.py")
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
    return m


def ordinary_build_name(release=None):
    cv = _cv()
    return cv.ordinary_build(release, cv.load(REPO_SNAPSHOT))["name"]


def foundation_identity(build_name: str):
    if not re.match(r"^[A-Za-z0-9][A-Za-z0-9.+-]{0,90}$", build_name or ""):
        raise GatewayError("invalid build name")
    p = FOUNDATIONS / build_name / "identity.json"
    if not p.exists():
        raise NotFound(f"build {build_name} is not present on this server")
    return json.loads(p.read_text())


def build_currency(m: dict) -> dict | None:
    """Whether a workspace's pinned build is still the one ordinary work uses. None when it is (or for release
    workspaces, whose toolchain is their branch's own); otherwise a notice for every tool result from that workspace.

    Workspaces keep the build they were created on, so after an adoption a check in an older workspace still passes,
    against the older build. This makes that visible; it changes nothing about what runs."""
    if (m.get("kind") or "research") != "research" or not m.get("foundation"):
        return None
    try:
        current = ordinary_build_name()
        active = versions()["cascade"]["active_release"]
    except Exception:
        return None
    if m["foundation"] == current:
        return None
    deliberate = m.get("pinned") == "explicit"
    return {"current": False, "workspace_build": m["foundation"], "workspace_release": m.get("release"),
            "ordinary_build": current, "active_release": active, "pinned": m.get("pinned") or "ordinary (at creation)",
            "notice": (f"This workspace is pinned to {m['foundation']}; ordinary work now uses {current} "
                       f"(release {active}). Results here are checked against {m['foundation']}, not the current "
                       "build. " + ("It was created on that build on purpose; if that purpose still holds, ignore "
                                    "this. Otherwise d" if deliberate else "D")
                       + "on't extend it or port its files here: report them to your lead for the migration "
                         "assistant, and continue in a workspace on the current build.")}


def stamp_currency(ws: str, result):
    """Add `build_currency` to a dict result from a workspace whose build is no longer the ordinary one."""
    if not isinstance(result, dict):
        return result
    try:
        cur = build_currency(get_ws(ws))
    except (NotFound, GatewayError):
        cur = None
    if cur:
        result["build_currency"] = cur
    return result


def foundations_summary():
    v = versions()["cascade"]
    out = {"active_release": v["active_release"], "ordinary_build": ordinary_build_name(), "releases": {}, "builds": {}}
    if v.get("transition"):
        out["transition"] = v["transition"]           # an open move between releases: what is still on the old one
    for ver, rel in v["releases"].items():
        out["releases"][ver] = {k: rel.get(k) for k in ("status", "source", "repository", "tag", "builds")}
        if rel.get("superseded_by"):
            out["releases"][ver]["superseded_by"] = rel["superseded_by"]
    for name, spec in v["builds"].items():
        try:
            ident = foundation_identity(name)
            out["builds"][name] = {"registry_status": spec["status"], "server_build": ident["build_id"],
                                   "server_status": ident["status"], "lean": ident.get("lean_version"),
                                   "failed_modules": ident.get("failed_modules")}
        except NotFound:
            out["builds"][name] = {"registry_status": spec["status"], "server_status": "not built here"}
    return out


# ------------------------------------------------------------------------------------------- workspaces

def ws_meta_path(ws):
    return STATE / "workspaces" / f"{ws}.json"


def ws_gitdir(ws):
    return STATE / "git" / f"{ws}.git"


def check_ws_id(ws):
    if not isinstance(ws, str) or not WS_RE.fullmatch(ws):
        raise GatewayError("workspace id: lowercase letters, digits and '-', 1-31 characters")


def get_ws(ws, principal: Principal | None = None):
    check_ws_id(ws)
    p = ws_meta_path(ws)
    if not p.exists():
        raise NotFound(f"no workspace {ws}")
    m = json.loads(p.read_text())
    if m.get("retired_at"):
        raise NotFound(f"workspace {ws} is retired")
    return m


ATLAS_PAGE = "Atlas/app/index.html"


def lean_ws(ws):
    """A workspace that works on Lean. A draft of the Atlas page is not one: it holds the page, and nothing else is put in it."""
    m = get_ws(ws)
    if m.get("base") == "atlas":
        raise GatewayError(f"{ws} is a draft of the Atlas page: {ATLAS_PAGE} is edited in it, previewed, and taken with atlas_accept")
    return m


def list_ws():
    d = STATE / "workspaces"
    out = []
    for p in sorted(d.glob("*.json")) if d.exists() else []:
        m = json.loads(p.read_text())
        if m.get("system"):
            continue
        out.append({k: m.get(k) for k in ("ws", "kind", "branch", "release", "foundation", "build_id", "toolchain",
                                          "created_by", "created_at", "last_used_at", "retired_at", "commission")})
        out[-1]["kind"] = out[-1]["kind"] or "research"
        cur = None if m.get("retired_at") else build_currency(m)
        out[-1]["current_build"] = cur is None
        if cur:
            out[-1]["build_currency"] = cur
    return out


WS_LIST_LIMIT = 50
WS_LIST_MAX = 500
COMPACT = ("ws", "kind", "branch", "foundation", "current_build", "last_used_at", "commission")


def list_ws_page(commission=None, name_prefix=None, current_build=None, limit=WS_LIST_LIMIT, offset=0, full=False):
    """workspace_list for investigators: filtered, paged, compact by default. Live workspaces come first,
    most recently used first; retired ones follow. `full` gives each entry as list_ws() has it."""
    if not isinstance(limit, int) or isinstance(limit, bool) or not 1 <= limit <= WS_LIST_MAX:
        raise GatewayError(f"limit: 1–{WS_LIST_MAX}")
    if not isinstance(offset, int) or isinstance(offset, bool) or offset < 0:
        raise GatewayError("offset: 0 or more")
    if current_build is not None and not isinstance(current_build, bool):
        raise GatewayError("current_build: true, false, or omit it")
    rows = [r for r in list_ws() if r.get("commission") == commission] if commission else list_ws() if ENGINEERING.get() else []
    if name_prefix:
        rows = [r for r in rows if r["ws"].startswith(name_prefix)]
    if current_build is not None:
        rows = [r for r in rows if not r.get("retired_at") and r["current_build"] is current_build]
    live = sorted((r for r in rows if not r.get("retired_at")), key=lambda r: (r.get("last_used_at") or "", r["ws"]),
                  reverse=True)
    gone = sorted((r for r in rows if r.get("retired_at")), key=lambda r: (r["retired_at"], r["ws"]), reverse=True)
    rows = live + gone
    page = rows[offset:offset + limit]
    if not full:
        page = [{k: r.get(k) for k in COMPACT} | ({"retired_at": r["retired_at"]} if r.get("retired_at") else {})
                for r in page]
    nxt = offset + limit if offset + limit < len(rows) else None
    return {"total": len(rows), "live": len(live), "offset": offset, "limit": limit, "next_offset": nxt,
            "workspaces": page,
            **({"more": f"{len(rows) - offset - len(page)} more: pass offset={nxt}, or narrow with name_prefix, "
                        "commission or current_build"} if nxt is not None else {})}


def git(ws, *args, check=True, env_extra=None, input=None, bare_dir=None):
    gd, wt = ws_gitdir(ws), WS_ROOT / ws / "repo"
    env = {"PATH": "/usr/bin:/bin", "HOME": str(STATE), "GIT_CONFIG_NOSYSTEM": "1", "GIT_TERMINAL_PROMPT": "0",
           "LANG": "C.UTF-8", **(env_extra or {})}
    repo = [f"--git-dir={bare_dir}"] if bare_dir else [f"--git-dir={gd}", f"--work-tree={wt}"]
    argv = ["git", *repo, "-c", "core.hooksPath=/dev/null", "-c",
            "core.fsmonitor=false", "-c", "protocol.file.allow=never", "-c", f"safe.directory={wt}",
            "-c", "core.symlinks=true", *args]
    try:
        p = subprocess.run(argv, cwd=STATE, env=env, capture_output=True, text=True, input=input, timeout=600)
    except subprocess.TimeoutExpired as exc:
        raise GatewayError(f"git {args[0]} timed out") from exc
    if check and p.returncode:
        raise GatewayError(f"git {args[0]} failed: {(p.stderr or p.stdout)[-1200:]}")
    return p.stdout


def job_cmd(*args):
    return [*JOB_CMD, *args]


def prepare_checkout(ws, gd, repo_url, branch, base, research, fixed_base=False, as_is=False):
    """Resolve the checkout in a temporary bare repository before allocating host resources. A research workspace,
    or one made with fixed_base (a Mode B probe), may start at an exact commit; fixed_base also allows a tag as
    `tag:<name>` (e.g. tag:v1.0.1, an adopted release). An existing branch is resumed, except by a draft of
    the Atlas page, which always starts from that branch's tip. Unless `as_is`, one that stands on
    a commit of main investigators are not served comes forward instead: `bring_forward`, on <branch>-current.
    Returns the start, whether the branch exists at the origin, the branch, and what `bring_forward` left behind."""
    def run(*args):
        return git(ws, *args, bare_dir=gd)

    run("init", "-q", "--bare")
    run("remote", "add", "origin", repo_url)
    pinned = (research or fixed_base) and re.fullmatch(r"[0-9a-f]{40}", base)
    tag = base.removeprefix("tag:") if fixed_base and base.startswith("tag:") else None
    if tag is not None and not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._+-]{0,80}", tag):
        raise GatewayError(f"invalid tag {tag!r}")
    ref = base if pinned else f"+refs/tags/{tag}:refs/tags/{tag}" if tag else \
        f"+refs/heads/{base}:refs/remotes/origin/{base}"
    # The mirror is refreshed only by deploys; the atlas page changes between them (atlas.py), so its drafts start
    # from GitHub's tip.
    # A research workspace starts as the tree of one commit: no earlier commit, tag or other branch comes with it.
    # A page draft and a release checkout keep what their own tools (atlas_accept's replay, a release diff) compare.
    one = research and base != "atlas"
    depth = ("--depth=1", "--no-tags") if one else ("--depth=50",)
    stores = [MIRROR] if one else []
    if pinned:
        stores.append(REPO_SNAPSHOT / ".git")
    for db in stores:
        if db.is_dir():
            try:
                run("-c", "protocol.file.allow=always", "fetch", "-q", *depth, db.as_uri(), ref)
                break
            except GatewayError:
                continue
    else:
        run("fetch", "-q", *depth, "origin", ref)
    start = base if pinned else f"refs/tags/{tag}^{{commit}}" if tag else f"refs/remotes/origin/{base}"
    if pinned and run("rev-parse", "--verify", "FETCH_HEAD^{commit}").strip() != base:
        raise GatewayError("the fetched object is not the requested commit")
    def resume(name):
        result = subprocess.run(["git", "ls-remote", "--exit-code", "--heads", repo_url, f"refs/heads/{name}"],
                                capture_output=True, timeout=60)
        if result.returncode not in (0, 2):
            raise GatewayError("could not check the workspace branch at its origin; retry creation")
        if result.returncode or name == base:
            return result.returncode == 0, None
        run("fetch", "-q", *(["--no-tags"] if one else []), "--depth=50", "origin", f"+refs/heads/{name}:refs/remotes/origin/{name}")
        return True, run("rev-parse", "--verify", f"refs/remotes/origin/{name}^{{commit}}").strip()

    # An existing branch can be resumed, but cannot override a requested historical pin.
    (exists, tip), left = resume(branch) if base != "atlas" else (False, None), None
    if tip and pinned and tip != base:
        raise GatewayError("the existing branch differs from the pinned base; choose a new workspace branch")
    if tip and one and not as_is and not served(stood := main_base(ws, tip, bare_dir=gd)):
        old, branch = branch, branch + "-current"
        exists, forward = resume(branch)
        if forward and not served(main_base(ws, forward, bare_dir=gd)) or not forward and (stood is None or base != "main"):
            raise GatewayError(f"{old} does not stand on a commit of main that is served; give `branch` another name of your commission's")
        tip, left = (forward, None) if forward else bring_forward(ws, tip, stood, run("rev-parse", start).strip(), old, bare_dir=gd)
        run("update-ref", "-d", f"refs/remotes/origin/{old}")
        run("update-ref", f"refs/heads/{branch}", tip)
        (gd / "FETCH_HEAD").unlink(missing_ok=True)
        run("repack", "-adq")
        run("prune", "--expire=now")
    if tip:
        start = tip
        if one:
            trim(ws, bare_dir=gd)
    return start, exists, branch, left


# Prose of past work that the current tree still holds. A research workspace's checkout leaves it out; what is Lean,
# evidence or a program stays. Git keeps the entries, so a commit from the workspace does not delete them.
PAST = ("COMMISSIONS", "RECOVERIES", "RESEARCH", "sources", "CascadeLab/INVESTIGATIONS", "CascadeServer/proposals",
        "CascadeMemory/recovery")
PROSE = (".md", ".txt", ".log", ".out", ".zip", ".tex", ".html", ".pdf")


def leave_out_prose(ws, lessons=False, page=False):
    """`lessons`: the workspace is a teacher's, whose checkout has Lessons/. `page`: a draft of the Atlas page has the page alone."""
    f = ws_gitdir(ws) / "info" / "sparse-checkout"
    f.parent.mkdir(exist_ok=True)
    f.write_text(f"/{ATLAS_PAGE}\n" if page else "/*\n" + ("" if lessons else "!/Lessons/\n") + "".join(f"!/{d}/**/*{x}\n" for d in PAST for x in PROSE))
    git(ws, "config", "core.sparseCheckout", "true")
    git(ws, "config", "core.sparseCheckoutCone", "false")


def on_main(branch="main"):
    """The commits of the development repository's main, or of another branch, from the server's mirror ({} when there is none)."""
    if not MIRROR.is_dir():
        return set()
    out = git("mirror", "-c", f"safe.directory={MIRROR}", "rev-list", f"refs/heads/{branch}", bare_dir=MIRROR, check=False)
    return set(out.split())


def served(commit):
    """Whether investigators are given this commit of main: its own register of directories says so (ci/tree.json)."""
    if commit and commit not in _SERVED:
        try:
            if json.loads(git("mirror", "-c", f"safe.directory={MIRROR}", "show", f"{commit}:ci/tree.json", bare_dir=MIRROR, check=False)).get("served") is True:
                _SERVED.add(commit)
        except ValueError:
            pass
    return commit in _SERVED


_SERVED = set()
# What a branch that stands on another tree brings to the current one: Lean, instruments and data, wherever they lie;
# of the places of past work, the Lean and the programs alone.
CARRIED = re.compile(r"(?!Lessons/)(?:.*\.(?:lean|py|sql)|(?!(?:" + "|".join(map(re.escape, PAST)) + r")/).*\.(?:json|jsonl|json\.gz|toml|csv|tsv))")


def bring_forward(ws, tip, stood, main, branch, bare_dir=None):
    """A commit on `main` with the CARRIED files that work standing on the commit `stood` of main wrote or changed. What
    main has changed since is merged with it, in the file's place on main if main moved it; where the two overlap, or main
    removed the file, main's stands. Returns the commit and the files left so."""
    def run(*args, **kw):
        return git(ws, *args, bare_dir=bare_dir, **kw)

    def tree(c):
        return {p: e.split() for e, p in (x.split("\t", 1) for x in run("ls-tree", "-rz", c).split("\0") if x)}

    merged, *clash = run("-c", "merge.directoryRenames=false", "merge-tree", "--write-tree", "--no-messages", "-z",
                         f"--merge-base={stood}", main, tip, check=False).split("\0")
    if not re.fullmatch(r"[0-9a-f]{40}", merged):
        raise GatewayError(f"{branch} could not be merged with main; nothing was changed")
    clash, now_ = {x.split("\t", 1)[1] for x in clash if x}, tree(main)
    mine = {p: e for p, e in tree(merged).items() if p not in clash and e != now_.get(p) and e[1] == "blob" and e[0] != "120000" and CARRIED.fullmatch(p)}
    left = sorted(p for p in clash if CARRIED.fullmatch(p))
    index = {"GIT_INDEX_FILE": str(Path(bare_dir or ws_gitdir(ws)) / "forward.index")}
    try:
        run("read-tree", main, env_extra=index)
        run("update-index", "-z", "--add", "--index-info", env_extra=index, input="".join(f"{e[0]} {e[2]}\t{p}\0" for p, e in mine.items()))
        made = run("write-tree", env_extra=index).strip()
    finally:
        Path(index["GIT_INDEX_FILE"]).unlink(missing_ok=True)
    if not mine:
        return main, left
    return run("-c", "user.name=Cascade Lab", "-c", "user.email=cascade-lab@users.noreply.github.com", "commit-tree", made, "-p", main,
               "-m", f"Bring {branch} to the current corpus").strip(), left


def renew(ws, m):
    """A live workspace that stands on a commit of main investigators are not served, put on the current one in place, with
    what is not committed too. The tree it had is bundled first (`hold_commits`); `workspace_status` names the files left
    as main has them."""
    stood = main_base(ws, "HEAD")
    if served(stood):
        return
    if stood is None:
        raise GatewayError(f"{ws} stands on no commit of main, so its own work cannot be told from main's; nothing was changed")
    git(ws, "-c", "protocol.file.allow=always", "fetch", "-q", "--depth=1", "--no-tags", MIRROR.as_uri(), "+refs/heads/main:refs/remotes/origin/main")
    main = git(ws, "rev-parse", "refs/remotes/origin/main").strip()
    if not served(main):
        raise GatewayError("the server's mirror does not have a main that investigators are served")
    git(ws, "add", "-A", "--sparse")
    was = git(ws, "-c", "user.name=Cascade Lab", "-c", "user.email=cascade-lab@users.noreply.github.com", "commit-tree",
              git(ws, "write-tree").strip(), "-p", "HEAD", "-m", "The workspace before it was renewed").strip()
    tip, left = bring_forward(ws, was, stood, main, m["branch"])
    branch = m["branch"] + "-current"
    git(ws, "checkout", "-q", "-f", "-B", branch, tip)
    git(ws, "update-ref", "-d", "refs/heads/" + m["branch"])
    git(ws, "reflog", "expire", "--expire=now", "--all", check=False)
    hold_commits(ws)
    _mark(ws, branch=branch, base="main", head_at_creation=main, changed_on_main_since=left or None)


HELD = STATE / "held-commits"             # bundles: what a cut would have destroyed, with nothing serving it


def at_work(ws):
    """Whether a job of this workspace runs or waits, as this process or the last gateway to serve knows it."""
    if any(t.ws == ws for t in (*ADMISSION.running.values(), *ADMISSION.waiting)):
        return True
    jobs = ADMISSION.before if ADMISSION.publishing else ADMISSION.published()          # another process: present_stores.py
    return any(subprocess.run([*UNIT_ACTIVE, f"cascade-job-{j['job']}.service"], capture_output=True).returncode == 0
               for j in jobs if j.get("workspace") == ws)


UNIT_ACTIVE = os.environ.get("CASCADE_UNIT_ACTIVE", "systemctl is-active --quiet").split()


def hold_commits(ws, bare_dir=None):
    """Bundle the commits of a workspace's store that no branch or tag of it reaches and the server's mirror lacks: an
    older stash, a commit amended or reset away. They exist nowhere else, and a cut drops them. The bundle goes to
    HELD, which the daily backup carries; a commit already in one is not bundled again. Returns how many it wrote."""
    def run(*args, **kw):
        return git(ws, *args, bare_dir=bare_dir, **kw)

    here = {x.split()[1] for x in run("cat-file", "--batch-all-objects", "--batch-check=%(objecttype) %(objectname)").splitlines()
            if x.startswith("commit ")}
    head = ["HEAD"] if run("rev-parse", "-q", "--verify", "HEAD", check=False).strip() else []
    loose = here - set(run("rev-list", "--all", *head).split())
    if not loose:
        return 0
    known = set()
    if MIRROR.is_dir():
        known = {x.split()[0] for x in git("mirror", "-c", f"safe.directory={MIRROR}", "cat-file", "--batch-check", bare_dir=MIRROR,
                                           input="".join(c + "\n" for c in sorted(here))).splitlines() if x.split()[1] == "commit"}
    loose -= known
    out = HELD / ws
    for b in sorted(out.glob("*.bundle")) if out.is_dir() else ():
        loose -= {x.split()[0] for x in run("bundle", "list-heads", str(b)).splitlines()}
    if not loose:
        return 0
    refs = [f"refs/held/{c}" for c in sorted(loose)]
    run("update-ref", "--stdin", input="".join(f"create {r} {r.rsplit('/', 1)[1]}\n" for r in refs))
    try:
        out.mkdir(parents=True, exist_ok=True)
        tmp = out / f".{uuid.uuid4().hex}.tmp"
        # what the mirror has is a prerequisite of the bundle, not part of it
        run("bundle", "create", "-q", str(tmp), "--stdin", input="".join(r + "\n" for r in refs) + "".join(f"^{c}\n" for c in sorted(known)))
        run("bundle", "verify", "-q", str(tmp))
        if {x.split()[0] for x in run("bundle", "list-heads", str(tmp)).splitlines()} != loose:
            raise GatewayError(f"{ws}: the bundle of its unreferenced commits is not whole; nothing was cut")
        os.replace(tmp, out / f"{time.strftime('%Y%m%dT%H%M%SZ', time.gmtime())}-{uuid.uuid4().hex[:6]}.bundle")
    finally:
        for t in out.glob(".*.tmp"):
            t.unlink(missing_ok=True)
        run("update-ref", "--stdin", input="".join(f"delete {r}\n" for r in refs), check=False)
    return len(loose)


UNREADABLE = ("its Git store lacks objects it refers to, so it is not served. The server fetches them again when it starts; what no "
              "branch here has, its operator restores (CascadeServer/RECOVERY.md) or retires the workspace; nothing in it was changed")
BEYOND = "beyond the mirror"            # the mark of a store that a fetch of every branch did not make whole


def cut(ws):
    """A live research workspace as one made today: the prose of past work out of its checkout, and in its Git store its
    own commits and nothing before them. A file somebody changed stays. Another branch goes only when its tip is in the
    server's mirror. False, and owed, while a job of it runs or waits."""
    if at_work(ws):
        _mark(ws, cut_owed=True)
        return False
    m = get_ws(ws)
    leave_out_prose(ws, lessons=_teacher(m))
    if not (m.get("commission") or "").startswith("CE-"):
        renew(ws, m)
    git(ws, "sparse-checkout", "reapply")
    own = {get_ws(ws).get("branch"), "main"}
    for line in git(ws, "for-each-ref", "--format=%(refname) %(objectname)", "refs/remotes/origin").splitlines():
        ref, commit = line.split()
        if ref.removeprefix("refs/remotes/origin/") not in own and git(
                "mirror", "-c", f"safe.directory={MIRROR}", "rev-list", "-1", commit, bare_dir=MIRROR, check=False).strip():
            git(ws, "update-ref", "-d", ref)
    if trim(ws) is None:
        return False
    _mark(ws, cut_owed=None, unreadable=None)
    return True


def cut_if_owed(ws):
    """The next chance of a workspace whose store was to be cut and could not be: after a job, when it is taken up again, and
    when the gateway starts. It never fails the caller."""
    try:
        with _CUTTING.setdefault(ws, threading.Lock()):
            if json.loads(ws_meta_path(ws).read_text()).get("cut_owed"):
                cut(ws)
    except Exception as e:  # noqa: BLE001 — still owed
        print(f"{ws}: its store is not cut yet ({type(e).__name__})", flush=True)


_CUTTING = {}


def mend(ws):
    """Make a store whole that lacks objects it refers to, from the server's mirror, and cut it like the rest. A store
    whose `shallow` names a commit it lacks is fetched with that file aside, which goes back if this did not help.
    False when something is missing that no branch of the mirror has: it stays marked, and is not tried again."""
    def whole():
        try:
            git(ws, "rev-parse", "--verify", "HEAD^{commit}")
            git(ws, "rev-list", "--objects", "--quiet", "--all", "HEAD")
            return True
        except GatewayError:
            return False

    def fetch():
        git(ws, "-c", "protocol.file.allow=always", "fetch", "-q", "--refetch", "--no-tags", MIRROR.as_uri(), "+refs/heads/*:refs/mend/*", check=False)
        for ref in git(ws, "for-each-ref", "--format=%(refname)", "refs/mend").split():
            git(ws, "update-ref", "-d", ref)
        return whole()
    if at_work(ws):
        return False
    shallow = ws_gitdir(ws) / "shallow"
    aside = shallow.with_name("shallow.aside")
    if aside.exists() and not shallow.exists():
        os.replace(aside, shallow)                         # a run that ended here
    ok = whole() or fetch()
    if not ok and shallow.exists():
        os.replace(shallow, aside)
        ok = fetch()
        aside.unlink() if ok else os.replace(aside, shallow)
    if not ok:
        _mark(ws, unreadable=BEYOND)
        return False
    if not cut(ws):
        return False
    hold_commits(ws)
    git(ws, "repack", "-adq")                              # without what the fetch brought and nothing refers to
    return True


def cut_all_owed():
    """At the gateway's start, once: every cut still owed, and every store that could not be read."""
    for f in sorted((STATE / "workspaces").glob("*.json")):
        try:
            m = json.loads(f.read_text())
        except (OSError, ValueError):
            continue
        if m.get("cut_owed") and not m.get("retired_at"):
            cut_if_owed(f.stem)
        elif m.get("unreadable") not in (None, BEYOND) and not m.get("retired_at"):
            try:
                with _CUTTING.setdefault(f.stem, threading.Lock()):
                    print(f"{f.stem}: its store is {'whole again' if mend(f.stem) else 'not mended'}", flush=True)
            except Exception as e:  # noqa: BLE001 — still marked, and tried again at the next start
                print(f"{f.stem}: its store is not mended ({type(e).__name__})", flush=True)


def _mark(ws, **fields):
    m = json.loads(ws_meta_path(ws).read_text())
    new = {k: v for k, v in {**m, **fields}.items() if v is not None or k not in fields}
    if new != m:
        atomic_json(ws_meta_path(ws), new)


def trim(ws, bare_dir=None):
    """Cut a workspace's private Git store down to its own commits and the commits of main they start from (or have
    merged). What lay before those is dropped from the store; no commit changes its name. Commits nothing refers to are
    bundled first (`hold_commits`). Returns the commits kept; None, having done nothing, while the workspace is at work
    (`cut_owed`). An object written in the last hours stays, whatever refers to it. `bare_dir`: a store being made."""
    def run(*args, **kw):
        return git(ws, *args, bare_dir=bare_dir, **kw)

    if not bare_dir and at_work(ws):
        _mark(ws, cut_owed=True)
        return None
    run("config", "fetch.unpackLimit", "1")            # what is fetched arrives as a pack, and a cut can drop it at once
    main, parents = on_main(), {}
    for line in run("rev-list", "--parents", "--all", *(["HEAD"] if run("rev-parse", "-q", "--verify", "HEAD", check=False).strip() else [])).splitlines():
        c, *ps = line.split()
        parents[c] = ps
    tips = {x for x in run("for-each-ref", "--format=%(objectname)").split() if x in parents}
    if head := run("rev-parse", "-q", "--verify", "HEAD", check=False).strip():
        tips.add(head)
    gd = Path(bare_dir or ws_gitdir(ws))
    f = gd / "shallow"
    had = set(f.read_text().split()) if f.is_file() else set()
    seen, cut, todo = set(), set(), list(tips)
    while todo:
        c = todo.pop()
        if c in seen:
            continue
        seen.add(c)
        if c in main:
            cut.add(c)
        else:
            todo += [x for x in parents.get(c, ()) if x in parents]
    keep = {c for c in cut if parents.get(c)} | (had & seen)
    if seen == set(parents) and keep == had:
        return len(seen)
    hold_commits(ws, bare_dir)
    if keep:
        tmp = gd / "shallow.lock"
        tmp.write_text("".join(c + "\n" for c in sorted(keep)))
        os.replace(tmp, f)
    run("reflog", "expire", "--expire=now", "--all", check=False)
    for ref in ("FETCH_HEAD", "ORIG_HEAD"):
        (gd / ref).unlink(missing_ok=True)
    run("repack", "-adq")
    run("prune", "--expire=now" if bare_dir else f"--expire={RECENT}")
    return len(seen)


RECENT = "3.hours.ago"          # a loose object younger than this may belong to a commit being made


def main_base(ws, head, bare_dir=None):
    """The commit of main a workspace's work stands on: the latest it started from or merged; None when there is none."""
    main, seen, found = on_main(), set(), []
    todo = [git(ws, "rev-parse", head, bare_dir=bare_dir).strip()]
    parents = {c: ps for c, *ps in (x.split() for x in git(ws, "rev-list", "--parents", head, bare_dir=bare_dir).splitlines())}
    while todo:
        c = todo.pop()
        if c in seen:
            continue
        seen.add(c)
        if c in main:
            found.append(c)
        else:
            todo += parents.get(c, [])
    if len(found) > 1:
        found = git("mirror", "-c", f"safe.directory={MIRROR}", "merge-base", "--independent", *found, bare_dir=MIRROR).split()
    return found[0] if found else None


# A commission's own branches. `lab/<number>` and what hangs from it are its own; so is the branch of a workspace it has.
def own_branch(branch, commission):
    if not commission:
        return False
    low = commission.lower()
    if re.fullmatch(rf"lab/{re.escape(low)}(?:[-/].*)?", branch):
        return True
    return any(m.get("branch") == branch and m.get("commission") == commission for m in list_ws())


# Commissions this gateway has been asked to delete, by number: True from before a deletion looks for what depends on the
# commission until the registry has answered it, False from then on (deletion.py). Nothing else deletes one.
DELETIONS: dict[str, bool] = {}


def still_registered(ws):
    """Whether the commission in a workspace's new record is still there, asked once the record is written. A deletion that
    looks after that finds the record and is refused; one that looked before it is in DELETIONS, and the workspace goes."""
    cid = json.loads(ws_meta_path(ws).read_text()).get("commission")
    if cid not in DELETIONS:
        return
    if DELETIONS[cid]:
        raise GatewayError(f"commission {cid} is being deleted: {ws} was not created")
    from . import research as R
    try:
        with socket.socket(socket.AF_UNIX) as s:
            s.settimeout(30)
            s.connect(str(R.SOCK))
            raw = json.dumps({"commission": cid}).encode()
            s.sendall(f"POST /commission/status HTTP/1.0\r\nContent-Length: {len(raw)}\r\n\r\n".encode() + raw)
            with s.makefile("rb") as f:
                answer = f.read()
    except OSError as e:
        raise GatewayError(f"the commission registry could not say whether {cid} still exists: {ws} was not created") from e
    if answer.split()[1:2] != [b"200"]:
        raise GatewayError(f"commission {cid} is not open in the commission registry: {ws} was not created")


@contextmanager
def new_checkout(ws, repo_url, branch, base, *host_args, fixed_base=False, as_is=False, lessons=False):
    # Both kinds of workspace reserve the same private Git directory. A failed
    # attempt may clean up only the reservation and host checkout that it made.
    gd = ws_gitdir(ws)
    gd.parent.mkdir(exist_ok=True)
    if ws_meta_path(ws).exists():
        raise GatewayError(f"workspace {ws} already exists")
    if gd.exists() or (MOUNTS / f"{ws}.json").exists():
        raise GatewayError(f"workspace {ws} is reserved without a completed registration; inspect the previous checkout")
    with tempfile.TemporaryDirectory(dir=gd.parent, prefix="checkout-") as tmp:
        staged = Path(tmp) / "repo.git"
        staged.mkdir()
        start, existed, branch, left = prepare_checkout(ws, staged, repo_url, branch, base, host_args[0] == "ws-create", fixed_base, as_is)
        try:
            # rename is atomic and cannot replace a populated repository.
            staged.rename(gd)
        except OSError as exc:
            if exc.errno in (errno.EEXIST, errno.ENOTEMPTY):
                raise GatewayError(f"workspace {ws} already exists or is being created") from exc
            raise
        allocated = False
        try:
            result = subprocess.run(job_cmd(*host_args), capture_output=True, text=True, timeout=120)
            if result.returncode:
                raise GatewayError(f"workspace creation refused: {result.stderr[-500:] or result.stdout[-500:]}")
            allocated = True
            git(ws, "config", "core.bare", "false")
            if host_args[0] == "ws-create":
                leave_out_prose(ws, lessons, base == "atlas")
            git(ws, "checkout", "-q", "-B", branch, start)
            yield git(ws, "rev-parse", "HEAD").strip(), existed, branch, left
            still_registered(ws)
        except Exception:
            ws_meta_path(ws).unlink(missing_ok=True)      # a record this attempt wrote; one of another stopped it above
            if allocated:
                rollback = subprocess.run(job_cmd("ws-retire", ws), capture_output=True, text=True, timeout=120)
                if rollback.returncode:
                    raise GatewayError(f"unfinished workspace {ws} was preserved; host cleanup failed: {rollback.stderr[-500:]}")
            shutil.rmtree(gd)
            raise


# The installed service selects one persistent checkout. Existing labels remain
# addressable for recovery. Never redirect a write to another workspace.
RESEARCH_SLOT = os.environ.get("CASCADE_RESEARCH_WORKSPACE") or "cascade-research"
# A checkout serves one commission at a time. It is handed on as a fresh checkout, once what is in it is published or its
# commission has ended; the commissions at work together, and the specialists who write, each have one of these.
RESEARCH_SLOTS = int(os.environ.get("CASCADE_RESEARCH_WORKSPACES") or 12)


def research_slots():
    return [RESEARCH_SLOT, *(f"{RESEARCH_SLOT}-{n}" for n in range(2, RESEARCH_SLOTS + 1))] if RESEARCH_SLOT else []


TEST_SLOTS = {"e2e-pool-a": "research", "e2e-pool-b": "research", "e2e-pool-deps": "research",
              "e2e-pool-release": "release"}
TEST_ARCHIVES = 3          # retired checkouts kept of each test slot: enough to compare a failed run with those before it
PROBE_SLOT = "cascade-probe"


def check_slot(principal, ws, kind, probe=False, base=None):
    if ws in TEST_SLOTS:
        if principal.name != "e2e-test" or TEST_SLOTS[ws] != kind:
            raise Forbidden("reserved end-to-end test slot")
    elif principal.name == "e2e-test" or ws.startswith("e2e-"):
        raise GatewayError("use a fixed e2e test slot")
    elif RESEARCH_SLOT:
        check_ws_id(RESEARCH_SLOT)
        if RESEARCH_SLOT in TEST_SLOTS or RESEARCH_SLOT == PROBE_SLOT or RESEARCH_SLOT.startswith("e2e-"):
            raise GatewayError("invalid research slot configuration")
        if probe != (ws == PROBE_SLOT):
            raise GatewayError(f"use {PROBE_SLOT} for a probe; inspect existing work before retiring it")
        page = base == "atlas" and ws.startswith("atlas-")
        if (ws in research_slots() or page) != (kind == "research") or base == "atlas" and not page:
            raise GatewayError(f"use a research workspace, {RESEARCH_SLOT} or {RESEARCH_SLOT}-2 to {RESEARCH_SLOT}-{RESEARCH_SLOTS} "
                               "(workspace_list shows the ones your commission already has), or atlas-<name> with base=\"atlas\" for the page")


def _teacher(m):
    return (m.get("created_by_participant") or "").startswith("teacher-")


def key_fits(m, key):
    return hmac.compare_digest(m.get("key_sha256") or "", hashlib.sha256(key.encode()).hexdigest()) if key else False


def create_ws(principal: Principal, ws: str, base: str = "main", branch: str | None = None,
              release: str | None = None, build: str | None = None, bound: dict | None = None, ended: str | None = None,
              missing: str | None = None):
    """`ended` and `missing` identify the holder checked before allocation. Only a confirmed stop or close skips idle time.
    One made without a commission is its maker's:
    its name goes back with a key, `<name>:<key>`, and nobody without the key reads it or takes it up."""
    if not (has(principal, "lean") or has(principal, "experiment")):
        raise Forbidden("creating a workspace needs the 'lean' or 'experiment' scope")
    ws, _, key = ws.partition(":")
    check_ws_id(ws)
    check_slot(principal, ws, "research", base=base)
    cid, slot = (bound or {}).get("commission"), ws in research_slots()
    asked = branch
    branch = branch or (f"lab/{cid.lower()}" if slot and cid else f"lab/{ws}")
    if slot and cid and ws != RESEARCH_SLOT and not asked:
        branch += ws.removeprefix(RESEARCH_SLOT)
    if base.startswith("exp:"):
        if not re.fullmatch(r"exp:[0-9a-f]{40}", base):
            raise GatewayError("experimental base needs the full lowercase Git commit")
        base = base[4:]
    for b in (base, branch):
        if not BRANCH_RE.fullmatch(b):
            raise GatewayError(f"invalid branch name {b}")
    if branch in PROTECTED_BRANCHES:
        raise GatewayError(f"{branch} is protected; work on a research branch")
    if base == "atlas" and asked:
        raise GatewayError("branch: a draft of the Atlas page starts from the page as it is; leave it out")
    if not ENGINEERING.get():
        if asked and not own_branch(asked, cid) and (slot or asked != f"lab/{ws}"):
            raise GatewayError(f"branch: one of your own commission's ({f'lab/{cid.lower()}' if cid else 'name your commission'}); "
                               "leave it out for the usual one")
        if base not in ("main", "atlas") and not re.fullmatch(r"[0-9a-f]{40}", base):
            raise GatewayError('base: "main" (the current tree; your commission\'s own branch is resumed on it), "exp:<commit>", or "atlas" for the page')
    fname = build or ordinary_build_name(release)
    ident = foundation_identity(fname)
    if ident["status"] != "verified-build":
        raise GatewayError(f"build {fname} did not verify on this server ({ident['status']}); choose another build")
    if slot and ws_meta_path(ws).exists():
        current = get_ws(ws)
        holder = current.get("commission")
        immediate = bool(holder and holder == ended)
        free = immediate or not holder or holder == missing
        if current.get("unreadable") and (not free or cid and current.get("commission") == cid or key_fits(current, key)):
            raise GatewayError(f"{ws}: {UNREADABLE}; take another of {', '.join(research_slots())}")
        if (current.get("commission") or None) == cid and (cid or key_fits(current, key)):
            if (current.get("system") or current.get("kind", "research") != "research"
                    or current.get("base") != base or (asked and current.get("branch") not in (asked, asked + "-current"))
                    or current.get("build_id") != ident["build_id"]):
                raise GatewayError(f"{ws} has a different checkout or build; inspect workspace_status before resuming")
            cut_if_owed(ws)
            dropped = 0 if ENGINEERING.get() else drop_prose(ws)
            return {**{k: v for k, v in get_ws(ws).items() if k != "key_sha256"}, "reused": True, **({"ws": f"{ws}:{key}"} if key and not cid else {}),
                    **({"unpublishable_files_dropped": dropped} if dropped else {})}
        hand_on(ws, current, free, immediate=immediate)
    if slot and not cid and not asked:
        branch = f"lab/{ws}-{time.strftime('%Y%m%d%H%M%S', time.gmtime())}"
    key = secrets.token_urlsafe(9) if not cid and not ENGINEERING.get() and ws not in TEST_SLOTS else None
    as_is = ENGINEERING.get() or (cid or "").startswith("CE-")
    with new_checkout(ws, REPO_URL, branch, base, "ws-create", ws, ident["build_id"], as_is=as_is,
                      lessons=_teacher({"created_by_participant": (bound or {}).get("participant_id")})) as (start, _, branch, left):
        if left is not None:
            start = git(ws, "rev-parse", "refs/remotes/origin/main").strip()          # what was brought is still to be published
        m = {"ws": ws, "branch": branch, "base": base, "release": ident.get("release"), "foundation": fname,
             "build_id": ident["build_id"],
             "toolchain": ident["toolchain"]["elan"], "created_by": principal.name, "created_at": now(),
             "last_used_at": now(), "pinned": "explicit" if (build or release) else "ordinary",
             "commission": (bound or {}).get("commission"), "created_by_participant": (bound or {}).get("participant_id"),
             "head_at_creation": start, **({"key_sha256": hashlib.sha256(key.encode()).hexdigest()} if key else {})}
        (STATE / "workspaces").mkdir(exist_ok=True)
        atomic_json(ws_meta_path(ws), m)
    return {**{k: v for k, v in m.items() if k != "key_sha256"},
            **({"ws": f"{ws}:{key}", "note": "pass `ws` as it stands here to every tool: it is the only way back to this workspace"} if key else {}),
            **({"brought_forward": "your branch stood on an earlier tree of main: its Lean, instruments and data are on the current one",
                **({"changed_on_main_since": left} if left else {})} if left is not None else {})}


def drop_prose(ws):
    """Files of a kind no workspace publishes, that a job left behind and Git does not have, are not handed to whoever takes
    the workspace up. Returns how many went; none while it is at work."""
    if at_work(ws):
        return 0
    found = [x for x in git(ws, "ls-files", "-o", "-z", "--exclude=.lake/").split("\0") if x.lower().endswith(PROSE)
             and not (x.startswith("Lessons/") and _teacher(get_ws(ws)))]
    for rel in found:
        *dirs, name = rel.split("/")
        fd = _open_dir_nofollow(WS_ROOT / ws / "repo", dirs)
        try:
            os.unlink(name, dir_fd=fd)
        finally:
            os.close(fd)
    return len(found)


HAND_ON_IDLE_SECS = int(os.environ.get("CASCADE_HAND_ON_IDLE_SECS") or 6 * 3600)


def hand_on(ws, m, free, *, immediate):
    """Free a research workspace another commission has finished with: its checkout is archived whole and the next one
    starts from the current tree. Refused while it is in use and, unless free, while it
    holds anything it could publish and has not."""
    if any(t.ws == ws for t in (*ADMISSION.running.values(), *ADMISSION.waiting)):
        raise GatewayError(f"{ws} is in use; take another of {', '.join(research_slots())}")
    idle = time.time() - datetime.datetime.fromisoformat(str(m.get("last_used_at") or m["created_at"]).replace("Z", "+00:00")).timestamp()
    if not immediate and idle < HAND_ON_IDLE_SECS:
        raise GatewayError(f"{ws} was used by other work in the last {HAND_ON_IDLE_SECS // 3600} h; take another of {', '.join(research_slots())}")
    if not free:
        kept = {m.get("head_at_creation"), last_known_upstream(ws, m["branch"])}
        changed = [x for x in git(ws, "status", "--porcelain", "-z", "--untracked-files=all", "--no-renames").split("\0")
                   if x and not (x.startswith("?? ") and not PUBLISHED.fullmatch(x[3:]))]
        if changed or git(ws, "rev-parse", "HEAD").strip() not in kept:
            raise GatewayError(f"{ws} holds other work that is not published; take another of {', '.join(research_slots())}")
    lock = _CUTTING.setdefault(ws, threading.Lock())
    if not lock.acquire(blocking=False):
        raise GatewayError(f"{ws} is being repaired; take another of {', '.join(research_slots())}")
    try:
        BEAM.stop(ws)
        r = subprocess.run(job_cmd("ws-retire", ws), capture_output=True, text=True, timeout=120)
        if r.returncode:
            raise GatewayError(f"{ws} could not be made ready: {r.stderr[-400:]}")
        atomic_json(ws_meta_path(ws), {**m, "retired_at": now()})
        archive = STATE / "handed-on" / ws / uuid.uuid4().hex
        archive.mkdir(parents=True)
        ws_gitdir(ws).rename(archive / "repo.git")
        ws_meta_path(ws).rename(archive / "workspace.json")
    finally:
        lock.release()


def touch_ws(ws):
    p = ws_meta_path(ws)
    m = json.loads(p.read_text())
    m["last_used_at"] = now()
    atomic_json(p, m)


def retire_ws(principal, ws, bound: dict | None = None, *, reason=None):
    require(principal, "lean")
    m = get_ws(ws)
    if ws in research_slots() and not ENGINEERING.get():
        raise GatewayError("a research workspace is not retired: it is handed on once its work is published or its commission ends")
    if ws in TEST_SLOTS and (principal.name != "e2e-test" or m.get("created_by") != "e2e-test"):
        raise Forbidden("reserved end-to-end test slot")
    if any(t.ws == ws for t in (*ADMISSION.running.values(), *ADMISSION.waiting)):
        raise GatewayError(f"{ws} has active or queued work")
    BEAM.stop(ws)
    r = subprocess.run(job_cmd("ws-retire", ws), capture_output=True, text=True, timeout=120)
    if r.returncode:
        raise GatewayError(f"retire refused: {r.stderr[-400:]}")
    m["retired_at"] = now(); m["retired_by"] = principal.name
    if bound:
        m["retired_under"] = {"commission": bound["commission"], "participant_id": bound["participant_id"]}
    if reason:
        m["retired_because"] = reason
    atomic_json(ws_meta_path(ws), m)
    if ws in TEST_SLOTS or ws in research_slots() or (RESEARCH_SLOT and ws == PROBE_SLOT and m.get("probe")):
        # Keep both Git history and registration. Move metadata last, so a
        # partial archive blocks reallocation. The host keeps the locked UID.
        archive = STATE / ("test-history" if ws not in research_slots() else "handed-on") / ws / uuid.uuid4().hex
        archive.mkdir(parents=True)
        ws_gitdir(ws).rename(archive / "repo.git")
        ws_meta_path(ws).rename(archive / "workspace.json")
    if ws in TEST_SLOTS:
        return {"retired": ws, "note": f"test work: the newest {TEST_ARCHIVES} checkouts of a test slot are kept", "archives": drop_test_archives(ws)}
    return {"retired": ws, "note": "files kept under workspaces/.retired; unpublished work is not lost"}


def drop_test_archives(ws):
    """Drop a test slot's retired checkouts beyond the newest TEST_ARCHIVES, tree first. One whose record is not plainly
    an end-to-end test's, or that holds a commit it did not start from, is kept and named, and is not counted. The slot
    is retired by now, so what cannot be dropped is named too, never raised."""
    found, held = [], []
    for a in (STATE / "test-history" / ws).iterdir():
        try:
            m = json.loads((a / "workspace.json").read_text())
            if m["ws"] != ws or m["created_by"] != "e2e-test" or m["retired_by"] != "e2e-test":
                raise ValueError("not an end-to-end test's")
            own = git(ws, "rev-list", "--count", "HEAD", "--all", "--not", m["head_at_creation"], "--remotes", bare_dir=a / "repo.git").strip()
            if own != "0":
                raise ValueError(f"{own} commit(s) of its own")
            found.append((m["retired_at"], a))
        except (OSError, ValueError, KeyError, TypeError, GatewayError) as e:
            held.append({"archive": a.name, "why": str(e)[:200]})
    found.sort(reverse=True)
    dropped = 0
    for at, a in found[TEST_ARCHIVES:]:
        try:
            r = subprocess.run(job_cmd("test-archive-drop", ws, at), capture_output=True, text=True, timeout=120)
            if r.returncode:
                raise OSError(r.stderr.strip()[-200:])
            shutil.rmtree(a)
            dropped += 1
        except (OSError, subprocess.TimeoutExpired) as e:
            held.append({"archive": a.name, "why": str(e)[-200:]})
    return {"kept": len(found) - dropped, "dropped": dropped, **({"held": held} if held else {})}


# ------------------------------------------------------------------------------------ safe file access

def _rel_parts(path: str):
    if not isinstance(path, str) or not path or len(path) > 512 or "\0" in path:
        raise GatewayError("invalid path")
    rel = path.removeprefix("/work/").lstrip("/")
    parts = [x for x in rel.split("/") if x not in ("", ".")]
    if not parts or any(x == ".." for x in parts) or parts[0] in (".git",):
        raise GatewayError("path must stay inside the workspace (and outside .git)")
    return parts


def _open_dir_nofollow(base: Path, parts, create=False):
    fd = os.open(base, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        for name in parts:
            try:
                nfd = os.open(name, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=fd)
            except FileNotFoundError:
                if not create:
                    raise NotFound("no such directory")
                os.mkdir(name, 0o2770, dir_fd=fd)
                nfd = os.open(name, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=fd)
            except OSError as e:
                raise GatewayError(f"refused path component {name!r} ({e.strerror})")
            os.close(fd); fd = nfd
        return fd
    except BaseException:
        os.close(fd); raise


def _open_file(ws, path):
    """A regular file of the checkout, open for reading; no component of its path may be a link."""
    parts = _rel_parts(path)
    dfd = _open_dir_nofollow(WS_ROOT / ws / "repo", parts[:-1])
    try:
        fd = os.open(parts[-1], os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=dfd)
    except FileNotFoundError:
        raise NotFound("no such file")
    except OSError as e:
        raise GatewayError(f"refused ({e.strerror})")
    finally:
        os.close(dfd)
    f = os.fdopen(fd, "rb")
    if not stat.S_ISREG(os.fstat(fd).st_mode):
        f.close()
        raise GatewayError("not a regular file")
    return f


def read_file(ws, path, max_bytes=MAX_FILE):
    get_ws(ws)
    with _open_file(ws, path) as f:
        data = f.read(max_bytes + 1)
    if len(data) > max_bytes:
        raise GatewayError(f"file larger than {max_bytes} bytes")
    return data.decode("utf-8", errors="replace")


def lean_tree_stamp(ws) -> str:
    """A cheap fingerprint of every .lean file in the workspace checkout (path, size, mtime; no symlinks followed,
    .git and .lake skipped): changes when any module a check could import, or import it, is edited."""
    root = WS_ROOT / ws / "repo"
    h = hashlib.sha256()
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        dirnames[:] = sorted(d for d in dirnames if d not in (".git", ".lake", "lake-packages", "node_modules"))
        for fn in sorted(filenames):
            if fn.endswith(".lean"):
                try:
                    st = os.lstat(os.path.join(dirpath, fn))
                except OSError:
                    continue
                h.update(f"{os.path.relpath(dirpath, root)}/{fn}\0{st.st_size}\0{st.st_mtime_ns}\n".encode())
    return h.hexdigest()


def _write_mark(st):
    """Which write of a file this is: any write moves the change time, and nothing in a workspace can set that back."""
    return f"{st.st_size} {st.st_mtime_ns} {st.st_ctime_ns} {st.st_ino}"


def file_mark(ws, path):
    """(sha256, mark) of a file of the checkout; (None, why) of one that cannot be read, which is for the job to say."""
    try:
        with _open_file(ws, path) as f:
            return hashlib.file_digest(f, "sha256").hexdigest(), _write_mark(os.fstat(f.fileno()))
    except (GatewayError, OSError) as e:
        return None, f"unreadable: {e}"


def source_files(ws, kinds, also=(), skip=()):
    """{path: mark} of the checkout's files with these endings or names, and of those of `also` (a command's arguments) that
    name one. Links are not followed; .git, .lake and package checkouts are left out."""
    root, found, out = WS_ROOT / ws / "repo", [], {}
    for d, dirs, files in os.walk(root, followlinks=False):
        dirs[:] = [x for x in dirs if x not in (".git", ".lake", "lake-packages", "node_modules")]
        for f in files:
            if f.endswith(tuple(kinds)):
                found.append(os.path.relpath(os.path.join(d, f), root))
    for p in (*found, *also):
        try:
            rel = "/".join(_rel_parts(p))
            st = os.lstat(root / rel)
        except (GatewayError, OSError):
            continue
        if stat.S_ISREG(st.st_mode) and rel not in skip:
            out[rel] = _write_mark(st)
    return out


def incarnation(ws):
    """Which use of a workspace's name this is: a name is handed on to other work, with a new checkout under it."""
    m = get_ws(ws)
    try:
        at = (WS_ROOT / ws / "repo").stat().st_ino
    except OSError:
        at = None
    return json.dumps([m.get(k) for k in ("created_at", "commission", "build_id", "kind", "key_sha256")] + [at])


def may_write(ws, path, role=None):
    """A research workspace takes no prose file: it publishes none, and a note left in it would reach whoever takes the
    workspace up. Lessons are the Teacher's to write."""
    rel = "/".join(_rel_parts(path))
    if ws in research_slots() and not ENGINEERING.get() and rel.lower().endswith(PROSE) and not (role == "teacher" and LESSON.fullmatch(rel)):
        raise GatewayError(f"{rel}: a research workspace holds Lean, instruments and data. Mathematics worth keeping goes in the Lean and its "
                           "docstrings; what a person should hear goes in your answer")


def write_file(ws, path, content: str):
    parts = _rel_parts(path)
    (get_ws if "/".join(parts) == ATLAS_PAGE else lean_ws)(ws)
    raw = content.encode()
    if len(raw) > MAX_FILE:
        raise GatewayError("file too large")
    dfd = _open_dir_nofollow(WS_ROOT / ws / "repo", parts[:-1], create=True)
    try:
        tmp = f".{parts[-1]}.gw-{uuid.uuid4().hex[:8]}"
        fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o660, dir_fd=dfd)
        with os.fdopen(fd, "wb") as f:
            f.write(raw); f.flush(); os.fsync(f.fileno())
        os.replace(tmp, parts[-1], src_dir_fd=dfd, dst_dir_fd=dfd)
    finally:
        os.close(dfd)
    touch_ws(ws)
    return {"path": "/".join(parts), "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}


def list_dir(ws, path=""):
    get_ws(ws)
    parts = _rel_parts(path) if path not in ("", ".", "/") else []
    dfd = _open_dir_nofollow(WS_ROOT / ws / "repo", parts)
    try:
        out = []
        for name in sorted(os.listdir(dfd)):
            if name == ".git" and not parts:
                continue
            st = os.stat(name, dir_fd=dfd, follow_symlinks=False)
            kind = "dir" if stat.S_ISDIR(st.st_mode) else "file" if stat.S_ISREG(st.st_mode) else \
                "symlink" if stat.S_ISLNK(st.st_mode) else "other"
            out.append({"name": name, "kind": kind, **({"bytes": st.st_size} if kind == "file" else {})})
        return out[:2000]
    finally:
        os.close(dfd)


# ---------------------------------------------------------------------------------------- sandbox jobs

JOBS: dict[str, asyncio.subprocess.Process] = {}

# Who is calling, set by the gateway where a call enters (app.RecordedMCP.call_tool, app.rest): (tool, connection,
# commission). Admission uses it to order work (research before engineering before tests) and to attribute it.
CALL: contextvars.ContextVar[tuple | None] = contextvars.ContextVar("cascade_call", default=None)
# The calling participant (beside CALL's commission): jobs are attributed to the caller, not only to the workspace's
# creator.
CALL_PARTICIPANT: contextvars.ContextVar[str | None] = contextvars.ContextVar("cascade_call_participant", default=None)
CLASS_RANK = {"research": 0, "engineering": 1, "test": 2}


def job_class(ws, tool=None, connection=None, commission=None):
    """The same three classes the usage record uses (usage.classify), with the workspace's own commission when the
    call named none: test (e2e), engineering (eng-* workspaces, CE commissions), research (the rest)."""
    w = ws or ""
    if commission is None and w:
        try:
            commission = get_ws(w).get("commission")
        except GatewayError:
            pass
    if w.startswith("e2e-") or commission == "CE-99" or "e2e" in (connection or ""):
        return "test"
    if w.startswith("eng-") or (commission or "").startswith("CE-") or (tool or "").startswith("ops_"):
        return "engineering"
    return "research"


class Ticket:
    """One compute job's place in admission: queued, then running, then gone."""
    __slots__ = ("id", "ws", "profile", "klass", "connection", "commission", "tool", "seq", "queued_at",
                 "started_at", "state", "event", "begin")

    def __init__(self, ws, profile, klass, connection, commission, tool, seq):
        self.id, self.ws, self.profile, self.klass = f"{ws}-{uuid.uuid4().hex[:12]}", ws, profile, klass
        self.connection, self.commission, self.tool, self.seq = connection, commission, tool, seq
        self.queued_at, self.started_at, self.state, self.event = time.time(), None, "queued", asyncio.Event()
        self.begin = None        # awaited once the job has its slot, before anything starts; what it raises, the job raises

    def public(self, now_=None):
        t = now_ or time.time()
        d = {"job": self.id, "workspace": self.ws, "profile": self.profile, "class": self.klass,
             "connection": self.connection, "commission": self.commission, "tool": self.tool, "state": self.state,
             "queued_secs": round((self.started_at or t) - self.queued_at, 1)}
        if self.started_at:
            d["running_secs"] = round(t - self.started_at, 1)
        return d


_UNSET = object()


class Admission:
    """One admission limit for every compute job the gateway starts: checks, verifies, snippets, inspection,
    Lab, Python, lake, release checks (all through run_job) and each Beam call. A job over the limit waits in a queue
    instead of being refused. Order: research, then engineering, then test work; within a class, the workspace with
    the fewest running jobs first, then arrival. A running job is never preempted, and a waiting job rises one class
    for every AGE seconds it has waited, so lower-priority work always finishes. A slot is released however the job
    ends (completion, timeout, cancellation or client disconnect, process death).

    An admission hold (`admission-hold.json`, written by a heavy ops job such as deploy step 47) keeps
    `reserve` slots idle (all of them by default) for as long as it is valid (hold.validity): running jobs finish,
    new ones wait in the queue. Every admission decision reads the hold file afresh (never a cached absence), and
    the snapshot it publishes carries the id of the hold that decision enforced, which is the acknowledgment the
    holder waits for (hold.acknowledged). In the serving gateway, `watch` looks once every POLL seconds, so an idle
    gateway acknowledges a new hold, and restarts the queue when one ends, with no job event."""

    AGE = float(os.environ.get("CASCADE_JOB_QUEUE_AGE_SECS", "300"))
    POLL = float(os.environ.get("CASCADE_HOLD_POLL_SECS", "1"))
    FILE = STATE / "jobs-active.json"
    HOLD_FILE = STATE / "admission-hold.json"

    def __init__(self, slots: int):
        self.slots = max(1, slots)
        self.running: dict[str, Ticket] = {}
        self.waiting: list[Ticket] = []
        self.seq = 0
        self.counts = {"admitted": 0, "queued": 0, "released": 0}
        self.publishing = False
        self.before = []                    # the jobs of the gateway before this one: a job outlives the process that started it
        self._seen = None                   # (id, valid) of the hold the last published decision enforced
        self._pid_start = H.proc_start(os.getpid())

    def hold(self):
        """The admission hold in force now, as {"record", "valid", "why", "reserve"}, or None when there is no hold
        file. Read afresh every time: a small file, read once per admission decision and once per POLL."""
        if not self.HOLD_FILE.exists():
            return None
        rec = H.read(self.HOLD_FILE)
        valid, why = H.validity(rec)
        return {"record": rec, "valid": valid, "why": why, "reserve": H.reserve_of(rec, self.slots) if valid else 0}

    @staticmethod
    def _key(h):
        return None if h is None else ((h["record"] or {}).get("id") if isinstance(h["record"], dict) else None,
                                       h["valid"])

    def capacity(self, h=_UNSET):
        """Slots that may run now: all of them, less what a valid hold reserves."""
        h = self.hold() if h is _UNSET else h
        return self.slots - (h["reserve"] if h else 0)

    async def watch(self):
        """Serving gateway only (app lifespan): notice a hold appearing, changing or ending with no job event, so the
        published snapshot acknowledges it promptly and the queue moves again when it ends."""
        while True:
            try:
                if self._key(self.hold()) != self._seen:
                    self._dispatch()
            except Exception as e:  # noqa: BLE001 — the watch must never take the gateway down
                print(f"admission hold watch: {type(e).__name__}: {e}", flush=True)
            await asyncio.sleep(self.POLL)

    def start_publishing(self):
        """Called once by the serving gateway at startup (app lifespan): from then on this process's queue is the
        record, replacing whatever a previous process left. Other importers of core (cascade-admin, tests) never
        write it."""
        self.before = self.published()
        self.publishing = True
        self._publish()

    def published(self):
        """The jobs the published snapshot lists."""
        try:
            return [j for j in json.loads(self.FILE.read_text()).get("jobs") or () if j.get("job")]
        except (OSError, ValueError, AttributeError):
            return []

    def _rank(self, t: Ticket, now_):
        aged = int((now_ - t.queued_at) // self.AGE) if self.AGE > 0 else 0
        per_ws = sum(1 for r in self.running.values() if r.ws == t.ws)
        return (max(0, CLASS_RANK[t.klass] - aged), per_ws, t.seq)

    def order(self):
        n = time.time()
        return sorted(self.waiting, key=lambda t: self._rank(t, n))

    def position(self, t: Ticket):
        """1 = next to start. None once running."""
        if t.state != "queued" or t not in self.waiting:
            return None
        return self.order().index(t) + 1

    def _dispatch(self):
        # One reading of the hold for the decision and the snapshot it publishes, so an acknowledgment in the
        # snapshot always describes the decision that was actually taken.
        h = self.hold()
        cap = self.capacity(h)
        while self.waiting and len(self.running) < cap:
            t = self.order()[0]
            self.waiting.remove(t)
            t.state, t.started_at = "running", time.time()
            self.running[t.id] = t
            t.event.set()
        self._seen = self._key(h)
        self._publish(h)

    def ticket(self, ws, profile):
        call = CALL.get() or (None, None, None)
        tool, connection, commission = call
        self.seq += 1
        return Ticket(ws, profile, job_class(ws, tool, connection, commission), connection, commission, tool, self.seq)

    async def acquire(self, t: Ticket):
        self.waiting.append(t)
        if len(self.running) >= self.capacity():
            self.counts["queued"] += 1
        self._dispatch()
        try:
            await t.event.wait()
        except BaseException:
            if t in self.waiting:
                self.waiting.remove(t)
                t.state = "gone"
                self._publish()
            else:
                self.release(t)
            raise
        self.counts["admitted"] += 1

    def release(self, t: Ticket):
        if self.running.pop(t.id, None) is not None:
            self.counts["released"] += 1
        t.state = "gone"
        self._dispatch()

    def snapshot(self, h=_UNSET):
        n = time.time()
        by = lambda xs: {k: sum(1 for x in xs if x.klass == k) for k in CLASS_RANK}
        h = self.hold() if h is _UNSET else h
        rec = h["record"] if h and isinstance(h["record"], dict) else {}
        hold = None if h is None else {"valid": h["valid"], "why": h["why"], "reserve": h["reserve"],
                                       **{k: rec.get(k) for k in ("id", "unit", "reason", "since", "until")}}
        return {"at": now(), "slots": self.slots, "running": len(self.running), "queued": len(self.waiting),
                "capacity": self.capacity(h), "hold": hold,
                "running_by_class": by(self.running.values()), "queued_by_class": by(self.waiting),
                "jobs": [t.public(n) for t in self.running.values()] + [dict(t.public(n), position=i + 1)
                                                                       for i, t in enumerate(self.order())],
                "since_start": dict(self.counts), "pid": os.getpid(), "pid_start": self._pid_start}

    def _publish(self, h=_UNSET):
        """state/gateway/jobs-active.json: what a gateway restart would interrupt now (read by ops_status and
        deploy steps 60 and 67). Never fails a job."""
        if not self.publishing:
            return
        try:
            atomic_json(self.FILE, self.snapshot(h))
        except OSError as e:
            print(f"jobs-active write failed: {e}", flush=True)


def _slots():
    try:
        return int(os.environ.get("CASCADE_JOB_SLOTS", "4"))
    except ValueError:
        return 4


ADMISSION = Admission(_slots())


async def run_job(ws, profile, args, stdin: str | None = None, timeout: float = 3600, ticket: Ticket | None = None,
                  readings=()):
    """Run one sandboxed job once admitted (ADMISSION). `timeout` bounds the run, not the wait in the queue; a caller
    that disconnects while queued leaves the queue. Pass `ticket` (ADMISSION.ticket) to watch the job's queue state."""
    lean_ws(ws)
    t = ticket or ADMISSION.ticket(ws, profile)
    job = t.id
    await ADMISSION.acquire(t)
    t0 = time.time()
    waited = round(t0 - t.queued_at, 2)
    try:
        if t.begin is not None:
            await t.begin()
        proc = await asyncio.create_subprocess_exec(*job_cmd(*(("run-with", ",".join(readings)) if readings else ("run",)), job, ws, profile, *args),
                                                    stdin=asyncio.subprocess.PIPE if stdin is not None else asyncio.subprocess.DEVNULL,
                                                    stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE)
        JOBS[job] = proc
        try:
            out, err = await asyncio.wait_for(proc.communicate(stdin.encode() if stdin is not None else None), timeout)
        except (asyncio.TimeoutError, asyncio.CancelledError) as e:
            stopped = "timeout" if isinstance(e, asyncio.TimeoutError) else "cancelled"
            _job_log({"job": job, "ws": ws, "profile": profile, "exit": None, "outcome": stopped,
                      "secs": round(time.time() - t0, 2), "queue_secs": waited, "class": t.klass,
                      "connection": t.connection, **_caller(t)}, args)
            await cancel_job(job)
            if stopped == "timeout":
                raise GatewayError(f"job {job} ({profile}) was stopped at its {timeout:g} s limit; nothing is concluded "
                                   "from it")
            raise GatewayError(f"job {job} ({profile}) was cancelled before it finished")
        finally:
            JOBS.pop(job, None)
    finally:
        ADMISSION.release(t)
    touch_ws(ws)
    await asyncio.to_thread(cut_if_owed, ws)
    rec = {"job": job, "ws": ws, "profile": profile, "exit": proc.returncode, "secs": round(time.time() - t0, 2),
           "queue_secs": waited}
    _job_log(dict(rec, outcome="completed", **{"class": t.klass, "connection": t.connection}, **_caller(t)), args)
    return rec, out.decode(errors="replace"), err.decode(errors="replace")


def _caller(t) -> dict:
    """The calling commission and participant, when the call named them (the workspace's own origin is read from its
    record, separately)."""
    pid = CALL_PARTICIPANT.get()
    return {k: v for k, v in (("commission", t.commission), ("participant", pid)) if v}


def _words(args):
    from .usage import words_only
    return words_only(args)


def _job_log(rec, args):
    """One line per Lab/Python job in state/jobs/<UTC date>.jsonl, completed or stopped (timeout, cancelled)."""
    try:
        jd = ROOT / "state/jobs"
        if jd.exists():
            with open(jd / time.strftime("%Y-%m-%d.jsonl", time.gmtime()), "a") as f:
                f.write(json.dumps({**rec, "at": now(), "args": _words(args)}) + "\n")
    except OSError as e:
        print(f"job log failed: {e}", flush=True)


async def cancel_job(job):
    p = subprocess.run(job_cmd("cancel", job), capture_output=True, text=True, timeout=60)
    proc = JOBS.get(job)
    if proc and proc.returncode is None:
        proc.kill()
    done = p.returncode == 0 and (parse_json_tail(p.stdout) or {}).get("ok") is True      # it exits 0 for a job it does not know
    return {"job": job, "stopped": done, **({} if done else {"note": "no such job is running"})}


def parse_json_tail(out: str):
    for line in reversed(out.strip().splitlines()):
        try:
            return json.loads(line)
        except ValueError:
            continue
    return None


# ---------------------------------------------------------------------------------------------- publish

PUBLISHERS_OF_ANY_WORKSPACE = ("lead", "owner")


def may_publish(m: dict, bound: dict | None):
    """Who may publish this workspace. The lead (and the Owner) publish any workspace under their commission,
    as before. A specialist publishes for durable citation only the workspace it created itself under this same
    commission, and only to that workspace's own lab/* branch. Publishing is not adopting: it never writes Cascade,
    a release branch or a tag."""
    role = (bound or {}).get("role")
    if role is None or role in PUBLISHERS_OF_ANY_WORKSPACE:
        return
    mine = m.get("commission") == bound.get("commission") and m.get("created_by_participant") == bound.get("participant_id")
    if not mine:
        raise Forbidden(f"{bound.get('participant_id')} may publish only a workspace it created under "
                        f"{bound.get('commission')}; {m['ws']} was created by "
                        f"{m.get('created_by_participant') or 'an informal session'} under "
                        f"{m.get('commission') or 'no commission'}. The lead publishes other workspaces.")
    if not str(m.get("branch", "")).startswith("lab/"):
        raise Forbidden(f"a specialist publishes only to its workspace's own lab/* branch; {m['ws']} is on "
                        f"{m.get('branch')}. The lead publishes other branches.")


def upstream_ref(branch):
    return f"refs/remotes/origin/{branch}"


def last_known_upstream(ws, branch):
    return git(ws, "rev-parse", "-q", "--verify", upstream_ref(branch), check=False).strip() or None


def workspace_status(principal, ws):
    """Read the selected workspace's checkout and cached upstream without contacting its remote."""
    require(principal, "lean")
    m = get_ws(ws)
    head = git(ws, "rev-parse", "HEAD").strip()
    dirty = bool(git(ws, "status", "--porcelain", env_extra={"GIT_OPTIONAL_LOCKS": "0"}).strip())
    result = {k: m.get(k) for k in ("ws", "branch", "base", "head_at_creation", "commission",
                                    "release", "foundation", "build_id", "toolchain")}
    result.update(kind=m.get("kind") or "research", repository=m.get("repository") or REPO_URL,
                  head=head, dirty=dirty, last_known_upstream=last_known_upstream(ws, m["branch"]))
    if m.get("changed_on_main_since"):
        result["changed_on_main_since"] = m["changed_on_main_since"]
    if cur := build_currency(m):
        result["build_currency"] = cur
    return result


# What a research workspace publishes: Lean, and the evidence and scripts that go with it. A teacher also publishes the
# files the lessons are built from.
PUBLISHED = re.compile(r"(?!Lessons/)(?:.*\.(?:lean|json|jsonl|json\.gz|sql|py|toml|csv|tsv)|(?:.*/)?lean-toolchain|(?:.*/)?\.gitignore)")
LESSON = re.compile(r"Lessons/(?:README\.md|.*\.(?:lean|json|py|css|js|html))")
DECLARATION = re.compile(r"^([-+])\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec)\s+)*"
                         r"(?:theorem|lemma|def|abbrev|instance|opaque|axiom|structure|inductive|class)\s+([^\s:({\[]+)", re.M)


def change_message(ws):
    """What the staged change does, as a commit message: the files, and the declarations its Lean adds and takes away."""
    rows = [x.split("\t") for x in git(ws, "diff", "--cached", "--name-status", "--no-renames").splitlines()]
    kinds = {"A": "add", "M": "change", "D": "remove"}
    files = [f"{kinds.get(r[0][:1], 'change')} {r[-1]}" for r in rows]
    names = {"+": set(), "-": set()}
    for sign, name in DECLARATION.findall(git(ws, "diff", "--cached", "--no-renames", "-U0", "--no-textconv", "--", "*.lean")):
        names[sign].add(name)
    both = names["+"] & names["-"]
    parts = [(w, sorted(ns)) for w, ns in (("Adds", names["+"] - both), ("Removes", names["-"] - both), ("Changes", both)) if ns]
    subject = files[0] if len(files) == 1 else f"{len(files)} files: " + ", ".join(
        f"{n} {w}" for w in ("add", "change", "remove") if (n := sum(f.startswith(w + " ") for f in files)))
    body = [f"{w}: {', '.join(ns[:60])}" + (f" and {len(ns) - 60} more" if len(ns) > 60 else "") for w, ns in parts]
    return "\n\n".join([subject[0].upper() + subject[1:200], *(["\n".join(body)] if body else []),
                        *(["\n".join(files[:100])] if len(files) > 1 else [])])


def publish(principal, ws, push: bool = True, bound: dict | None = None):
    require(principal, "lean")
    m = lean_ws(ws)
    if m.get("kind") == "release":       # its origin is Cascade; it pushes only through release_publish
        raise GatewayError(f"{ws} is a release workspace (a Cascade checkout): publish it with release_publish")
    may_publish(m, bound)
    branch = m["branch"]
    if branch in PROTECTED_BRANCHES:
        raise Forbidden("refusing to publish to a protected branch")
    git(ws, "add", "-A", "--sparse")               # also what lies where the checkout leaves prose out: `left` decides
    left = [] if ENGINEERING.get() else [x for x in git(ws, "diff", "--cached", "--name-only", "--diff-filter=d", "-z").split("\0")
                                         if x and not PUBLISHED.fullmatch(x) and not ((bound or {}).get("role") == "teacher" and LESSON.fullmatch(x))]
    for i in range(0, len(left), 200):
        git(ws, "reset", "-q", "--", *(":(literal)" + x for x in left[i:i + 200]))
    staged = [x for x in git(ws, "diff", "--cached", "--name-only", "-z").split("\0") if x]
    for rel in staged:
        p = WS_ROOT / ws / "repo" / rel
        if p.is_file() and not p.is_symlink():
            head = p.open("rb").read(1_000_000)
            if any(mark in head for mark in PROTECTED_MARKERS):   # the bank's own data files (snapshots, packets)
                git(ws, "reset", "-q")
                raise Forbidden(f"{rel} looks like protected case-bank material; it was not committed")
    if staged:
        author = f"{principal.name} via Cascade Lab <cascade-lab@users.noreply.github.com>"
        git(ws, "-c", f"user.name={principal.name} (Cascade Lab {ws})", "-c",
            "user.email=cascade-lab@users.noreply.github.com", "commit", "-q", f"--author={author}", "-m",
            change_message(ws) + f"\n\nCascade-Lab-Workspace: {ws}\nCascade-Lab-Foundation: {m['build_id']}"
            + (f"\nCascade-Lab-Commission: {bound['commission']}\nCascade-Lab-Participant: {bound['participant_id']}"
               if bound else ""))
    head = git(ws, "rev-parse", "HEAD").strip()
    res = {"committed": bool(staged), "commit": head, "files": staged[:200], "branch": branch,
           **({"not_published": left[:50], "why_not": "a research workspace publishes Lean and evidence files"} if left else {})}
    if not staged:
        start = m.get("head_at_creation")
        upstream = last_known_upstream(ws, branch) if push else None
        if not push or head == (upstream or start):
            return dict(res, note="nothing to commit")
        known = [commit for commit in (upstream, start) if commit]
        if not known:
            raise GatewayError("cannot verify a clean publish: workspace has no recorded starting commit or upstream")
        # A clean retry can contain commits made outside this publishing path. Check all outgoing patches, including
        # intermediate additions later removed from HEAD. Treat binary patches as text to find the same markers.
        markers = "|".join(mark.decode("ascii") for mark in PROTECTED_MARKERS)
        if git(ws, "log", "-m", "--root", "--text", "--no-textconv", "--format=%H", f"-G{markers}",
               head, "--not", *known, "--").strip():
            raise Forbidden("unpublished history contains a protected case-bank marker; nothing was pushed")
    if push:
        res["push"] = push_branch(ws, branch, head)
        if res["push"]["pushed"]:
            (STATE / "published").mkdir(exist_ok=True)
            atomic_json(STATE / "published" / (head + ".json"), {"workspace": ws, "commit": head,
                                                                 "commission": (bound or {}).get("commission")})
            git(ws, "update-ref", upstream_ref(branch), head)
    return res


def first_commits(ws, head="HEAD"):
    """The commits without a parent in a history to be pushed. One where the store was cut is not among them: its parent
    is named in it, and a repository that lacks that commit refuses the push itself."""
    return {c for c in git(ws, "rev-list", "--max-parents=0", head).split()
            if "\nparent " not in git(ws, "cat-file", "commit", c).split("\n\n", 1)[0]}


def push_branch(ws, branch, head="HEAD"):
    if branch in PROTECTED_BRANCHES:
        raise Forbidden("refusing to push to a protected branch")
    key = STATE / "secrets/github-deploy-key"
    if not key.exists():
        return {"pushed": False, "why": "no GitHub credential installed on the server (Owner action)"}
    if first_commits(ws, head) - on_main("atlas" if branch == "atlas" else "main"):
        raise GatewayError(f"{ws} stands on a history that is not the repository's, so nothing was pushed; "
                           "bring your files over to a new workspace")
    ssh = f"ssh -i {key} -o IdentitiesOnly=yes -o StrictHostKeyChecking=yes -o UserKnownHostsFile={STATE}/secrets/known_hosts"
    url = REPO_URL.replace("https://github.com/", "git@github.com:") + ".git"
    try:
        p = subprocess.run(["git", f"--git-dir={ws_gitdir(ws)}", "-c", "core.hooksPath=/dev/null", "push", url,
                            f"{head}:refs/heads/{branch}"], env={"PATH": "/usr/bin:/bin", "HOME": str(STATE),
                                                               "GIT_SSH_COMMAND": ssh, "GIT_TERMINAL_PROMPT": "0"},
                           capture_output=True, text=True, timeout=300)
    except subprocess.TimeoutExpired:
        return {"pushed": False, "why": "push timed out; remote outcome unknown, retry publish to confirm"}
    return {"pushed": p.returncode == 0, "detail": (p.stderr or p.stdout)[-600:]}


def sync_from_remote(principal, ws):
    require(principal, "lean")
    m = lean_ws(ws)
    dirty = git(ws, "status", "--porcelain")
    if dirty.strip():
        return {"merged": False, "why": "workspace has uncommitted changes; publish or discard them first",
                "changes": dirty.splitlines()[:50]}
    branch = m["branch"]
    ref = upstream_ref(branch)
    head = git(ws, "rev-parse", "HEAD").strip()
    try:
        git(ws, "fetch", "-q", "--no-tags", "--depth=50", "origin", f"+refs/heads/{branch}:{ref}")
    except GatewayError as exc:
        return {"merged": False, "head": head, "why": "workspace branch could not be fetched", "detail": str(exc)}
    upstream = git(ws, "rev-parse", "--verify", ref).strip()
    try:
        detail = git(ws, "merge", "--ff-only", "--no-overwrite-ignore", upstream)
    except GatewayError as exc:
        return {"merged": False, "head": head, "upstream": upstream,
                "why": "workspace could not fast-forward to its branch", "detail": str(exc)}
    trim(ws)
    current = git(ws, "rev-parse", "HEAD").strip()
    if current != upstream:
        return {"merged": False, "head": current, "upstream": upstream,
                "why": "workspace has local commits ahead of its branch; publish to send them"}
    return {"merged": True, "head": current, "upstream": upstream, "detail": detail[-300:]}


# ----------------------------------------------------------------------------------- declaration lookup

def directory_lookup(query: str, build_id: str | None = None, limit: int = 20):
    if not query or len(query) > 200:
        raise GatewayError("query: 1-200 characters")
    build_id = build_id or foundation_identity(ordinary_build_name())["build_id"]
    idx = DIRECTORY / build_id / "declarations.jsonl"
    if not idx.exists():
        raise NotFound(f"no declaration index for {build_id} (build it with deploy step 55)")
    q = query.lower()
    exact, prefix, contains = [], [], []
    with open(idx) as f:
        for line in f:
            d = json.loads(line)
            n = d["name"].lower()
            (exact if n == q else prefix if n.startswith(q) or n.endswith("." + q) else
             contains if q in n else []).append(d)
            if len(exact) >= limit:
                break
    return {"build_id": build_id, "results": (exact + prefix + contains)[:limit]}


# --------------------------------------------------------------------------------------------- bank

async def bank_request(method, path, body=None, timeout=300):
    reader, writer = await asyncio.wait_for(asyncio.open_unix_connection(BANK_SOCK), 10)
    raw = json.dumps(body or {}).encode()
    writer.write(f"{method} {path} HTTP/1.1\r\nHost: bank\r\nContent-Type: application/json\r\n"
                 f"Content-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    await writer.drain()
    data = await asyncio.wait_for(reader.read(), timeout)
    writer.close()
    head, _, payload = data.partition(b"\r\n\r\n")
    code = int(head.split()[1])
    return code, json.loads(payload or b"{}")


# --------------------------------------------------------------------------------------- Beam sessions

class BeamSession:
    """One long-lived, sandboxed lean-beam-mcp per workspace (warm Lean workers), spoken to over stdio."""

    def __init__(self, ws):
        self.ws, self.proc, self.lock, self.next_id, self.tools = ws, None, asyncio.Lock(), 1, None
        self.started = None

    async def _send(self, msg):
        self.proc.stdin.write((json.dumps(msg) + "\n").encode())
        await self.proc.stdin.drain()

    async def _recv(self, want_id, timeout):
        while True:
            line = await asyncio.wait_for(self.proc.stdout.readline(), timeout)
            if not line:
                raise GatewayError("Beam server exited")
            try:
                msg = json.loads(line)
            except ValueError:
                continue
            if msg.get("id") == want_id:
                return msg

    async def request(self, method, params, timeout=600):
        rid = self.next_id; self.next_id += 1
        await self._send({"jsonrpc": "2.0", "id": rid, "method": method, "params": params})
        return await self._recv(rid, timeout)

    async def start(self):
        job = f"{self.ws}-beam-{uuid.uuid4().hex[:8]}"
        self.proc = await asyncio.create_subprocess_exec(*job_cmd("run", job, self.ws, "beam"),
                                                         stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE,
                                                         stderr=asyncio.subprocess.DEVNULL, limit=64 * 1024 * 1024)
        self.job = job
        r = await self.request("initialize", {"protocolVersion": "2025-11-25", "capabilities": {},
                                              "clientInfo": {"name": "cascade-gateway", "version": "1"}}, 120)
        if "error" in r:
            raise GatewayError(f"Beam initialize failed: {r['error']}")
        await self._send({"jsonrpc": "2.0", "method": "notifications/initialized"})
        self.tools = (await self.request("tools/list", {}, 60)).get("result", {}).get("tools", [])
        self.started = now()

    async def call(self, tool, arguments, timeout=900):
        # The Beam server stays up between calls (warm workers), but it computes only while a call runs: each call
        # takes one admission slot for its duration, after this workspace's earlier Beam call.
        async with self.lock:
            t = ADMISSION.ticket(self.ws, "beam")
            await ADMISSION.acquire(t)
            try:
                args = dict(arguments or {})
                args["workspace"] = {"root": "/lab/foundation"}
                try:
                    if self.proc is None or self.proc.returncode is not None:
                        await self.start()
                    r = await self.request("tools/call", {"name": tool, "arguments": args}, timeout)
                except BaseException:
                    # Abandoned (timeout, disconnect, Beam died): Beam would keep computing outside the slot, so stop
                    # it before the slot goes back; the next call starts a fresh session.
                    proc, self.proc = self.proc, None
                    if proc is not None and proc.returncode is None:
                        await asyncio.shield(cancel_job(self.job))
                    raise
                return r.get("result", r.get("error"))
            finally:
                ADMISSION.release(t)

    async def stop(self):
        if self.proc and self.proc.returncode is None:
            await cancel_job(self.job)


class BeamManager:
    def __init__(self):
        self.sessions: dict[str, BeamSession] = {}

    def get(self, ws):
        lean_ws(ws)
        if ws not in self.sessions:
            self.sessions[ws] = BeamSession(ws)
        return self.sessions[ws]

    def stop(self, ws):
        s = self.sessions.pop(ws, None)
        if s:
            asyncio.get_event_loop().create_task(s.stop()) if asyncio.get_event_loop().is_running() else None


BEAM = BeamManager()
