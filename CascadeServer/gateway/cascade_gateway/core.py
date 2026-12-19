"""Gateway core: tokens, workspaces, safe file access, sandboxed jobs, git, Beam sessions, bank client.

The gateway runs as cascade-gw. It never executes research code itself: every Lean/Lab/Python execution goes
through `sudo cascade-job`, which sandboxes it as the workspace's own user. Workspace trees are treated as
hostile input: file access refuses symlinks at every path component, and git runs with an explicit,
gateway-private git directory and hooks/fsmonitor disabled, so nothing written by research code can make the
gateway execute it.
"""
from __future__ import annotations

import asyncio, contextvars, errno, hashlib, hmac, json, os, re, secrets, shutil, socket, stat, subprocess, tempfile, time, uuid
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
    "experiment": "run CascadeLab instruments and Python experiments in sandboxed workspaces",
    "lean": "create workspaces, write files, elaborate Lean, use Lean Beam, publish branches",
    "bank": "draw from, open, add to and annotate the living case bank",
    "library": "search, read and register in CascadeLibrary: sources, extraction cards, formalizations, bridges",
    "memory": "search, read and contribute to the research memory (hypotheses, findings, questions, objections, "
              "opportunities and their relations)",
    "lessons": "issue and revoke lesson invitations and read readers' feedback (the Owner's)",
    "ops": "server operations: deploy merged commits, run e2e, health, the deploy log, reconcile (issued only by "
           "cascade-admin: a token, or a connect code made with --ops; never offered on the approval page)",
    "release": "publish Cascade branches (candidate/*, port/*) from release workspaces (issued only by cascade-admin: "
               "a token, or a connect code made with --release; never offered on the approval page)",
    "admin": "server administration (never granted through OAuth)",
}
MAX_FILE = 2_000_000
PROTECTED_MARKERS = (b"CASCADELAB-READER-PACKET-1", b"CASCADELAB-BANK-SNAPSHOT-1", b"Cascade_Gen9_Case_Bank_Companion")


try:  # tool failures must reach the agent with their text; the MCP SDK hides any other exception's message
    from mcp.server.mcpserver.exceptions import ToolError as _ToolBase
except ImportError:  # pragma: no cover - CLI-only installs
    _ToolBase = Exception


# One rule for every request id the lab takes (bank, research memory, library, commissions), stated once here and
# appended to every tool that takes one (app.document_request_ids). The services enforce the same pattern.
REQUEST_ID_RE = re.compile(r"^[A-Za-z][A-Za-z0-9._-]{5,63}$")
REQUEST_ID_RULE = ("Request ids (`request_id`, and a draw's id wherever one is named: `batch`, `report_request_id`, "
                   "`evidence`): 6-64 characters of [A-Za-z0-9._-], starting with a letter, e.g. "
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


# ----------------------------------------------------------------------------------------------- tokens
# Tokens are random 256-bit secrets shown once at creation; only their SHA-256 is stored.

def _tokens_path():
    return STATE / "tokens.json"


def load_tokens():
    p = _tokens_path()
    return json.loads(p.read_text()) if p.exists() else {}


def create_token(name: str, scopes: list[str], ttl: int | None = None, kind: str = "static", client_id=None,
                 owner: bool = False):
    """owner=True: an Owner token or connection (cascade-admin token create … --owner, connect-code --owner). Only
    these (and admin tokens, which the Owner creates on the server) may do what is the Owner's alone over MCP, e.g.
    research_maintain(mark_reviewed=true) and library delivery decisions."""
    if not re.match(r"^[A-Za-z0-9._:-]{1,64}$", name):
        raise GatewayError("token name: 1-64 of [A-Za-z0-9._:-]")
    if not scopes or any(s not in SCOPES for s in scopes):
        raise GatewayError(f"scopes must be from {SCOPES}")
    toks = load_tokens()
    tid = "t" + secrets.token_hex(4)
    secret = f"cgw_{tid}_{secrets.token_urlsafe(32)}"
    toks[tid] = {"name": name, "scopes": sorted(set(scopes)), "sha256": hashlib.sha256(secret.encode()).hexdigest(),
                 "created_at": now(), "revoked_at": None, "kind": kind, "client_id": client_id, "owner": bool(owner),
                 "expires_at": (time.time() + ttl) if ttl else None}
    if kind == "oauth":   # keep the store small: drop expired OAuth access tokens
        toks = {k: v for k, v in toks.items() if not (v.get("kind") == "oauth" and v.get("expires_at")
                                                      and v["expires_at"] < time.time() - 86400)}
    atomic_json(_tokens_path(), toks)
    os.chmod(_tokens_path(), 0o600)
    return tid, secret


def revoke_token(tid: str):
    toks = load_tokens()
    if tid not in toks:
        raise NotFound("no such token")
    toks[tid]["revoked_at"] = now()
    atomic_json(_tokens_path(), toks)


@dataclass
class Principal:
    token_id: str
    name: str
    scopes: list
    owner: bool = False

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
    return Principal(m[1], rec["name"], rec["scopes"], bool(rec.get("owner")))


def has(p: Principal, scope: str):
    return scope in p.scopes or "admin" in p.scopes or (scope in RESEARCH and "research" in p.scopes)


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


def list_ws():
    d = STATE / "workspaces"
    out = []
    for p in sorted(d.glob("*.json")) if d.exists() else []:
        m = json.loads(p.read_text())
        if m.get("system"):
            continue
        out.append({k: m.get(k) for k in ("ws", "kind", "branch", "release", "foundation", "build_id", "toolchain",
                                          "created_by", "created_at", "last_used_at", "retired_at", "purpose",
                                          "commission")})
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
    """workspace_list for investigators (#275): filtered, paged, compact by default. Live workspaces come first,
    most recently used first; retired ones follow. `full` gives each entry as list_ws() has it."""
    if not isinstance(limit, int) or isinstance(limit, bool) or not 1 <= limit <= WS_LIST_MAX:
        raise GatewayError(f"limit: 1–{WS_LIST_MAX}")
    if not isinstance(offset, int) or isinstance(offset, bool) or offset < 0:
        raise GatewayError("offset: 0 or more")
    if current_build is not None and not isinstance(current_build, bool):
        raise GatewayError("current_build: true, false, or omit it")
    rows = list_ws()
    if commission:
        rows = [r for r in rows if r.get("commission") == commission]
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


def prepare_checkout(ws, gd, repo_url, branch, base, research, fixed_base=False):
    """Resolve the checkout in a temporary bare repository before allocating host resources. A research workspace,
    or one made with fixed_base (a Mode B probe), may start at an exact commit; fixed_base also allows a tag as
    `tag:<name>` (e.g. tag:v1.0.1, an adopted release)."""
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
    stores = [MIRROR] if research and base != "atlas" else []
    if pinned:
        stores.append(REPO_SNAPSHOT / ".git")
    for db in stores:
        if db.is_dir():
            try:
                run("-c", "protocol.file.allow=always", "fetch", "-q", "--depth=50", db.as_uri(), ref)
                break
            except GatewayError:
                continue
    else:
        run("fetch", "-q", "--depth=50", "origin", ref)
    start = base if pinned else f"refs/tags/{tag}^{{commit}}" if tag else f"refs/remotes/origin/{base}"
    if pinned and run("rev-parse", "--verify", "FETCH_HEAD^{commit}").strip() != base:
        raise GatewayError("the fetched object is not the requested commit")
    # An existing branch can be resumed, but cannot override a requested historical pin.
    result = subprocess.run(["git", "ls-remote", "--exit-code", "--heads", repo_url, f"refs/heads/{branch}"],
                            capture_output=True, timeout=60)
    if result.returncode not in (0, 2):
        raise GatewayError("could not check the workspace branch at its origin; retry creation")
    exists = result.returncode == 0
    if exists and branch != base:
        run("fetch", "-q", "--depth=50", "origin", f"+refs/heads/{branch}:refs/remotes/origin/{branch}")
        start = f"refs/remotes/origin/{branch}"
        if pinned and run("rev-parse", "--verify", start + "^{commit}").strip() != base:
            raise GatewayError("the existing branch differs from the pinned base; choose a new workspace branch")
    return start, exists


@contextmanager
def new_checkout(ws, repo_url, branch, base, *host_args, fixed_base=False):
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
        start, existed = prepare_checkout(ws, staged, repo_url, branch, base, host_args[0] == "ws-create", fixed_base)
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
            git(ws, "checkout", "-q", "-B", branch, start)
            yield git(ws, "rev-parse", "HEAD").strip(), existed
        except Exception:
            if allocated:
                rollback = subprocess.run(job_cmd("ws-retire", ws), capture_output=True, text=True, timeout=120)
                if rollback.returncode:
                    raise GatewayError(f"unfinished workspace {ws} was preserved; host cleanup failed: {rollback.stderr[-500:]}")
            shutil.rmtree(gd)
            raise


# The installed service selects one persistent checkout. Existing labels remain
# addressable for recovery. Never redirect a write to another workspace.
RESEARCH_SLOT = os.environ.get("CASCADE_RESEARCH_WORKSPACE") or "cascade-research"
TEST_SLOTS = {"e2e-pool-a": "research", "e2e-pool-b": "research", "e2e-pool-deps": "research",
              "e2e-pool-release": "release"}
PROBE_SLOT = "cascade-probe"


def check_slot(principal, ws, kind, probe=False):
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
        if (ws == RESEARCH_SLOT) != (kind == "research"):
            raise GatewayError(f"use the persistent research workspace {RESEARCH_SLOT}; "
                               "check its status before editing, or resume an existing legacy workspace")


def create_ws(principal: Principal, ws: str, base: str = "main", branch: str | None = None,
              release: str | None = None, build: str | None = None, purpose: str = "", bound: dict | None = None):
    if not (has(principal, "lean") or has(principal, "experiment")):
        raise Forbidden("creating a workspace needs the 'lean' or 'experiment' scope")
    check_ws_id(ws)
    check_slot(principal, ws, "research")
    branch = branch or f"lab/{ws}"
    if base.startswith("exp:"):
        if not re.fullmatch(r"exp:[0-9a-f]{40}", base):
            raise GatewayError("experimental base needs the full lowercase Git commit")
        base = base[4:]
    for b in (base, branch):
        if not BRANCH_RE.fullmatch(b):
            raise GatewayError(f"invalid branch name {b}")
    if branch in PROTECTED_BRANCHES:
        raise GatewayError(f"{branch} is protected; work on a research branch")
    fname = build or ordinary_build_name(release)
    ident = foundation_identity(fname)
    if ident["status"] != "verified-build":
        raise GatewayError(f"build {fname} did not verify on this server ({ident['status']}); choose another build")
    if ws == RESEARCH_SLOT and ws_meta_path(ws).exists():
        current = get_ws(ws)
        if (current.get("system") or current.get("kind", "research") != "research"
                or current.get("base") != base or current.get("branch") != branch
                or current.get("build_id") != ident["build_id"]):
            raise GatewayError(f"{ws} has a different checkout or build; inspect workspace_status before resuming")
        return {**current, "reused": True}
    with new_checkout(ws, REPO_URL, branch, base, "ws-create", ws, ident["build_id"]) as (start, _):
        m = {"ws": ws, "branch": branch, "base": base, "release": ident.get("release"), "foundation": fname,
             "build_id": ident["build_id"],
             "toolchain": ident["toolchain"]["elan"], "created_by": principal.name, "created_at": now(),
             "last_used_at": now(), "purpose": purpose[:300], "pinned": "explicit" if (build or release) else "ordinary",
             "commission": (bound or {}).get("commission"), "created_by_participant": (bound or {}).get("participant_id"),
             "head_at_creation": start}
        (STATE / "workspaces").mkdir(exist_ok=True)
        atomic_json(ws_meta_path(ws), m)
    return m


def touch_ws(ws):
    p = ws_meta_path(ws)
    m = json.loads(p.read_text())
    m["last_used_at"] = now()
    atomic_json(p, m)


def retire_ws(principal, ws, bound: dict | None = None, *, reason=None):
    require(principal, "lean")
    m = get_ws(ws)
    if ws == RESEARCH_SLOT:
        raise GatewayError("the persistent research workspace cannot be retired")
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
    if ws in TEST_SLOTS or (RESEARCH_SLOT and ws == PROBE_SLOT and m.get("probe")):
        # Keep both Git history and registration. Move metadata last, so a
        # partial archive blocks reallocation. The host keeps the locked UID.
        archive = STATE / "test-history" / ws / uuid.uuid4().hex
        archive.mkdir(parents=True)
        ws_gitdir(ws).rename(archive / "repo.git")
        ws_meta_path(ws).rename(archive / "workspace.json")
    return {"retired": ws, "note": "files kept under workspaces/.retired; unpublished work is not lost"}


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


def read_file(ws, path, max_bytes=MAX_FILE):
    get_ws(ws)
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
    with os.fdopen(fd, "rb") as f:
        if not stat.S_ISREG(os.fstat(f.fileno()).st_mode):
            raise GatewayError("not a regular file")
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


def write_file(ws, path, content: str):
    get_ws(ws)
    parts = _rel_parts(path)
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
# creator (CE-23 #423.6).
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
                 "started_at", "state", "event")

    def __init__(self, ws, profile, klass, connection, commission, tool, seq):
        self.id, self.ws, self.profile, self.klass = f"{ws}-{uuid.uuid4().hex[:12]}", ws, profile, klass
        self.connection, self.commission, self.tool, self.seq = connection, commission, tool, seq
        self.queued_at, self.started_at, self.state, self.event = time.time(), None, "queued", asyncio.Event()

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
    """One admission limit for every compute job the gateway starts (CE-16): checks, verifies, snippets, inspection,
    Lab, Python, lake, release checks (all through run_job) and each Beam call. A job over the limit waits in a queue
    instead of being refused. Order: research, then engineering, then test work; within a class, the workspace with
    the fewest running jobs first, then arrival. A running job is never preempted, and a waiting job rises one class
    for every AGE seconds it has waited, so lower-priority work always finishes. A slot is released however the job
    ends (completion, timeout, cancellation or client disconnect, process death).

    An admission hold (CE-21 L0; `admission-hold.json`, written by a heavy ops job such as deploy step 47) keeps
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
        self.publishing = True
        self._publish()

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


async def run_job(ws, profile, args, stdin: str | None = None, timeout: float = 3600, ticket: Ticket | None = None):
    """Run one sandboxed job once admitted (ADMISSION). `timeout` bounds the run, not the wait in the queue; a caller
    that disconnects while queued leaves the queue. Pass `ticket` (ADMISSION.ticket) to watch the job's queue state."""
    get_ws(ws)
    t = ticket or ADMISSION.ticket(ws, profile)
    job = t.id
    await ADMISSION.acquire(t)
    t0 = time.time()
    waited = round(t0 - t.queued_at, 2)
    try:
        proc = await asyncio.create_subprocess_exec(*job_cmd("run", job, ws, profile, *args),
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
            raise GatewayError(f"job {job} cancelled (timeout or client disconnect)")
        finally:
            JOBS.pop(job, None)
    finally:
        ADMISSION.release(t)
    touch_ws(ws)
    rec = {"job": job, "ws": ws, "profile": profile, "exit": proc.returncode, "secs": round(time.time() - t0, 2),
           "queue_secs": waited}
    _job_log(dict(rec, outcome="completed", **{"class": t.klass, "connection": t.connection}, **_caller(t)), args)
    return rec, out.decode(errors="replace"), err.decode(errors="replace")


def _caller(t) -> dict:
    """The calling commission and participant, when the call named them (the workspace's own origin is read from its
    record, separately)."""
    pid = CALL_PARTICIPANT.get()
    return {k: v for k, v in (("commission", t.commission), ("participant", pid)) if v}


def _job_log(rec, args):
    """One line per Lab/Python job in state/jobs/<UTC date>.jsonl, completed or stopped (timeout, cancelled)."""
    try:
        jd = ROOT / "state/jobs"
        if jd.exists():
            with open(jd / time.strftime("%Y-%m-%d.jsonl", time.gmtime()), "a") as f:
                f.write(json.dumps({**rec, "at": now(), "args": args[:8]}) + "\n")
    except OSError as e:
        print(f"job log failed: {e}", flush=True)


async def cancel_job(job):
    p = subprocess.run(job_cmd("cancel", job), capture_output=True, text=True, timeout=60)
    proc = JOBS.get(job)
    if proc and proc.returncode is None:
        proc.kill()
    return {"job": job, "stopped": p.returncode == 0}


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
    """Who may publish this workspace (#265). The lead (and the Owner) publish any workspace under their commission,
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
    if cur := build_currency(m):
        result["build_currency"] = cur
    return result


def publish(principal, ws, message: str, push: bool = True, bound: dict | None = None):
    require(principal, "lean")
    m = get_ws(ws)
    if m.get("kind") == "release":       # its origin is Cascade; it pushes only through release_publish
        raise GatewayError(f"{ws} is a release workspace (a Cascade checkout): publish it with release_publish")
    may_publish(m, bound)
    branch = m["branch"]
    if branch in PROTECTED_BRANCHES:
        raise Forbidden("refusing to publish to a protected branch")
    if not message or len(message) > 2000:
        raise GatewayError("a commit message (≤2000 chars) is required")
    git(ws, "add", "-A")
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
            message + f"\n\nCascade-Lab-Workspace: {ws}\nCascade-Lab-Foundation: {m['build_id']}"
            + (f"\nCascade-Lab-Commission: {bound['commission']}\nCascade-Lab-Participant: {bound['participant_id']}"
               if bound else ""))
    head = git(ws, "rev-parse", "HEAD").strip()
    res = {"committed": bool(staged), "commit": head, "files": staged[:200], "branch": branch}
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


def push_branch(ws, branch, head="HEAD"):
    if branch in PROTECTED_BRANCHES:
        raise Forbidden("refusing to push to a protected branch")
    key = STATE / "secrets/github-deploy-key"
    if not key.exists():
        return {"pushed": False, "why": "no GitHub credential installed on the server (Owner action)"}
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
    m = get_ws(ws)
    dirty = git(ws, "status", "--porcelain")
    if dirty.strip():
        return {"merged": False, "why": "workspace has uncommitted changes; publish or discard them first",
                "changes": dirty.splitlines()[:50]}
    branch = m["branch"]
    ref = upstream_ref(branch)
    head = git(ws, "rev-parse", "HEAD").strip()
    try:
        git(ws, "fetch", "-q", "--depth=50", "origin", f"+refs/heads/{branch}:{ref}")
    except GatewayError as exc:
        return {"merged": False, "head": head, "why": "workspace branch could not be fetched", "detail": str(exc)}
    upstream = git(ws, "rev-parse", "--verify", ref).strip()
    try:
        detail = git(ws, "merge", "--ff-only", "--no-overwrite-ignore", upstream)
    except GatewayError as exc:
        return {"merged": False, "head": head, "upstream": upstream,
                "why": "workspace could not fast-forward to its branch", "detail": str(exc)}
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
        # takes one admission slot for its duration (CE-16), after this workspace's earlier Beam call.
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
        get_ws(ws)
        if ws not in self.sessions:
            self.sessions[ws] = BeamSession(ws)
        return self.sessions[ws]

    def stop(self, ws):
        s = self.sessions.pop(ws, None)
        if s:
            asyncio.get_event_loop().create_task(s.stop()) if asyncio.get_event_loop().is_running() else None


BEAM = BeamManager()
