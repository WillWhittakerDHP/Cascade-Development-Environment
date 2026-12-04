"""Release workspaces (handoff item 0b; design: proposals/release-workspaces/DESIGN.md, Owner's answers 4 Dec):
work on Cascade's own sources on the server instead of the Owner's Mac.

A release workspace is a checkout of WillWhittakerDHP/Cascade on a `candidate/*` or `port/*` branch. Its Lean project
(NATIVE/LEAN) sits where a research workspace's foundation sits, so `file_*`, `lake`, `beam` and `lean_snippet` work
on it unchanged; Mathlib and its dependencies come from the server's shelf (deploy step 52) for the revision and
toolchain the checkout names, copy-on-write, offline. `release_check` builds the default targets (Cascade's Audit
among them) and writes a receipt; `release_publish` commits and pushes the branch to Cascade.

Informal (Owner, 4 Dec): no commission; every write is stamped with the connection, and the pull request to Cascade
is the review point. Adoption stays the Owner's: nothing here registers, verifies or adopts a build.
"""
from __future__ import annotations

import hashlib, json, os, re, subprocess, time

from . import core as C

RELEASE_REPO_URL = os.environ.get("CASCADE_RELEASE_REPO_URL", "https://github.com/WillWhittakerDHP/Cascade")
BRANCH_RE = re.compile(r"^(candidate|port)/[A-Za-z0-9][A-Za-z0-9._-]{0,80}$")
SHELF = C.ROOT / "shared/mathlib"
PROJECT = "NATIVE/LEAN"
RECEIPT = "RELEASE_CHECK.json"
EXCLUDE = (":(exclude,glob)**/.lake/**",)          # build outputs and the shelf overlay never enter a commit


def _sel_key(sel: str) -> str:
    m = re.match(r"^leanprover/lean4:v([0-9]+\.[0-9]+\.[0-9]+(?:-rc[0-9]+)?)$", sel or "")
    if not m:
        raise C.GatewayError(f"{PROJECT}/lean-toolchain names {sel!r}; expected leanprover/lean4:vX.Y.Z")
    return f"lean{m[1]}"


def pins(ws: str) -> dict:
    """What the checkout asks for, and whether the server can serve it offline. Reads workspace files as the
    gateway (never root); cascade-job checks the answer against the host again."""
    sel = C.read_file(ws, f"{PROJECT}/lean-toolchain").strip()
    man = json.loads(C.read_file(ws, f"{PROJECT}/lake-manifest.json"))
    want = {p["name"]: p.get("rev") for p in man.get("packages", [])}
    if "mathlib" not in want:
        raise C.GatewayError(f"{PROJECT}/lake-manifest.json pins no mathlib")
    key = f"{_sel_key(sel)}--{want['mathlib']}"
    shelf = SHELF / key / "shelf.json"
    offered = sorted(p.name for p in SHELF.iterdir() if (p / "shelf.json").is_file()) if SHELF.is_dir() else []
    if not shelf.is_file():
        raise C.GatewayError(
            f"the checkout needs Mathlib {want['mathlib'][:12]} built with {sel}; the server's shelf has "
            f"{offered or 'nothing yet'}. Register a build with that toolchain and Mathlib (a candidate will do; "
            "PR to VERSIONS.json), and deploy steps 40 50 52.")
    have = json.loads(shelf.read_text())["packages"]
    diff = {n: {"checkout": r, "shelf": have.get(n)} for n, r in want.items() if have.get(n) != r}
    if diff:
        raise C.GatewayError(f"the checkout's lake-manifest differs from the shelf's {key}: {diff}; a release build "
                             "here uses the shelf's exact revisions (nothing is fetched or substituted)")
    return {"toolchain": sel, "shelf": key, "mathlib_rev": want["mathlib"], "packages": want}


def _pin(ws: str) -> dict:
    p = pins(ws)
    r = subprocess.run(C.job_cmd("release-pin", ws, p["toolchain"], p["shelf"]), capture_output=True, text=True,
                       timeout=120)
    if r.returncode:
        raise C.GatewayError(f"pin refused: {(r.stderr or r.stdout)[-500:]}")
    m = C.get_ws(ws)
    m.update(toolchain=p["toolchain"], shelf=p["shelf"], mathlib_rev=p["mathlib_rev"])
    C.atomic_json(C.ws_meta_path(ws), m)
    return p


def _release_ws(ws: str) -> dict:
    m = C.get_ws(ws)
    if m.get("kind") != "release":
        raise C.GatewayError(f"{ws} is a research workspace; release tools work on release workspaces "
                             "(release_workspace_create)")
    if m.get("retired_at"):
        raise C.GatewayError(f"{ws} is retired")
    return m


def create(principal: C.Principal, ws: str, branch: str, base: str = "main", purpose: str = "") -> dict:
    C.require(principal, "lean")
    C.check_ws_id(ws)
    if C.ws_meta_path(ws).exists():
        raise C.GatewayError(f"workspace {ws} already exists")
    if not BRANCH_RE.match(branch or ""):
        raise C.GatewayError("branch: candidate/<name> or port/<name> (main and tags are never written)")
    if not C.BRANCH_RE.match(base or ""):
        raise C.GatewayError(f"invalid base branch {base}")
    r = subprocess.run(C.job_cmd("ws-create-release", ws), capture_output=True, text=True, timeout=120)
    if r.returncode:
        raise C.GatewayError(f"workspace creation refused: {r.stderr[-500:] or r.stdout[-500:]}")
    (C.STATE / "git").mkdir(exist_ok=True)
    gd = C.ws_gitdir(ws)
    subprocess.run(["git", "init", "-q", "--bare", str(gd)], check=True, env={"PATH": "/usr/bin:/bin", "HOME": str(C.STATE)})
    C.git(ws, "config", "core.bare", "false")
    C.git(ws, "remote", "add", "origin", RELEASE_REPO_URL)
    C.git(ws, "fetch", "-q", "--depth=50", "origin", f"+refs/heads/{base}:refs/remotes/origin/{base}")
    exists = subprocess.run(["git", "ls-remote", "--exit-code", "--heads", RELEASE_REPO_URL, branch],
                            capture_output=True, timeout=60).returncode == 0
    if exists:
        C.git(ws, "fetch", "-q", "--depth=50", "origin", f"+refs/heads/{branch}:refs/remotes/origin/{branch}")
    C.git(ws, "checkout", "-q", "-B", branch, f"refs/remotes/origin/{branch if exists else base}")
    m = {"ws": ws, "kind": "release", "repository": RELEASE_REPO_URL, "branch": branch, "base": base,
         "branch_existed": exists, "release": None, "foundation": None, "build_id": None, "toolchain": None,
         "created_by": principal.name, "created_at": C.now(), "last_used_at": C.now(), "purpose": purpose[:300],
         "commission": None, "created_by_participant": None, "head_at_creation": C.git(ws, "rev-parse", "HEAD").strip()}
    (C.STATE / "workspaces").mkdir(exist_ok=True)
    C.atomic_json(C.ws_meta_path(ws), m)
    try:
        m["pins"] = _pin(ws)
        m["ready"] = True
    except C.GatewayError as e:
        m["ready"] = False
        m["not_ready"] = str(e)          # the checkout exists; fix the pins on the branch and run release_check
    return m


def lean_tree_digest(root) -> tuple[str, int]:
    rows = []
    for d, dirs, names in os.walk(root):
        dirs[:] = [x for x in dirs if x != ".lake" and not x.startswith(".")]
        for n in names:
            if n.endswith(".lean"):
                p = os.path.join(d, n)
                with open(p, "rb") as f:
                    rows.append(f"{hashlib.sha256(f.read()).hexdigest()}  {os.path.relpath(p, root)}")
    return hashlib.sha256("\n".join(sorted(rows)).encode()).hexdigest(), len(rows)


async def check(principal: C.Principal, ws: str, targets: list[str] | None = None) -> dict:
    C.require(principal, "lean")
    m = _release_ws(ws)
    if targets and (len(targets) > 20 or any(not re.match(r"^[A-Za-z0-9_.+:]{1,120}$", t) for t in targets)):
        raise C.GatewayError("targets: up to 20 Lake target names (default: the project's default targets)")
    p = _pin(ws)
    head = C.git(ws, "rev-parse", "HEAD").strip()
    dirty = [ln for ln in C.git(ws, "status", "--porcelain", "--", ".", *EXCLUDE).splitlines()]
    digest, nfiles = lean_tree_digest(C.WS_ROOT / ws / "repo" / PROJECT)
    t0 = time.time()
    rec, out, err = await C.run_job(ws, "elab", ["release-check", *(targets or [])], timeout=3600)
    try:
        res = json.loads(out.strip().splitlines()[-1])
    except (ValueError, IndexError):
        res = {"ok": False, "error": (err or out)[-3000:]}
    receipt = {"schema": "CASCADE-RELEASE-CHECK-1", "workspace": ws, "repository": m["repository"],
               "branch": m["branch"], "head": head, "uncommitted_changes": len(dirty),
               "lean_tree_sha256": digest, "lean_files": nfiles, "toolchain": p["toolchain"],
               "lean": res.get("lean"), "mathlib_rev": p["mathlib_rev"], "shelf": p["shelf"],
               "packages": p["packages"], "targets": targets or "default", "ok": bool(res.get("ok")),
               "jobs": res.get("jobs"), "failed": res.get("failed", []), "errors": res.get("errors", []),
               "sorry_warnings": res.get("sorry_warnings"), "audit": res.get("audit", []),
               "axioms": res.get("axioms"), "fetched_anything": res.get("fetched_anything"),
               "secs": round(time.time() - t0, 1), "checked_at": C.now(), "checked_by": principal.name,
               "server_job": rec.get("job"), "exit": rec.get("exit"),
               "verification": "lake build of the checkout's Lean project in the research sandbox (no network), "
                               "Mathlib and dependencies from the server's shelf at the manifest's exact revisions; "
                               "the default targets include Cascade's Audit (route links, route independence, axioms, "
                               "compiler substitutions). Not an adoption."}
    C.write_file(ws, RECEIPT, json.dumps(receipt, indent=1) + "\n")
    C.touch_ws(ws)
    return {**receipt, "receipt": RECEIPT, "tail": res.get("tail", "")}


def publish(principal: C.Principal, ws: str, message: str) -> dict:
    C.require(principal, "lean")
    m = _release_ws(ws)
    if not BRANCH_RE.match(m["branch"]):
        raise C.Forbidden("release workspaces push only candidate/* and port/* branches")
    if not message or len(message) > 2000:
        raise C.GatewayError("a commit message (≤2000 chars) is required")
    C.git(ws, "add", "-A", "--", ".", *EXCLUDE)
    staged = [x for x in C.git(ws, "diff", "--cached", "--name-only", "-z").split("\0") if x]
    committed = None
    if staged:
        for rel in staged:
            fp = C.WS_ROOT / ws / "repo" / rel
            if fp.is_file() and not fp.is_symlink() and any(k in fp.open("rb").read(1_000_000) for k in C.PROTECTED_MARKERS):
                C.git(ws, "reset", "-q")
                raise C.Forbidden(f"{rel} looks like protected case-bank material; it was not committed")
        C.git(ws, "-c", f"user.name={principal.name} (Cascade Lab {ws})", "-c",
              "user.email=cascade-lab@users.noreply.github.com", "commit", "-q",
              f"--author={principal.name} via Cascade Lab <cascade-lab@users.noreply.github.com>", "-m",
              message + f"\n\nCascade-Lab-Workspace: {ws}\nCascade-Lab-Release-Toolchain: {m.get('toolchain')}\n"
              f"Cascade-Lab-Mathlib-Shelf: {m.get('shelf')}\nCascade-Research-Via: informal")
        committed = C.git(ws, "rev-parse", "HEAD").strip()
    res = {"committed": bool(committed), "commit": committed or C.git(ws, "rev-parse", "HEAD").strip(),
           "files": staged[:200], "branch": m["branch"], "push": push(ws, m["branch"])}
    return res


def push(ws: str, branch: str) -> dict:
    if not BRANCH_RE.match(branch):
        raise C.Forbidden("refusing to push outside candidate/* and port/*")
    key = C.STATE / "secrets/cascade-release-key"
    if not key.exists():
        return {"pushed": False, "why": "no Cascade push key on the server yet (Owner: `cascade-admin release key`, "
                                        "then add it to Cascade as a deploy key with write access)"}
    ssh = (f"ssh -i {key} -o IdentitiesOnly=yes -o StrictHostKeyChecking=yes "
           f"-o UserKnownHostsFile={C.STATE}/secrets/known_hosts")
    url = RELEASE_REPO_URL.replace("https://github.com/", "git@github.com:") + ".git"
    p = subprocess.run(["git", f"--git-dir={C.ws_gitdir(ws)}", "-c", "core.hooksPath=/dev/null", "push", url,
                        f"HEAD:refs/heads/{branch}"],
                       env={"PATH": "/usr/bin:/bin", "HOME": str(C.STATE), "GIT_SSH_COMMAND": ssh,
                            "GIT_TERMINAL_PROMPT": "0"}, capture_output=True, text=True, timeout=300)
    return {"pushed": p.returncode == 0, "detail": (p.stderr or p.stdout)[-600:],
            "compare": f"{RELEASE_REPO_URL}/compare/main...{branch}" if p.returncode == 0 else None}


def register(mcp, me, RO):
    """Add the release tools to the gateway's MCP server; returns the REST operations."""

    @mcp.tool()
    async def release_workspace_create(workspace: str, branch: str, base: str = "main", purpose: str = "") -> dict:
        """Create a release workspace: a checkout of Cascade itself (WillWhittakerDHP/Cascade) on `branch`
        (candidate/<name> or port/<name>; an existing branch is checked out, otherwise it starts from `base`), for
        work on Cascade's own sources, e.g. proof repairs for a new toolchain. Its Lean project (NATIVE/LEAN) is where
        a foundation usually is, so file_read/file_write, lake (build …), beam and lean_snippet work on it as usual;
        the toolchain is the checkout's lean-toolchain, and Mathlib comes from the server's shelf at the manifest's
        exact revisions (offline). Says `ready: false` with the fix when the server can't serve those pins.
        Informal: no commission; the pull request to Cascade is the review."""
        return create(me(), workspace, branch, base, purpose)

    @mcp.tool()
    async def release_check(workspace: str, targets: list[str] | None = None) -> dict:
        """Build a release workspace's Lean project (default targets, which include Cascade's Audit: route links,
        route independence, axioms, compiler substitutions) in the sandbox, and write the receipt RELEASE_CHECK.json
        into the checkout: head, Lean tree digest, toolchain, Mathlib revision, failed modules, the Audit's report,
        axioms, time. Re-reads the toolchain and manifest first, so a branch that moves to another toolchain is
        re-pinned. Incremental: later checks rebuild only what changed. Evidence for a PR, not an adoption."""
        return await check(me(), workspace, targets)

    @mcp.tool()
    async def release_publish(workspace: str, message: str) -> dict:
        """Commit a release workspace's changes (never .lake build outputs) and push its candidate/* or port/*
        branch to Cascade. main and tags are never written. Returns the compare link for opening the PR. Informal:
        stamped with your connection."""
        return publish(me(), workspace, message)

    # REST takes the tools' own argument names (`workspace`), as MCP does
    return {"release_workspace_create": (lambda workspace, **k: create(me(), workspace, **k), False),
            "release_check": (lambda workspace, **k: check(me(), workspace, **k), True),
            "release_publish": (lambda workspace, **k: publish(me(), workspace, **k), False)}
