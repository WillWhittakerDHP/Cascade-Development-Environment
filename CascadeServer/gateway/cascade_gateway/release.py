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
PROBE_RE = re.compile(r"^probe/[A-Za-z0-9][A-Za-z0-9._-]{0,80}$")
NO_PUSH = "no-push://probe-workspaces-are-never-published"
BUILD_SLOTS = max(1, int(os.environ.get("CASCADE_RELEASE_BUILD_SLOTS", "1")))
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


def create(principal: C.Principal, ws: str, branch: str, base: str = "main", purpose: str = "",
           probe: bool = False) -> dict:
    """A release workspace, or with `probe` a release-shaped PROBE (Mode B, decision sheet D2): the same checkout,
    pins and checks, on a local `probe/*` branch that is never published. Both need only `lean`; neither grants or
    needs `release`."""
    C.require(principal, "lean")
    C.check_ws_id(ws)
    if C.ws_meta_path(ws).exists():
        raise C.GatewayError(f"workspace {ws} already exists")
    if probe:
        if not PROBE_RE.match(branch or ""):
            raise C.GatewayError("a probe's branch is probe/<name> (local to the server, never pushed)")
    elif not BRANCH_RE.match(branch or ""):
        raise C.GatewayError("branch: candidate/<name> or port/<name> (main and tags are never written); for an "
                             "experimental substitution use probe=true with probe/<name>")
    if not C.BRANCH_RE.match(base or ""):
        raise C.GatewayError(f"invalid base branch {base}")
    with C.new_checkout(ws, RELEASE_REPO_URL, branch, base, "ws-create-release", ws) as (start, exists):
        m = {"ws": ws, "kind": "release", "repository": RELEASE_REPO_URL, "branch": branch, "base": base,
             "branch_existed": exists, "release": None, "foundation": None, "build_id": None, "toolchain": None,
             "created_by": principal.name, "created_at": C.now(), "last_used_at": C.now(), "purpose": purpose[:300],
             "commission": None, "created_by_participant": None, "head_at_creation": start}
        if probe:
            m.update(probe=True, publishable=False)
            C.git(ws, "remote", "set-url", "--push", "origin", NO_PUSH)     # a second lock besides the flag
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
    slot = _build_slot()
    if slot is None:
        raise C.GatewayError(f"all {BUILD_SLOTS} release-build slot(s) are busy (substitution and release builds are "
                             "serialized; each can take most of an hour): retry when the running build finishes")
    try:
        return await _check(principal, ws, m, targets)
    finally:
        slot.close()


def _build_slot():
    """One of BUILD_SLOTS exclusive locks, or None when all are held."""
    import fcntl
    d = C.STATE / "locks"
    d.mkdir(exist_ok=True)
    for i in range(BUILD_SLOTS):
        f = open(d / f"release-build-{i}.lock", "w")
        try:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
            return f
        except BlockingIOError:
            f.close()
    return None


async def _check(principal: C.Principal, ws: str, m: dict, targets) -> dict:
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
               "imports": res.get("imports"), "books": res.get("books"), "partition": res.get("partition"),
               "probe": bool(m.get("probe")), "base": m.get("base"),
               "verification": "lake build of the checkout's Lean project in the research sandbox (no network), "
                               "Mathlib and dependencies from the server's shelf at the manifest's exact revisions; "
                               "the default targets include Cascade's Audit (route links, route independence, axioms, "
                               "compiler substitutions), and Cascade's own import rules, book boundary and book "
                               "partition run on the compiled import graph. Not an adoption."
                               + (" A PROBE: an experimental substitution, never published." if m.get("probe") else "")}
    C.write_file(ws, RECEIPT, json.dumps(receipt, indent=1) + "\n")
    C.touch_ws(ws)
    return {**receipt, "receipt": RECEIPT, "tail": res.get("tail", "")}


def _refuse_probe(m: dict):
    if m.get("probe") or m.get("publishable") is False or PROBE_RE.match(m.get("branch") or ""):
        raise C.Forbidden(f"{m.get('ws')} is a probe workspace (Mode B): its substitutions are experiments and are "
                          "never published, whatever the connection's permissions. To propose the change, make a "
                          "release workspace on a candidate/* branch and apply it there.")


def publish(principal: C.Principal, ws: str, message: str) -> dict:
    _refuse_probe(C.get_ws(ws))          # before the permission check: no grant publishes a probe
    C.require(principal, "release")      # pushing to Cascade is its own grant (Owner, 6 Dec 2026), not `lean`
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
    _refuse_probe(C.get_ws(ws))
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
    async def release_workspace_create(workspace: str, branch: str, base: str = "main", purpose: str = "",
                                       probe: bool = False) -> dict:
        """Create a release workspace: a checkout of Cascade itself (WillWhittakerDHP/Cascade) on `branch`
        (candidate/<name> or port/<name>; an existing branch is checked out, otherwise it starts from `base`), for
        work on Cascade's own sources, e.g. proof repairs for a new toolchain. Its Lean project (NATIVE/LEAN) is where
        a foundation usually is, so file_read/file_write, lake (build …), beam and lean_snippet work on it as usual;
        the toolchain is the checkout's lean-toolchain, and Mathlib comes from the server's shelf at the manifest's
        exact revisions (offline). Says `ready: false` with the fix when the server can't serve those pins.
        Informal: no commission; the pull request to Cascade is the review.
        probe=true (Mode B, real substitution): the same release-shaped workspace on a local probe/<name> branch,
        for replacing a declaration in Cascade itself and rebuilding to verify what `lab dir compare` predicted.
        A probe can be checked with release_check but is never published: release_publish refuses it whatever the
        connection's permissions, and its checkout has no push URL."""
        return create(me(), workspace, branch, base, purpose, probe)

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
