"""Release workspaces (item 0b): pins against the Mathlib shelf, branch rules, the publish guard, and cascade-job's
release-pin checks.   python3 CascadeServer/tests/release_test.py   (needs the gateway's requirements; the
cascade-job part runs only as root, against a scratch root, and creates no users or mounts)
Creating a workspace needs GitHub and the server; e2e's `release` step covers it there.
"""
import json, os, subprocess, sys, tempfile
from pathlib import Path
REPO = Path(__file__).resolve().parents[2]
T = Path(tempfile.mkdtemp(prefix="release-test-"))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "gw"))
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import app as A, core as C, release as RL  # noqa: E402
P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:300]}]" if not c else ""))


def refused(fn, *a, want=""):
    try:
        fn(*a); return False, "not refused"
    except C.GatewayError as e:
        return want in str(e), str(e)


REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
SEL = "leanprover/lean4:v4.36.0"
KEY = f"lean4.36.0--{REV}"
PKGS = {"mathlib": REV, "batteries": "b4b25a3886a1" + "0" * 28, "aesop": "66ff77cf0c4c" + "0" * 28}
shelf = T / "shared/mathlib" / KEY
(shelf / "packages").mkdir(parents=True)
(shelf / "shelf.json").write_text(json.dumps({"toolchain": SEL, "packages": PKGS}))
(T / "gw/workspaces").mkdir(parents=True)


def make_ws(ws, sel=SEL, pk=PKGS, kind="release"):
    d = T / "workspaces" / ws / "repo" / "NATIVE/LEAN"
    d.mkdir(parents=True, exist_ok=True)
    (d / "lean-toolchain").write_text(sel + "\n")
    (d / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": n, "rev": r} for n, r in pk.items()]}))
    C.atomic_json(C.ws_meta_path(ws), {"ws": ws, "kind": kind, "branch": "candidate/x", "repository": RL.RELEASE_REPO_URL})


make_ws("rel-a")
p = RL.pins("rel-a")
check(p["shelf"] == KEY and p["toolchain"] == SEL and p["mathlib_rev"] == REV, "pins: toolchain and Mathlib find the shelf entry", p)
make_ws("rel-b", sel="leanprover/lean4:v4.35.0")
ok, e = refused(RL.pins, "rel-b", want="Register a build")
check(ok and "lean4.36.0--" in e, "another toolchain: refused, naming what the shelf has and the fix", e)
make_ws("rel-c", pk={**PKGS, "aesop": "1" * 40})
ok, e = refused(RL.pins, "rel-c", want="differs from the shelf")
check(ok and "aesop" in e, "a dependency at another revision: refused, never substituted", e)
make_ws("rel-d", sel="leanprover/lean4:nightly")
check(refused(RL.pins, "rel-d", want="expected leanprover/lean4")[0], "an unregistered toolchain form is refused")
make_ws("rel-e", pk={"batteries": PKGS["batteries"]})
check(refused(RL.pins, "rel-e", want="pins no mathlib")[0], "a manifest without Mathlib is refused")

for b, good in (("candidate/1.0.1-rc.2", True), ("port/lean4.37", True), ("main", False), ("release/1.0.1-rc.1", False),
                ("candidate/../main", False), ("candidate/", False), ("refs/tags/v1.0.0", False), ("port/x y", False)):
    check(bool(RL.BRANCH_RE.match(b)) == good, f"branch {b!r} {'allowed' if good else 'refused'}")

prin = C.Principal("t1", "oauth:Claude", ["lean"])
pub = C.Principal("t9", "oauth:Owner", ["lean", "release"])
make_ws("res-a", kind="research")
try:   # Owner, 6 Dec 2026: pushing to Cascade needs `release`, not `lean`
    RL.publish(prin, "rel-a", "x"); check(False, "release_publish refuses a lean-only connection")
except C.Forbidden as e:
    check("release" in str(e), "release_publish refuses a lean-only connection, naming the permission", e)
check(RL.create.__code__ is not None and A.tool_scope("release_workspace_create") == "lean"
      and A.tool_scope("release_check") == "lean", "creating and checking release workspaces stay under lean")
ok, e = refused(RL.publish, pub, "res-a", "x", want="research workspace")
check(ok, "release_publish refuses a research workspace", e)
ok, e = refused(C.publish, prin, "rel-a", "x", want="release_publish")
check(ok, "workspace_publish refuses a release workspace (its origin is Cascade)", e)
check(RL.push("rel-a", "candidate/x")["pushed"] is False and "release key" in RL.push("rel-a", "candidate/x")["why"],
      "without the Owner's key nothing is pushed, and the reply says how to install it")
try:
    RL.push("rel-a", "main"); check(False, "push to main refused")
except C.Forbidden:
    check(True, "push to main refused")
check({"release_workspace_create", "release_check", "release_publish"} <= set(A.mcp._tool_manager._tools)
      and A.tool_scope("release_check") == "lean" and A.tool_scope("release_publish") == "release",
      "three release tools: create and check need lean, publish needs release")
check("release" in C.SCOPES and "release" not in C.RESEARCH, "release is its own permission, not part of research")
# REST: the e2e runs through /api/v1 with the tools' own argument names (a mismatch failed live, 4 Dec)
A.PRINCIPAL.set(pub)
try:
    A.REST["release_publish"][0](workspace="res-a", message="x"); check(False, "REST release_publish refuses a research workspace")
except C.GatewayError as e:
    check("research workspace" in str(e), "REST release_publish takes `workspace` and reaches the guard", e)
A.PRINCIPAL.set(prin)
try:
    A.REST["release_publish"][0](workspace="rel-a", message="x"); check(False, "REST release_publish needs release")
except C.Forbidden as e:
    check("release" in str(e), "REST release_publish refuses a lean-only connection", e)
try:
    import asyncio
    asyncio.run(A.REST["release_workspace_create"][0](workspace="BAD ID", branch="candidate/x")); check(False, "REST create")
except C.GatewayError as e:
    check("workspace id" in str(e), "REST release_workspace_create takes `workspace`", e)
lw = {w["ws"]: w for w in C.list_ws()}
check(lw["rel-a"]["kind"] == "release" and lw["res-a"]["kind"] == "research", "workspace_list says which kind")
d = T / "workspaces/rel-a/repo/NATIVE/LEAN"
(d / "A.lean").write_text("x"); (d / ".lake/build").mkdir(parents=True); (d / ".lake/build/B.lean").write_text("y")
check(RL.lean_tree_digest(d)[1] == 1, "the receipt's tree digest counts sources, not .lake")

# ---- Mode B probes (decision sheet D2): release-shaped, never published, by mechanism and not by name only
for b, good in (("probe/swap-1", True), ("probe/", False), ("probe/../main", False), ("candidate/x", False)):
    check(bool(RL.PROBE_RE.match(b)) == good, f"probe branch {b!r} {'allowed' if good else 'refused'}")
check(not RL.BRANCH_RE.match("probe/swap-1"), "a probe branch is not a publishable branch name")
ok, e = refused(RL.create, prin, "prb-x", "candidate/x", "main", "", True, want="probe/<name>")
check(ok, "probe=true with a candidate/* branch is refused", e)
ok, e = refused(RL.create, prin, "prb-y", "probe/x", "main", "", False, want="probe=true")
check(ok, "a probe/* branch without probe=true is refused, and the reply names probe=true", e)
ok, e = refused(RL.create, C.Principal("t3", "oauth:X", ["inspect"]), "prb-z", "probe/x", "main", "", True,
                want="lean")
check(ok or "lean" in e, "creating a probe needs lean", e)
make_ws("prb-a")
mp = json.loads(C.ws_meta_path("prb-a").read_text())
mp.update(probe=True, publishable=False, branch="probe/swap-1")
C.atomic_json(C.ws_meta_path("prb-a"), mp)
for who, p_ in (("a lean-only connection", prin), ("the Owner with release", pub)):
    try:
        RL.publish(p_, "prb-a", "x"); check(False, f"release_publish refuses a probe for {who}")
    except C.Forbidden as e:
        check("probe" in str(e) and "never published" in str(e), f"release_publish refuses a probe for {who}", e)
mp.update(branch="candidate/sneaky")                # flag set, branch renamed: still refused by the flag
C.atomic_json(C.ws_meta_path("prb-a"), mp)
try:
    RL.push("prb-a", "candidate/sneaky"); check(False, "push refuses a probe even on a candidate/* branch name")
except C.Forbidden as e:
    check("probe" in str(e), "push refuses a probe even on a candidate/* branch name", e)
s1 = RL._build_slot({"workspace": "prb-a"})
s2 = RL._build_slot({"workspace": "other"})
check(s1 is not None and s2 is None, "release builds are serialized: a second slot is refused while one is held")
s1.close()
s3 = RL._build_slot({"workspace": "prb-a"})
check(s3 is not None, "the slot is free again once the build ends")
s3.close()

# ---- cascade-job release-pin (root only): checks the gateway's answer against the host, never reads the checkout
# ---- The checked source is kept with the receipt (CE-23 #423.8): a patch from the base commit to the checked tree,
# tracked and untracked, without .lake or the receipt, read through a temporary index (the workspace's is untouched).
def sh(*a, cwd=None):
    return subprocess.run(a, cwd=cwd, check=True, capture_output=True, text=True).stdout.strip()


ws = "probe-src"
wt = T / "workspaces" / ws / "repo"
(wt / "NATIVE/LEAN/Form").mkdir(parents=True)
gd = C.ws_gitdir(ws); gd.parent.mkdir(parents=True, exist_ok=True)
G = ["git", f"--git-dir={gd}", f"--work-tree={wt}", "-c", "user.name=t", "-c", "user.email=t@t"]
sh("git", "init", "-q", "--bare", str(gd))
(wt / "NATIVE/LEAN/Form/Pres.lean").write_text("theorem a : True := trivial\n")
(wt / "NATIVE/LEAN/Form/Types.lean").write_text("-- caller\n")
sh(*G, "add", "-A"); sh(*G, "commit", "-qm", "base")
base = sh(*G, "rev-parse", "HEAD")
(wt / "NATIVE/LEAN/Form/Pres.lean").write_text("theorem a : True := by trivial\ntheorem b : True := trivial\n")
(wt / "NATIVE/LEAN/Form/New.lean").write_text("-- a new witness\n")
(wt / "NATIVE/LEAN/.lake/build").mkdir(parents=True); (wt / "NATIVE/LEAN/.lake/build/x.olean").write_text("junk")
(wt / RL.RECEIPT).write_text("{}")
idx_before = sh(*G, "status", "--porcelain")
patch, nf = RL.source_patch(ws, base)
check(nf == 2 and "New.lean" in patch and "theorem b" in patch and ".lake" not in patch and RL.RECEIPT not in patch,
      "source patch: modified and untracked files, no build output, no receipt", (nf, patch[:300]))
check(sh(*G, "status", "--porcelain") == idx_before, "source patch: the workspace's own index is untouched")
rt = T / "restore"; sh("git", "clone", "-q", str(gd), str(rt)); sh("git", "checkout", "-q", base, cwd=rt)
subprocess.run(["git", "apply", "--binary", "-"], cwd=rt, input=patch, text=True, check=True)
check(RL.lean_tree_digest(rt / "NATIVE/LEAN") == RL.lean_tree_digest(wt / "NATIVE/LEAN"),
      "source patch: base + patch rebuilds the checked tree (same Lean tree digest)")
rc = {"checked_at": "2026-12-16T05:00:00Z", "source": {"base_commit": base}}
kept = RL._keep_receipt(ws, rc, None, patch)
kp = RL.RECEIPTS / ws / "2026-12-16T050000Z.patch"
check(kp.read_text() == patch and json.loads((RL.RECEIPTS / kept).read_text())["source"]["patch"] == f"{ws}/{kp.name}",
      "the patch is kept beside the kept receipt, which names it")
check("commission" in RL.check.__code__.co_varnames and "participant_id" in RL.check.__code__.co_varnames,
      "release_check takes the caller's commission and participant")

if os.getuid() == 0:
    J = REPO / "CascadeServer/sbin/cascade-job"
    env = dict(os.environ, CASCADE_ROOT_OVERRIDE=str(T))
    (T / "mounts").mkdir(exist_ok=True)
    (T / "shared/elan/toolchains/leanprover--lean4---v4.36.0/bin").mkdir(parents=True)
    (T / "shared/elan/toolchains/leanprover--lean4---v4.36.0/bin/lean").write_text("")
    (T / "mounts/rel-a.json").write_text(json.dumps({"ws": "rel-a", "kind": "release", "toolchain": None, "shelf": None}))
    (T / "mounts/res-a.json").write_text(json.dumps({"ws": "res-a", "build_id": "x"}))

    def job(*a):
        r = subprocess.run([sys.executable, "-I", str(J), *a], capture_output=True, text=True, env=env)
        return r.returncode, (r.stdout + r.stderr)
    rc, o = job("release-pin", "rel-a", SEL, KEY)
    pin = json.loads((T / "mounts/rel-a.json").read_text())
    check(rc == 0 and pin["toolchain"] == SEL and pin["shelf"] == KEY, "release-pin records toolchain and shelf", o)
    for args, why in ((["rel-a", "leanprover/lean4:v4.35.0", KEY], "a toolchain not installed"),
                      (["rel-a", SEL, f"lean4.35.0--{REV}"], "a shelf entry that doesn't exist"),
                      (["rel-a", SEL, "../../etc"], "a path as shelf key"), (["rel-a", "x; rm -rf /", KEY], "shell text"),
                      (["res-a", SEL, KEY], "a research workspace")):
        rc, o = job("release-pin", *args)
        check(rc != 0, f"release-pin refuses {why}", o)
    (shelf / "shelf.json").write_text(json.dumps({"toolchain": "leanprover/lean4:v4.35.0", "packages": PKGS}))
    rc, o = job("release-pin", "rel-a", SEL, KEY)
    check(rc != 0 and "not built with" in o, "release-pin refuses a shelf entry built with another toolchain", o)
else:
    print("SKIP cascade-job checks (not root)")
print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
