"""What a workspace that comes forward to the current main keeps of its work where main changed the same files (core.renew).
    python3 CascadeServer/tests/bring_forward_test.py
"""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
T = Path(tempfile.mkdtemp(prefix="forward-test-"))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "gw"), CASCADE_REPO_SNAPSHOT=str(T / "absent"), CASCADE_UNIT_ACTIVE="false",
                  GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_SYSTEM="/dev/null")
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import core as C  # noqa: E402

failed = 0


def ok(good, what, seen=""):
    global failed
    failed += not good
    print(("PASS " if good else "FAIL ") + what + ("" if good else f"\n     {str(seen)[:900]}"))


def g(at, *a):
    return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-C", str(at), *a], check=True, capture_output=True, text=True).stdout.strip()


def commit(at, files):
    for p, t in files.items():
        (at / p).parent.mkdir(parents=True, exist_ok=True)
        (at / p).write_text(t)
    g(at, "add", "-A"); g(at, "commit", "-qm", "x")
    return g(at, "rev-parse", "HEAD")


BODY = "".join(f"-- line {i}\n" for i in range(20))
src, repo = T / "src", T / "workspaces/w/repo"
subprocess.run(["git", "init", "-qb", "main", str(src)], check=True)
M = "CascadeMemory/"
old = commit(src, {f"{M}Old/{n}.lean": BODY for n in ("Moved", "Both", "Clash", "Gone")})
(src / M / "New").mkdir(); g(src, "mv", M + "Old/Moved.lean", M + "New/Moved.lean"); g(src, "rm", "-q", M + "Old/Gone.lean")
main = commit(src, {M + "Old/Both.lean": BODY.replace("line 1\n", "line one\n"), M + "Old/Clash.lean": BODY.replace("line 9\n", "main's line\n"), "ci/tree.json": '{"served": true}'})
C.MIRROR.parent.mkdir(parents=True); subprocess.run(["git", "clone", "-q", "--mirror", str(src), str(C.MIRROR)], check=True)
repo.parent.mkdir(parents=True); C.ws_gitdir("w").parent.mkdir(parents=True); (C.STATE / "workspaces").mkdir()
subprocess.run(["git", "clone", "-q", f"--separate-git-dir={C.ws_gitdir('w')}", str(src), str(repo)], check=True)
g(repo, "checkout", "-qB", "lab/w", old)
mine = BODY.replace("line 9\n", "hours of work\n")
commit(repo, {f"{M}Old/{n}.lean": mine for n in ("Moved", "Both")})
for p in ("Old/Clash.lean", "Old/Gone.lean", "Old/Own.lean"):
    (repo / M / p).write_text(mine)
C.atomic_json(C.ws_meta_path("w"), {"ws": "w", "kind": "research", "branch": "lab/w", "base": "main", "head_at_creation": old, "commission": "B9-A01"})
C.renew("w", C.get_ws("w"))
read = lambda p: (repo / M / p).read_text() if (repo / M / p).exists() else None  # noqa: E731
ok(g(repo, "rev-parse", "HEAD^") == main, "it stands on the current main")
ok(read("New/Moved.lean") == mine and read("Old/Moved.lean") is None, "a change to a file that main moved is in the file where it is now", read("New/Moved.lean"))
ok(read("Old/Both.lean") == mine.replace("line 1\n", "line one\n"), "a file both changed in different places holds both changes", read("Old/Both.lean"))
ok(read("Old/Own.lean") == mine, "a file of its own stays where it is")
ok(read("Old/Clash.lean") == BODY.replace("line 9\n", "main's line\n") and read("Old/Gone.lean") is None, "where the two cannot be put together main's stands")
st = C.workspace_status(C.Principal("t", "tester", ["lean"]), "w")
ok(st.get("changed_on_main_since") == [M + "Old/Clash.lean", M + "Old/Gone.lean"], "and the workspace's status names those files", st)
held = list((C.HELD / "w").glob("*.bundle"))
g(src, "fetch", "-q", str(held[0]), "refs/held/*:refs/held/*") if held else None
ok(any(g(src, "show", f"{c}:{M}Old/Clash.lean").endswith("-- line 19") and "hours of work" in g(src, "show", f"{c}:{M}Old/Clash.lean") for c in g(src, "for-each-ref", "--format=%(objectname)", "refs/held").split()),
   "whose versions are held in a bundle")
sys.exit(1 if failed else 0)
