"""present_stores.py and the gateway on synthetic workspaces: each keeps its own commits and changed files, and one whose
store cannot be read is named, marked and mended.
    python3 CascadeServer/tests/present_stores_test.py
"""
import asyncio
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
SCRIPT = REPO / "CascadeServer/deploy/present_stores.py"
MARK = "PLANTED remark about the work"
T = Path(tempfile.mkdtemp(prefix="present-stores-"))
STATE = T / "state/gateway"
passed = failed = 0


def ok(cond, name, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + name + (f"  [{str(extra)[:600]}]" if not cond else ""))


def put(p, doc):
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(doc if isinstance(doc, str) else json.dumps(doc))
    return p


def run(*args):
    env = {**os.environ, "CASCADE_ROOT": str(T), "CASCADE_GW_STATE": str(STATE), "CASCADE_GATEWAY_CODE": str(REPO / "CascadeServer/gateway"),
           "CASCADE_REPO_SNAPSHOT": str(T / "absent"), "CASCADE_UNIT_ACTIVE": str(T / "active"), "PYTHONDONTWRITEBYTECODE": "1"}
    p = subprocess.run([sys.executable, str(SCRIPT), *args], env=env, capture_output=True, text=True)
    return p.returncode, json.loads(p.stdout) if p.stdout.startswith("{") else p.stdout + p.stderr


def g(where, *args):
    return subprocess.check_output(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-C", str(where), *args], text=True).strip()


meta = put(STATE / "workspaces/one.json", {"ws": "one", "kind": "research", "branch": "lab/one", "base": "main"})
put(STATE / "workspaces/gone.json", {"ws": "gone", "retired_at": "2026-01-01"})
# a workspace that holds what it should not: main's past, another branch, its own commit, prose of past work, one such file changed
src = T / "origin"
src.mkdir(); g(src, "init", "-qb", "main")
put(src / "RESEARCH/old.md", "past"); put(src / "RESEARCH/mine.md", "past"); put(src / "A.lean", "theorem a : True := trivial\n")
g(src, "add", "."); g(src, "commit", "-qm", "first"); first = g(src, "rev-parse", "HEAD")
put(src / "ci/tree.json", '{"served": true}\n')
put(src / "A.lean", "theorem b : True := trivial\n"); g(src, "add", "."); g(src, "commit", "-qm", "second"); base = g(src, "rev-parse", "HEAD")
g(src, "branch", "other"); g(src, "checkout", "-q", "other"); g(src, "commit", "-q", "--allow-empty", "-m", "elsewhere")
other = g(src, "rev-parse", "HEAD"); g(src, "checkout", "-q", "main")
(T / "shared/mirror").mkdir(parents=True)
subprocess.run(["git", "clone", "-q", "--mirror", str(src), str(T / "shared/mirror/repo.git")], check=True)
repo = T / "workspaces/one/repo"
repo.parent.mkdir(parents=True); (STATE / "git").mkdir()
subprocess.run(["git", "clone", "-q", f"--separate-git-dir={STATE / 'git/one.git'}", str(src), str(repo)], check=True)
g(repo, "checkout", "-qb", "lab/one"); put(repo / "B.lean", "theorem c : True := trivial\n"); g(repo, "add", "."); g(repo, "commit", "-qm", "mine")
own = g(repo, "rev-parse", "HEAD"); (repo / "RESEARCH/mine.md").write_text("changed here")
# commits only a reflog or an older stash still names, and one that main has
(repo / "B.lean").write_text("theorem d : True := trivial\n"); g(repo, "commit", "-qam", "reset away"); gone = g(repo, "rev-parse", "HEAD"); g(repo, "reset", "-q", "--hard", own)
(repo / "B.lean").write_text("theorem e : True := trivial\n"); g(repo, "stash", "-q"); stash1 = g(repo, "rev-parse", "stash@{0}")
(repo / "B.lean").write_text("theorem f : True := trivial\n"); g(repo, "stash", "-q"); stash2 = g(repo, "rev-parse", "stash@{0}")
(repo / "RESEARCH/mine.md").write_text("changed here")
old = __import__("time").time() - 86400
for p in (STATE / "git/one.git/objects").rglob("*"):
    if p.is_file():
        os.utime(p, (old, old))
fresh = subprocess.run(["git", "-C", str(repo), "hash-object", "-w", "--stdin"], input="being written", capture_output=True, text=True).stdout.strip()
# a workspace whose store has lost an object, and one with a job that outlived the gateway
for name in ("broken", "busy"):
    where = T / f"workspaces/{name}/repo"
    where.parent.mkdir(parents=True)
    subprocess.run(["git", "clone", "-q", *(["--no-hardlinks"] if name == "broken" else []), f"--separate-git-dir={STATE / f'git/{name}.git'}", str(src), str(where)], check=True)
    put(STATE / f"workspaces/{name}.json", {"ws": name, "kind": "research", "branch": "main", "base": "main"})
# one that stands on an earlier tree of main, which says of itself nothing about being served
past = T / "workspaces/past/repo"
past.parent.mkdir(parents=True)
subprocess.run(["git", "clone", "-q", f"--separate-git-dir={STATE / 'git/past.git'}", str(src), str(past)], check=True)
g(past, "checkout", "-qb", "lab/past", first)
put(past / "CascadeMemory/Mine.lean", "theorem mine : True := trivial\n"); put(past / "CascadeMemory/subjects/x.md", MARK); g(past, "add", "."); g(past, "commit", "-qm", "mine")
put(past / "Loose.lean", "theorem loose : True := trivial\n"); put(past / "A.lean", "theorem a_mine : True := trivial\n")
put(STATE / "workspaces/past.json", {"ws": "past", "kind": "research", "branch": "lab/past", "base": "main", "commission": "B9-A01"})
lost = g(src, "rev-parse", "HEAD:A.lean")
(STATE / f"git/broken.git/objects/{lost[:2]}/{lost[2:]}").unlink()
put(STATE / "jobs-active.json", {"jobs": [{"job": "j1", "workspace": "busy", "state": "running"}, {"job": "ended", "workspace": "one", "state": "running"}]})
active = put(T / "active", "#!/bin/sh\n[ \"$1\" = cascade-job-j1.service ]\n"); active.chmod(0o755)

code, r = run("workspaces")
ok(code == 1 and r["Git stores that cannot be read"] == ["broken (GatewayError)"] and r["at work"] == ["busy"] and "unreadable" not in (STATE / "workspaces/broken.json").read_text(),
   "without --apply: which stores cannot be read, which are at work, and nothing changed", r)
bundles = lambda: sorted((STATE / "held-commits/one").glob("*.bundle"))  # noqa: E731
code, r = run("workspaces", "--apply")
have = lambda c: subprocess.run(["git", "-C", str(repo), "cat-file", "-e", c], capture_output=True).returncode == 0  # noqa: E731
ok(code == 0 and r["live research workspaces"] == 4 and len(bundles()) == 1 and "refs/held" not in g(repo, "for-each-ref"), "the live workspaces are cut, and the commits nothing refers to are bundled first", r)
ok(r["Git stores that cannot be read"] == ["broken (GatewayError)"] and json.loads((STATE / "workspaces/broken.json").read_text())["unreadable"] == "GatewayError",
   "one whose store cannot be read is named and marked, and the rest go on", r)
m, left = json.loads((STATE / "workspaces/past.json").read_text()), g(past, "ls-files").splitlines()
ok((m["branch"], m["head_at_creation"], g(past, "rev-parse", "HEAD^"), g(past, "branch", "--show-current")) == ("lab/past-current", base, base, "lab/past-current")
   and {"CascadeMemory/Mine.lean", "Loose.lean", "ci/tree.json"} <= set(left) and not (past / "CascadeMemory/subjects").exists() and "theorem b " in (past / "A.lean").read_text()
   and not g(past, "status", "--porcelain"), "one that stood on an earlier tree stands on the current one, with its own Lean, and without its prose or what main has changed since", (m, left))
ok(MARK not in g(past, "log", "--all", "-p"), "its history has no more of that tree")
at = lambda *a: subprocess.run(["git", f"--git-dir={STATE / 'git/busy.git'}", *a], capture_output=True).returncode == 0  # noqa: E731
ok(r["at work"] == ["busy"] and json.loads((STATE / "workspaces/busy.json").read_text())["cut_owed"] and at("cat-file", "-e", first), "one with a job still running is left for later", r)
ok(not have(gone) and not have(stash1) and have(stash2) and have(fresh), "an older stash and a commit reset away leave the store; the present stash and an object just written stay")
back = T / "back"
subprocess.run(["git", "clone", "-q", str(T / "shared/mirror/repo.git"), str(back)], check=True)
subprocess.run(["git", "-C", str(back), "fetch", "-q", str(bundles()[0]), "refs/held/*:refs/held/*"], check=True)
ok(g(back, "show", f"{gone}:B.lean") == "theorem d : True := trivial" and g(back, "show", f"{stash1}:B.lean") == "theorem e : True := trivial", "and come back from the bundle, on a clone of the mirror")
subprocess.run(["git", "-C", str(back), "fetch", "-q", str(next((STATE / "held-commits/past").glob("*.bundle"))), "refs/held/*:refs/held-past/*"], check=True)
kept = g(back, "log", "--glob=refs/held-past", "-p")
ok(MARK in kept and "theorem loose" in kept and "theorem a_mine" in kept, "and a bundle keeps all the workspace that was renewed held")
active.write_text("#!/bin/sh\nexit 1\n")
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(STATE), CASCADE_REPO_SNAPSHOT=str(T / "absent"), CASCADE_UNIT_ACTIVE=str(active))
from cascade_gateway import core as C  # noqa: E402
t = C.ADMISSION.ticket("busy", "elab"); C.ADMISSION.running[t.id] = t
C.cut_if_owed("busy")
ok(at("cat-file", "-e", first), "while its gateway runs a job of it, still")
C.ADMISSION.running.clear()
for p in (STATE / "git/busy.git/objects").rglob("*"):
    if p.is_file():
        os.utime(p, (old, old))
# the gateway starts: a job of the one before it may still run, and what is owed is tried once, in the background
put(C.ADMISSION.FILE, {"jobs": [{"job": "j2", "workspace": "busy", "state": "running"}]})
active.write_text("#!/bin/sh\n[ \"$1\" = cascade-job-j2.service ]\n")
C.ADMISSION.start_publishing()
C.cut_all_owed()
ok(at("cat-file", "-e", first) and json.loads(C.ADMISSION.FILE.read_text())["jobs"] == [], "a gateway that has just started knows of a job left by the last one, and leaves its workspace whole")
active.write_text("#!/bin/sh\nexit 1\n")
from cascade_gateway import app as A  # noqa: E402


async def start():
    put(C.ADMISSION.FILE, {"jobs": []})
    async with A._lifespan(None):
        for _ in range(100):
            if "cut_owed" not in C.get_ws("busy") and "unreadable" not in C.get_ws("broken"):
                return
            await asyncio.sleep(0.1)


asyncio.run(start())
ok(not at("cat-file", "-e", first) and "cut_owed" not in C.get_ws("busy"), "and at the next start, that job ended, it is cut")
code, r = run("workspaces", "--apply")
ok(code == 0 and not r["Git stores that cannot be read"] and "unreadable" not in (STATE / "workspaces/broken.json").read_text(),
   "the gateway itself fetches what a store lacks, cuts it and serves it again", r)
ok(have(own) and have(base) and g(repo, "rev-parse", "HEAD") == own, "its own commit and the commit of main under it stay, by name")
ok(not have(first) and not have(other), "main's past and another branch are not in its store")
ok(not (repo / "RESEARCH/old.md").exists() and (repo / "RESEARCH/mine.md").read_text() == "changed here" and (repo / "B.lean").exists(),
   "past prose leaves the checkout; a file changed there stays")
ok("D " not in g(repo, "status", "--porcelain") and run("workspaces", "--apply")[0] == 0, "nothing reads as deleted, and it can be run again", g(repo, "status", "--porcelain"))

# RECOVERY.md's way to mend a store that lacks a commit its `shallow` file names
gd = STATE / "git/one.git"
base_ = (gd / "shallow").read_text().split()[0]
packs = [(gd / "objects/pack" / p.name, p.read_bytes()) for p in (gd / "objects/pack").glob("*.pack")]
for p in list((gd / "objects/pack").iterdir()):
    p.unlink()
for _, b in packs:
    subprocess.run(["git", f"--git-dir={gd}", "unpack-objects", "-q"], input=b, check=True)
(gd / "objects" / base_[:2] / base_[2:]).unlink()
code, r = run("workspaces", "--apply")
ok(r["Git stores that cannot be read"] == ["one (GatewayError)"], "a store without the commit it starts from is not readable", r)
ok(json.loads(meta.read_text())["unreadable"] != C.BEYOND and C.mend("one") and (gd / "shallow").exists() and not (gd / "shallow.aside").exists()
   and "unreadable" not in meta.read_text() and g(repo, "rev-parse", "HEAD") == own and have(base) and not have(first), "the gateway makes it whole and cuts it, its own commit in place")
# what no branch has cannot be fetched
packs = [p.read_bytes() for p in (gd / "objects/pack").glob("*.pack")]
for p in list((gd / "objects/pack").iterdir()):
    p.unlink()
for b in packs:
    subprocess.run(["git", f"--git-dir={gd}", "unpack-objects", "-q"], input=b, check=True)
only = gd / "objects" / own[:2] / own[2:]
kept, shallow = only.read_bytes(), (gd / "shallow").read_text()
only.unlink()
run("workspaces", "--apply")
ok(C.mend("one") is False and json.loads(meta.read_text())["unreadable"] == C.BEYOND and (gd / "shallow").read_text() == shallow, "a commit of its own that is lost is not made up: it stays marked, as it was")
only.write_bytes(kept)
code, r = run("workspaces", "--apply")
ok(code == 0 and "unreadable" not in meta.read_text() and g(repo, "rev-parse", "HEAD") == own, "and put back by hand, it is served again", r)

print(f"\n{passed} passed, {failed} failed")
sys.exit(bool(failed))
