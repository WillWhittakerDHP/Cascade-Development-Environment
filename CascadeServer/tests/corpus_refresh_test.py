"""The corpus refresh (sbin/cascade-corpus-refresh) and what the gateway says about the edition it serves (edition.py).
    python3 CascadeServer/tests/corpus_refresh_test.py      (needs git and the gateway's requirements)
The job itself runs, against a small repository whose build tools are stand-ins: what is wanted, what is rebuilt, what
goes on being served when a run fails or is deferred, and the stamp and lab_status an investigator then reads."""
import json, os, shutil, subprocess, sys, tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
T = Path(tempfile.mkdtemp(prefix="corpus-refresh-test-"))
ROOT, SRC, UP = T / "root", T / "src", T / "upstream"
BID = "1.0.1+lean4.36.0-0123456789abcdef"
JOB = REPO / "CascadeServer/sbin/cascade-corpus-refresh"
ENV = {**os.environ, "CASCADE_ROOT": str(ROOT), "CASCADE_REPO_SNAPSHOT": str(SRC), "CASCADE_CORPUS_TEST_LOCAL": "1",
       "CASCADE_CORPUS_LOCK": str(T / "lock"), "CASCADE_CORPUS_LOGS": str(T / "logs"),
       "CASCADE_CORPUS_TEST_AVAILABLE": "40", "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_SYSTEM": "/dev/null"}
P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c)
    print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:500]}]" if not c else ""))


def git(*a):
    return subprocess.run(["git", "-C", str(UP), "-c", "user.name=t", "-c", "user.email=t@example.invalid", *a],
                          check=True, capture_output=True, text=True, env=ENV).stdout.strip()


def commit(files, msg="x"):
    for path, text in files.items():
        p = UP / path
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
    git("add", "-A"); git("commit", "-qm", msg)
    return git("rev-parse", "HEAD")


REFRESH = '''import argparse, json, os, pathlib, sys
ap = argparse.ArgumentParser(); ap.add_argument("cmd"); ap.add_argument("--out"); ap.add_argument("--source-revision")
ap.add_argument("--foundation-build"); ap.add_argument("-j"); ap.add_argument("--previous"); a = ap.parse_args()
src = pathlib.Path(__file__).resolve().parents[2]
text = (src / "CascadeMemory/A.lean").read_text()
print("tree: running", flush=True)
state = json.load(open(os.environ["HOME"] + "/../../../corpus/refresh.json"))
assert "build-pinned" in os.environ["HOME"] or state["state"] == "running" and state["stage"] in ("edition", "tree"), state
out = pathlib.Path(a.out); (out / "population").mkdir(parents=True); (out / "index").mkdir()
(out / "population/partial").write_text(text)
(out / "comparison").mkdir()
(out / "comparison/reading.json.gz").write_text(a.source_revision + " after " + (open(a.previous + "/reading.json.gz").read()[:40] if a.previous else "nothing"))
(out / "reader").mkdir(); (out / "reader/TOOL").write_text("tool-1\\n")
(out / "tool/tool-1").mkdir(parents=True); (out / "tool/tool-1/dump").write_text("x")
if "BROKEN" in text:
    print("A.lean: no edition is made"); sys.exit(1)
json.dump({"schema": "CASCADE-CORPUS-EDITION-1", "revision": a.source_revision, "foundation_build": a.foundation_build,
           "built_at": "t", "coverage": {"files": 1, "compiled": 1, "not_compiled": []},
           "stages": {"tree": {"secs": 1, "reused": False, "code": {}}}}, open(out / "EDITION.json", "w"))
'''
LOOGLE = '''import argparse, json, pathlib
ap = argparse.ArgumentParser(); ap.add_argument("cmd")
for f in ("--out", "--loogle", "-j", "--foundation-build", "--source-revision", "--work"): ap.add_argument(f)
a = ap.parse_args(); out = pathlib.Path(a.out); out.mkdir()
json.dump({"source_revision": a.source_revision, "foundation_build": a.foundation_build}, open(out / "index.json", "w"))
(out / "CascadeLoogle.loogle-index").write_text("x")
'''
TOOLS = "CascadeMemory/consolidation/"
UP.mkdir(parents=True)
subprocess.run(["git", "init", "-q", "-b", "main", str(UP)], check=True, env=ENV)
first = commit({"CascadeMemory/A.lean": "theorem a : True := trivial\n", TOOLS + "refresh.py": REFRESH,
                TOOLS + "loogle_corpus.py": LOOGLE, "VERSIONS.json": "{}", "docs.md": "x",
                "CascadeLab/cascadelab/directory/DeclTrace.body.lean": "-- trace"})
(ROOT / "shared/mirror").mkdir(parents=True)
subprocess.run(["git", "clone", "-q", "--mirror", str(UP), str(ROOT / "shared/mirror/repo.git")], check=True, env=ENV)
shelf = ROOT / "shared/foundations/b"
(shelf / "project/.lake/build/lib/lean").mkdir(parents=True)
(shelf / "identity.json").write_text(json.dumps({"build_id": BID, "toolchain": {"elan": "leanprover/lean4:v4.36.0"}}))
(SRC / "scripts").mkdir(parents=True)
(SRC / "scripts/cascade_versions.py").write_text("def load(p): return {}\ndef ordinary_build(v, d): return {'name': 'b'}\n")
shutil.copytree(REPO / "CascadeServer/config", SRC / "CascadeServer/config")
(ROOT / "shared/loogle").mkdir()
(ROOT / "shared/loogle/current.json").write_text(json.dumps({"bin": "/x", "commit": "9" * 40,
                                                             "toolchain": "leanprover/lean4:v4.36.0"}))


def run(*args, **env):
    p = subprocess.run([sys.executable, "-IB", str(JOB), *args], capture_output=True, text=True, env={**ENV, **env})
    return p.returncode, p.stdout + p.stderr


os.environ.update({k: ENV[k] for k in ("CASCADE_ROOT", "CASCADE_REPO_SNAPSHOT")}, CASCADE_GW_STATE=str(T / "gw"))
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import edition as ED  # noqa: E402
CORPUS = ROOT / "shared/corpus"
rec = lambda: json.loads((CORPUS / "refresh.json").read_text())
loogle_key = lambda: json.loads((ROOT / "shared/loogle/corpus/current.json").read_text())["key"]

st = ED.stamp(BID)
check(st["state"] == "absent" and st["current"] is False and "due" in st["why"], "nothing served yet: said plainly", st)
code, out = run()
k1, st = ED.key(), ED.stamp(BID)
check(code == 0 and st["current"] is True and st["revision"] == first and "why" not in st, "first run: served and current", (out, st))
check(rec()["state"] == "ok" and loogle_key().startswith(f"corpus--{BID}--"), "the Loogle index is made in the same run", rec())
check(not (ROOT / "shared/loogle/corpus/build/src").exists() and not list((CORPUS / "editions").glob("*.tmp")),
      "the export and partial results are removed")
S = ED.status(BID)
check(S["last_refresh"]["state"] == "ok" and S["coverage"]["files"] == 1 and "tree" in S["indexes"], "status for lab_status", S)

before = rec()
code, out = run()
check(code == 0 and rec() == before, "nothing changed: nothing done, the record keeps the run that made it", out)
commit({"docs.md": "y", TOOLS + "README.md": "y", TOOLS + "tests/x_test.py": "y"})
l1 = loogle_key()
kept = lambda: {p.parent.name: json.loads(p.read_text()) for p in (CORPUS / "readings").glob("*/READING.json")}  # noqa: E731
check(list(kept()) == [first] and len(kept()[first]["lean"]) == 12, "what a comparison needs of the revision is kept", kept())
code, out = run()
check(ED.key() == k1 and loogle_key() == l1 and ED.stamp(BID)["current"], "documentation and tests call for no rebuild", out)
commit({TOOLS + "population.py": "# changed"})
code, out = run()
k2 = ED.key()
check(code == 0 and k2 != k1 and loogle_key() == l1, "a changed tool rebuilds the edition, not the Loogle index it does not make", out)

bad = commit({"CascadeMemory/A.lean": "BROKEN"})
code, out = run()
st = ED.stamp(BID)
check(code == 1 and ED.key() == k2 and st["current"] is False and "failed" in st["why"] and "no edition is made" in rec()["error"]
      and bad[:12] in st["why"], "a failed run: the last coherent edition keeps serving, stale, with the reason", (code, st, out))
check(not (CORPUS / "editions" / rec()["wanted"]["edition"]).exists(), "nothing partial is installed")
l2 = loogle_key()
check(l2 != l1 and rec()["failed"] == ["edition"], "the other artifact of the run still arrives and is not blamed", rec())
at = rec()["ended_at"], rec()["failed_at"]
code, out = run()
check(code == 1 and (rec()["ended_at"], rec()["failed_at"]) == at and "not tried again" in out, "the same inputs are not tried again at once", out)
code, out = run("--force")
check(code == 1 and rec()["failed_at"] != at[1], "--force tries again", out)

commit({"CascadeMemory/A.lean": "theorem a : 1 = 1 := rfl\n"})
code, out = run(CASCADE_CORPUS_TEST_AVAILABLE="3")
st = ED.stamp(BID)
check(code == 0 and rec()["state"] == "deferred" and ED.key() == k2 and "MemAvailable 3 GiB" in st["why"], "too little memory: deferred, said so", st)
fixed = git("rev-parse", "HEAD")
code, out = run()
st = ED.stamp(BID)
check(code == 0 and st["current"] and st["revision"] == fixed, "the next run after a repair serves the new edition", (out, st))
kept = {d.name for d in (CORPUS / "editions").iterdir()}
check(kept == {ED.key(), k2}, "the served edition and the one before it are kept", kept)
check([p.name for p in (CORPUS / "tool").iterdir()] == ["tool-1"] and not list((CORPUS / "editions").glob("*/tool/*")),
      "they share one copy of the compiled reader", list((CORPUS / "tool").iterdir()))

# Phase C on a corpus revision: its own edition beside the served one, never `current`, never answered by production
main = ED.key()
git("checkout", "-q", "-b", "trial"); trial = commit({"CascadeMemory/A.lean": "theorem a : 2 = 2 := rfl\n"})
bad = commit({"CascadeMemory/A.lean": "BROKEN too"}); git("checkout", "-q", "main")
pins = T / "gw/editions/corpus-pins.json"; pins.parent.mkdir(parents=True)
pins.write_text(json.dumps({trial: {"commissions": ["CT-01"], "at": "2"}}))
ENV["CASCADE_GW_STATE"] = str(T / "gw")
ED.PIN.set(trial)
st = ED.stamp(BID)
check(ED.served() == (None, None) and not st["current"] and "not on the server yet" in st["why"]
      and "not read in its place" in st["why"], "before it is made: absent, and production is not read", st)
code, out = run()
st = ED.stamp(BID)
check(code == 0 and st["current"] and st["revision"] == trial and ED.key() != main, "the pinned revision's edition", (out, st))
ED.PIN.set(bad)
pins.write_text(json.dumps({trial: {"commissions": ["CT-01"], "at": "2"}, bad: {"commissions": ["CT-02"], "at": "3"}}))
code, out = run()
st = ED.stamp(BID)
check(code == 0 and "could not be made" in st["why"] and ED.served() == (None, None), "one that does not build says why", (out, st))
ED.PIN.set(None)
st = ED.stamp(BID)
check(ED.key() == main and st["current"], "production is served and current throughout", st)
import fcntl  # noqa: E402
with open(str(ENV["CASCADE_CORPUS_LOCK"]) + ".pinned", "w") as held:             # a long build of a trial's edition is going on
    fcntl.flock(held, fcntl.LOCK_EX)
    moved = commit({TOOLS + "population.py": "# while a trial's is made"}); code, out = run()
    check(code == 0 and ED.served()[1]["revision"] == moved, "the corpus head is refreshed while a trial's edition is being made", out)
commit({TOOLS + "population.py": "# again"}); run(); commit({TOOLS + "population.py": "# and again"}); run()
ED.PIN.set(trial)
check(ED.stamp(BID)["current"], "later production editions do not prune it", ED.stamp(BID))
ED.PIN.set(None)

run(); key, was = ED.key(), ED.served()[1]["revision"]
root = git("commit-tree", "HEAD^{tree}", "-m", "the same files, in a history of their own"); git("reset", "-q", "--hard", root); code, out = run()
reading = lambda r: json.loads((CORPUS / "readings" / r / "READING.json").read_text())  # noqa: E731
check(code == 0 and ED.key() == key and ED.served()[1]["revision"] == root and {**reading(was), "at": 0} == {**reading(root), "at": 0, "revision": was}
      and (CORPUS / "readings" / root / "reading.json.gz").is_file(), "an edition and its reading name a commit of the branch, whatever the history they were made in", (out, ED.served()[1]))

st = ED.stamp("another-build")
check(st["current"] is False and "not the active another-build" in st["why"], "another active foundation build: not current", st)
shutil.move(UP, T / "gone")
code, out = run()
st = ED.stamp(BID)
check(code == 0 and st["current"] is False and "could not be fetched" in st["why"], "an unreachable repository: currency is not claimed", st)
check(ED.key() is not None, "and the edition keeps serving")
shutil.rmtree(T, ignore_errors=True)
print(f"\n{P} passed, {F} failed")
sys.exit(1 if F else 0)
