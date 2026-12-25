"""workspace_sync(main=…): the Git half of bringing a workspace up to the corpus (gateway sync.py).
    python3 CascadeServer/tests/workspace_sync_test.py
Real Git; the job is a stand-in that answers as CascadeMemory/consolidation/sync.py does (its own test runs Lean).
"""
import asyncio
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

T = Path(tempfile.mkdtemp(prefix="workspace-sync-test-"))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "state"), CASCADE_CORPUS_DIR=str(T / "corpus"),
                  GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_SYSTEM="/dev/null")
(T / "state").mkdir()
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import core as C, questions as Q, sync as SY  # noqa: E402

passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:700]}]" if not cond and extra != "" else ""))


up = T / "up"
subprocess.run(["git", "init", "-qb", "main", str(up)], check=True)


def git(*a, at=up):
    return subprocess.run(["git", "-C", str(at), "-c", "user.name=t", "-c", "user.email=t@example.invalid", *a], check=True, capture_output=True, text=True).stdout.strip()


def commit(files, at=up):
    for p, t in files.items():
        (at / p).parent.mkdir(parents=True, exist_ok=True)
        (at / p).write_text(t)
    git("add", "-A", at=at); git("commit", "-qm", "x", at=at)
    return git("rev-parse", "HEAD", at=at)


A, B, MINE = "CascadeMemory/Pan/A.lean", "CascadeMemory/Pan/B.lean", "CascadeMemory/Pan/Mine.lean"
pin = commit({A: "def lid := 1\n", B: "def b := 1\n"})
later = commit({"notes.md": "no Lean changed\n"})
C.WS_ROOT, C.MIRROR = T / "ws", T / "mirror.git"
# as on the server, where a deploy makes the mirror as root: git refuses another user's repository unless told to trust it
real_git = C.git
C.git = lambda *a, **k: real_git(*a, **{**k, "env_extra": {**(k.get("env_extra") or {}), "GIT_TEST_ASSUME_DIFFERENT_OWNER": "1"}})
subprocess.run(["git", "clone", "-q", "--mirror", str(up), str(C.MIRROR)], check=True)
ws, repo = "w1", T / "ws/w1/repo"
repo.parent.mkdir(parents=True)
gd = C.ws_gitdir(ws)
gd.parent.mkdir(parents=True, exist_ok=True)
subprocess.run(["git", "clone", "-q", "--depth=1", f"--separate-git-dir={gd}", up.as_uri(), str(repo)], check=True)
C.git(ws, "checkout", "-q", "-b", "lab/w1")
commit({MINE: "def mine := lid\n"}, at=repo)
target = commit({A: "def cover := 1\n"})
git("push", "-q", str(C.MIRROR), "main")
META = {"ws": ws, "branch": "lab/w1", "kind": "research"}
C.get_ws = lambda w, *a: META
who = C.Principal("t", "tester", ["lean"])
b = {"commission": "CE-90", "participant_id": "lead", "role": "lead"}


def kept(rev, lean):
    d = T / "corpus/readings" / rev
    d.mkdir(parents=True)
    (d / "READING.json").write_text(json.dumps({"revision": rev, "lean": lean, "at": rev}))


ed = T / "corpus/editions/one"
ed.mkdir(parents=True)
(ed / "EDITION.json").write_text(json.dumps({"schema": SY.ED.SCHEMA, "revision": target}))
(T / "corpus/current").symlink_to(ed)
CALLS, APPLY = [], {"stopped": "Mine.lean no longer compiles"}


async def job(w, profile, args, timeout=0, readings=()):
    assert profile == "sync", profile
    CALLS.append(args)
    if args[0] == "plan":
        doc = {"id": "plan1", "edits": [1], "imports": [], "rewrites": {"lid": {"to": "cover"}}, "cannot_rewrite": [], "conflicting_edits": [],
               "name_conflicts": [], "did_not_compile": [], "main_since_the_pin": {"classes": {"M0": 1, "M1": 1, "M2": 0, "M3": 0}, "unresolved": 0}}
    elif args[0] == "assess":
        doc = {"key": "k", "execution": {"status": "completed"}, "verdict": "refused", "refused": [], "questions": [
            {"key": "a" * 16, "kind": "build_failed", "asks": "Migration Assistant", "what": "It fails.", "declarations": ["x"], "count": 1, "modules": ["M"], "evidence": {}}]}
    else:
        (repo / MINE).write_text("def mine := cover\n")
        doc = APPLY
    return {"job": "j", "exit": 0}, "noise\nSYNC-RESULT " + json.dumps(doc) + "\n", ""


C.run_job = job


async def refused(co):
    try:
        return "NOT REFUSED " + str(await co)
    except C.GatewayError as e:
        return str(e)


async def main():
    head = C.git(ws, "rev-parse", "HEAD").strip()
    ok("no reading to compare" in await refused(SY.examine(ws, "plan", b)), "no reading of the served corpus: said")
    kept(target, "t")
    ok("no reading is kept" in await refused(SY.examine(ws, "plan", b)), "nor of the pin")
    kept(pin, SY.lean_digest(ws, later))
    r = await SY.examine(ws, "plan", b)
    ok(r["plan"] == "plan1" and r["from"] == later and r["to"] == target and r["your_files"] == [MINE], "a plan, on the reading of a revision with the same Lean", r)
    ok(CALLS[-1][1:5] == ["--pin", "/lab/corpus/readings/" + pin, "--target", "/lab/corpus/readings/" + target], "and what the job was given", CALLS)
    ok(C.git(ws, "rev-parse", "HEAD").strip() == head and not C.git(ws, "status", "--porcelain"), "it changed nothing")
    ok("not this workspace's last plan" in await refused(SY.apply(who, ws, "other", b)), "another plan is refused")
    ok("back at" in await refused(SY.apply(who, ws, "plan1", b)) and C.git(ws, "rev-parse", "HEAD").strip() == head
       and (repo / MINE).read_text() == "def mine := lid\n" and (repo / A).read_text() == "def lid := 1\n", "a failure puts the workspace back")
    (repo / MINE).write_text("def mine := lid -- more\n")
    ok("uncommitted" in await refused(SY.apply(who, ws, "plan1", b)) and "more" in (repo / MINE).read_text(), "uncommitted work is never merged over")
    C.git(ws, "checkout", "-q", "--", MINE)
    APPLY.clear(); APPLY.update(applied="plan1", verified=1)
    ok("may publish only" in await refused(SY.apply(who, ws, "plan1", dict(b, role="critic", participant_id="critic-1"))), "nor by a specialist in another's workspace")
    C.ws_meta_path(ws).parent.mkdir(parents=True, exist_ok=True)
    C.ws_meta_path(ws).write_text(json.dumps({"ws": ws}))
    trim, C.trim = C.trim, lambda *a, **k: (_ for _ in ()).throw(OSError("no space"))
    r = await SY.apply(who, ws, "plan1", b)
    C.trim = trim
    ok(json.loads(C.ws_meta_path(ws).read_text()).get("cut_owed") is True, "the store could not be cut after it: owed, and the merge stands")
    ok(r["was"] == head and (repo / MINE).read_text() == "def mine := cover\n" and (repo / A).read_text() == "def cover := 1\n"
       and not C.git(ws, "status", "--porcelain") and C.git(ws, "merge-base", "HEAD", target).strip() == target, "applied, as one merge commit", r)
    ok("up_to_date" in await SY.examine(ws, "plan", b), "and then there is nothing to do")
    r = await SY.examine(ws, "assess", b)
    ok(r["questions_kept"] == ["Q-" + "a" * 16] and Q.outstanding("CE-90")["unsettled"] == 1 and Q.outstanding("CE-91") is None,
       "an assessment keeps its questions with the commission that asked", r)
    # both sides wrote the same lines
    commit({A: "def cover := 3\n"}, at=repo)
    new = commit({A: "def cover := 2\n"})
    git("push", "-q", str(C.MIRROR), "main")
    kept(new, "n")
    (ed / "EDITION.json").write_text(json.dumps({"schema": SY.ED.SCHEMA, "revision": new, "x": 1}))
    r = await SY.examine(ws, "plan", b)
    ok(r["text_conflicts"] == [A] and "Settle text_conflicts" in r["next"] and "settle them" in await refused(SY.apply(who, ws, "plan1", b)),
       "a conflict in the text is the investigator's to settle first", r)


asyncio.run(main())
print(f"\n{passed} passed, {failed} failed")
sys.exit(bool(failed))
