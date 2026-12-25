"""The migration tool: which command each call becomes, that a call without apply changes nothing, and who may apply
(gateway migrate.py).      python3 CascadeServer/tests/migrate_test.py"""
import asyncio
import os
import sys
import tempfile
from pathlib import Path

T = Path(tempfile.mkdtemp(prefix="migrate-test-"))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "state"))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import core as C, migrate as M  # noqa: E402

passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:500]}]" if not cond and extra != "" else ""))


ws = {"ws": "w", "kind": "research", "commission": "CE-90", "created_by_participant": "formalizer-1", "branch": "lab/w"}
C.WS_ROOT = T / "ws"
home = C.WS_ROOT / "w/repo" / M.HOME
home.mkdir(parents=True)
for n in ("consolidate.py", "relocate.py"):
    (home / n).write_text("#")
C.get_ws = lambda *a: ws
C.git = lambda *a, **k: "f" * 40 + "\n"
RAN, SAYS = [], [0, "VERDICT clean"]


async def job(w, profile, args, timeout=0):
    RAN.append(args)
    return {"job": "j", "exit": SAYS[0]}, SAYS[1], ""


C.run_job = job
lead = {"commission": "CE-90", "participant_id": "lead", "role": "lead"}


async def call(*a, b=lead, **k):
    n = len(RAN)
    try:
        r = await M.run("w", *a, b=b, **k)
        return r, " ".join(RAN[-1]).replace(M.HOME, "")
    except C.GatewayError as e:
        assert len(RAN) == n, "a refusal ran something"
        return str(e), None


async def main():
    r, c = await call("assess", targets=["Cascade.Pan"])
    ok(c is None and "trace_dependencies" in r, "a named target cannot silently assess unrelated edits")

    async def examine(*args):
        return {"verdict": "may be integrated", "deleted": ["A.lean"]}

    M.SY.examine = examine
    result = await M.run("w", "assess", b=lead)
    ok("Removed: NAME" in result["note"] and "external citations" in result["note"], "assessment explains limits and removal")
    SAYS[:] = [10, "VERDICT actionable (exit 10)"]             # what a plan that would change something exits with
    r, c = await call("consolidate", targets=["Cascade.Pan"])
    ok(c == "consolidate.py plan Cascade.Pan -j 3" and not r["changed_files"] and "apply=true" in r["next"], "without apply it is a plan", (r, c))
    SAYS[:] = [0, "VERDICT clean"]
    ok("next" not in (await call("consolidate", targets=["Cascade.Pan"]))[0], "a plan with nothing to do offers nothing")
    r, c = await call("consolidate", targets=["Cascade.Pan"], apply=True)
    ok(c is None and "label" in r, "a merge that is applied has a name")
    r, c = await call("consolidate", targets=["Cascade.Pan"], apply=True, label="pan")
    ok("apply Cascade.Pan" in c and "--label pan --workspace w --source-revision " + "f" * 40 in c and "--commission CE-90 --participant lead" in c, "and is recorded with who did it", c)
    r, c = await call("rename", names={"Cascade.a": "Cascade.b"}, namespaces={"Cascade.P": "Cascade.Q"})
    ok(c == "relocate.py plan --decl Cascade.a Cascade.b --namespace Cascade.P Cascade.Q", "a rename", c)
    r, c = await call("move", modules={"M.A": "M.B"}, apply=True)
    ok(c == "relocate.py apply --module M.A M.B --kind move -j 3 --commission CE-90 --participant lead", "a move", c)
    for what, kw in (("rename", {"modules": {"a": "b"}}), ("move", {"names": {"a": "b"}}), ("rename", {}), ("consolidate", {}), ("consolidate", {"targets": ["--whole-tree"]}),
                     ("rename", {"names": {"a": "--x"}}), ("rename", {"names": {"a b": "c"}}), ("erase", {})):
        ok((await call(what, **kw))[1] is None, f"refused: {what} {kw}")
    SAYS[:] = [14, "no complete build in x: run the build first (relocate.py dump)"]
    ok("prepare" in (await call("rename", names={"a": "b"}))[0]["next"], "without a reading it says how to make one")
    SAYS[:] = [0, "x"]
    critic = {"commission": "CE-90", "participant_id": "critic-1", "role": "critic"}
    ok("may publish only" in (await call("rename", names={"a": "b"}, apply=True, b=critic))[0], "a specialist changes only a workspace it made")
    ok((await call("rename", names={"a": "b"}, apply=True, b=dict(critic, participant_id="formalizer-1")))[1], "which this one did")
    ws["kind"] = "release"
    ok("release workspace" in (await call("status"))[0], "never a release workspace")

    # Work longer than a client waits: the first call says it is running, the same call gives its result, once.
    from cascade_gateway import inspect as I
    I.checks.LONG_POLL, starts, go = 0.05, [], asyncio.Event()

    async def work():
        starts.append(1)
        await go.wait()
        return {"said": len(starts)}
    poll = lambda **kw: I.poll_workspace("p", "w", work, **{"action": "assess", **kw})  # noqa: E731
    first, again = await poll(), await poll()
    ok(first["state"] == again["state"] == "running" and len(starts) == 1, "repeating a call that runs starts nothing", (first, starts))
    ok((await poll(action="status"))["state"] == "running" and len(starts) == 2, "another question is other work", starts)
    go.set()
    ok(await poll() == {"said": 2}, "then the result")
    ok(await poll() == {"said": 3}, "and a later call looks at the files again", starts)

    # existing(workspace, files) is asked the same way
    from cascade_gateway import app as A
    text, asked, go = ["def a := 1"], [], asyncio.Event()

    async def script(ws, path, args, timeout):
        asked.append(args)
        await go.wait()
        return {"said": len(asked)}
    import types
    A.op_python, A.C.read_file, A.me, real = script, (lambda ws, f: text[0]), (lambda: types.SimpleNamespace(name="p")), (A.op_python, A.C.read_file, A.me)
    first, again = [await A.existing(workspace="w", files=["A.lean"]) for _ in "12"]
    ok(first["state"] == again["state"] == "running" and len(asked) == 1 and "stamp" not in first, "existing on a file answers while it runs", (first, asked))
    text[0] = "def b := 1"
    ok((await A.existing(workspace="w", files=["A.lean"]))["state"] == "running" and len(asked) == 2, "and a changed file is asked about anew", asked)
    go.set()
    ok((await A.existing(workspace="w", files=["A.lean"]))["said"] == 2, "then its result")
    A.op_python, A.C.read_file, A.me = real

    async def bad():
        raise C.GatewayError("no such thing")
    try:
        await I.poll_workspace("p", "w", bad, action="rename")
        ok(False, "a refusal is passed on")
    except C.GatewayError as e:
        ok("no such thing" in str(e), "a refusal is passed on")


asyncio.run(main())
print(f"\n{passed} passed, {failed} failed")
sys.exit(bool(failed))
