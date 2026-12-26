"""lean_check's brief result: what it keeps, what it counts, and what it gives untouched.
python3 CascadeServer/tests/brief_test.py   (needs the gateway's requirements)"""
import asyncio, copy, json, os, sys, tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway.brief import brief  # noqa: E402

E1 = {"severity": "error", "pos": {"line": 4, "column": 2}, "data": "The rfl tactic failed"}
W1 = {"severity": "warning", "pos": {"line": 5, "column": 0}, "data": "unused variable"}
I1 = {"severity": "information", "pos": {"line": 7, "column": 0}, "data": "@fine : ..."}
AX = {"axioms": ["propext"], "declarations": 1}
AUDIT = {"exit": 0, "log": "x", "diagnostics": [{"severity": "information", "data": "RESEARCH_AXIOMS:" + json.dumps(AX)}]}


def made(path, ok=True, diagnostics=(), **kw):
    d = list(diagnostics)
    return {"path": path, "module": path[:-5].replace("/", "."), "sha256": "0" * 64, "exit": 0 if ok else 1, "entry_point": "x", "ok": ok,
            "diagnostics": d, "errors": [x for x in d if x["severity"] == "error"], "warnings": [x for x in d if x["severity"] == "warning"],
            **({"axiom_audit": AUDIT, "axioms": AX} if ok else {}), **kw}


def result(*modules, ok=True, **report):
    return {"job": {"job": "j"}, "stderr_tail": "", "corpus": {"new": 1}, "report": {"ok": ok, "targets": [m[0] for m in modules],
            "modules": [{"entry_point": e, "secs": 1.0, "rows": rows} for e, rows in modules], **report}}


imports = [made(f"CascadeMemory/M{i}.lean", diagnostics=[W1]) for i in range(20)]
full = result(("A.lean", [*imports, made("A.lean", diagnostics=[W1, I1, W1])]),
              ("B.lean", [*imports, made("B.lean", ok=False, diagnostics=[E1]), {"entry_point": "B.lean", "refused": "Research Lean failed: B.lean\n" + json.dumps(E1)}]),
              ok=False, boundary={"entry_points": {"A.lean": {"ok": True}}}, foundation_build="b")
before = copy.deepcopy(full)
r = brief(full)
assert full == before, "the full report is not changed: it can still be asked for"
a, b = r["report"]["modules"]
assert [x["path"] for x in a["rows"]] == ["A.lean"] and a["rows"][0]["warnings"] == [W1] and a["rows"][0]["messages"] == [I1] and a["rows"][0]["axioms"] == AX
assert "errors" not in a["rows"][0] and a["rows"][0]["ok"] is True
assert b["rows"][0]["errors"] == [E1] and b["rows"][1]["refused"] == "Research Lean failed: B.lean" and json.dumps(r).count("rfl tactic") == 1
assert r["report"]["ok"] is False and r["report"]["left_out"]["imported_modules_passed"] == 20 and r["report"]["left_out"]["warnings_in_them"] == 20
assert {k: r["report"][k] for k in ("boundary", "foundation_build", "targets")} == {k: full["report"][k] for k in ("boundary", "foundation_build", "targets")}
assert {k: v for k, v in r.items() if k != "report"} == {k: v for k, v in full.items() if k != "report"}
assert len(json.dumps(r)) < len(json.dumps(full)) / 8
print("PASS the files named are kept, each message once; imports that passed are a count; ok and the rest are the check's own")

bad = made("CascadeMemory/M.lean", ok=False, diagnostics=[E1])
r = brief(result(("A.lean", [imports[0], bad, {"entry_point": "A.lean", "refused": "Research Lean failed: CascadeMemory/M.lean\nlong"}]), ok=False))
assert [x.get("path") for x in r["report"]["modules"][0]["rows"]] == ["CascadeMemory/M.lean", None] and r["report"]["modules"][0]["rows"][0]["errors"] == [E1]
print("PASS an import that failed is shown, with its errors")

why = {"entry_point": "A.lean", "refused": "Local import cycle:\nA -> B -> A"}
control = {"control": "X_INVERTED.lean", "expected": "rejected at an inverted #guard", "ok": True, "guard_errors": []}
r = brief(result(("A.lean", [why]), ("X_INVERTED.lean", [control]), ok=False))
assert r["report"]["modules"][0]["rows"] == [why] and r["report"]["modules"][1]["rows"] == [control]
odd = {k: v for k, v in imports[0].items() if k != "errors"}
assert brief(result(("A.lean", [odd])))["report"]["modules"][0]["rows"] == [odd]
print("PASS a refusal with nothing else to explain it, a control, and a row of another form are given whole")

for x in ({"report": {"raw_stdout": "killed"}}, {"report": {"ok": True}}, {"report": {"modules": []}}, {}, {"report": None},
          {"report": {"ok": True, "modules": [{"entry_point": "A.lean"}]}}):
    assert brief(x) is x
print("PASS a report of another form, or none, is given as it is, never summarised")

# through lean_check itself: brief unless asked, the whole report by the same check_id, and one job for both
tmp = tempfile.mkdtemp()
os.environ.update(CASCADE_ROOT=tmp, CASCADE_GW_STATE=tmp + "/gw")
from unittest.mock import AsyncMock, patch  # noqa: E402
from cascade_gateway import app as A, core as C  # noqa: E402


async def calls():
    who = C.Principal("t", "t", ["lean"])
    job = AsyncMock(return_value=({"job": "j"}, json.dumps(full["report"]), ""))
    with patch.object(A, "me", lambda: who), patch.object(C, "run_job", job), patch.object(C, "get_ws", lambda ws: {"kind": "research"}), \
            patch.object(C, "read_file", lambda ws, f: "x"), patch.object(C, "lean_tree_stamp", lambda ws: ""), \
            patch.object(C, "stamp_currency", lambda ws, r: r), patch.object(A.PU, "edition", lambda: None), \
            patch.object(A.PU, "after_check", lambda *a: None):
        short = await A.lean_check("w", ["A.lean", "B.lean"])
        assert short["state"] == "complete" and "left_out" in short["report"] and short["report"]["ok"] is False
        whole = await A.lean_check("w", ["A.lean", "B.lean"], check_id=short["check_id"], detail="full")
        assert whole["report"] == full["report"] and whole["check_id"] == short["check_id"] and job.await_count == 1
        assert "left_out" not in (await A.REST["lean_check"][0]("w", ["A.lean", "B.lean"]))["report"]
        try:
            await A.lean_check("w", ["A.lean"], detail="short")
        except C.GatewayError as e:
            assert "detail" in str(e)
        else:
            raise AssertionError("an unknown detail is refused")
        assert job.await_count == 2


asyncio.run(calls())
print("PASS lean_check is brief unless asked, gives the whole report by its check_id without another job, and REST gives it as before")
