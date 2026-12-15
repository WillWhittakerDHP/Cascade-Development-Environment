"""exp_units: the experimental Lean files research memory cites (input of the gateway's experimental index)."""
import importlib.util, os, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="exp-units-test-"))
os.environ.update(CASCADE_RESEARCH_ROOT=str(T), CASCADE_RESEARCH_SOCKET=str(T / "s.sock"), CASCADE_RESEARCH_REMOTE="")
spec = importlib.util.spec_from_file_location("svc", HERE / "cascade_research_service.py")
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

A, B = "a" * 40, "b" * 40
URL = "https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/"
recs = {
    "r1": {"fm": {"lean": [{"decl": "X.f", "source": "exp:" + A, "path": "COMMISSIONS/CE-01/X.lean", "build": "b"}]},
           "body": f"see {URL}{A}/COMMISSIONS/CE-01/X.lean#L3 and {URL}{B}/Research/Y.lean)."},
    "r2": {"fm": {"indexed_lean": [{"decl": "X.g", "source": "exp:" + A, "path": "COMMISSIONS/CE-01/X.lean"}],
                  "lean": [{"decl": "Cascade.z", "build": "1.0.1"}]},
           "body": f"{URL}{B}/COMMISSIONS/CE-01/notes.md and {URL}main/COMMISSIONS/CE-01/Z.lean"},
}
out = m.exp_units({}, recs)
got = {(u["source"], u["path"]): u["records"] for u in out["units"]}
want = {("exp:" + A, "COMMISSIONS/CE-01/X.lean"): ["r1", "r2"], ("exp:" + B, "Research/Y.lean"): ["r1"]}
ok = got == want and out["count"] == 2
print(("PASS" if ok else f"FAIL {got}") + " exp_units: pinned citations and full-commit blob links, deduplicated; "
      "non-Lean and branch links ignored")
qs = m.open_questions({}, {
    "q1": {"fm": {"kind": "question"}, "body": "# Does `Cascade.Relational.comp` commute with `push`?\nAlso `x`."},
    "q2": {"fm": {"kind": "question", "state": "settled"}, "body": "# closed `A.b`"},
    "f1": {"fm": {"kind": "finding", "lean": [{"decl": "A.b"}]}, "body": "# `A.b`"}})["questions"]
ok2 = [q["id"] for q in qs] == ["q1"] and qs[0]["names"] == ["Cascade.Relational.comp", "push"] and \
    qs[0]["title"].startswith("Does")
print(("PASS" if ok2 else f"FAIL {qs}") + " open_questions: open questions only, backticked identifiers, title")
raise SystemExit(0 if ok and ok2 else 1)
