"""python3 scripts/alerts_to_issues_test.py — the deduplication and recovery plan, without network."""
import importlib.util, pathlib
spec = importlib.util.spec_from_file_location("a", pathlib.Path(__file__).with_name("alerts_to_issues.py"))
a = importlib.util.module_from_spec(spec); spec.loader.exec_module(a)
F = 0
def check(c, n):
    global F; F += not c; print(("PASS " if c else "FAIL ") + n)
snap = {"ok": True, "at": "t", "alerts": [{"key": "backup-stale", "title": "x"}, {"key": "unit-failed:u", "title": "y"}]}
issues = [{"title": "[alert] unit-failed:v — w", "number": 4}, {"title": "[alert] backup-stale — x", "number": 1}, {"title": "[alert] drill-failed — z", "number": 2},
          {"title": "unrelated", "number": 3}]
c, d = a.plan(snap, issues)
check([x["key"] for x in c] == ["unit-failed:u"], "a reported alert with an open issue is not repeated; a new one is created")
check(sorted(x["number"] for x in d) == [2, 4], "an open alert issue no longer reported is closed as recovered; others untouched")
c, d = a.plan({"ok": False, "error": "no snapshot"}, [])
check([x["key"] for x in c] == ["alerts-unavailable"], "a server with no snapshot is itself an alert")
check(a.key_of("[alert] unit-failed:cascade-backup.service — cascade-backup.service failed")
      == "unit-failed:cascade-backup.service", "a key keeps its colon (one issue per failed unit)")
print(f"{4 - F} passed, {F} failed"); raise SystemExit(F)
