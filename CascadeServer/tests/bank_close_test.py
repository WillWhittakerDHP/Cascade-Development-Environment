"""Draw → close on a throwaway SYNTHETIC bank, in-process (never the server's bank).
    python3 CascadeServer/tests/bank_close_test.py
"""
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
root = Path(tempfile.mkdtemp(prefix="bank-close-test-"))
subprocess.run([sys.executable, "-I", "-B", str(REPO / "CascadeLab/bin/cascadelab"), "bank", "init-synthetic",
                str(root / "wd"), "--cases", "60"], check=True, stdout=subprocess.DEVNULL, env={**os.environ, "HOME": str(root)})
os.environ.update(CASCADE_BANK_ROOT=str(root), CASCADE_BANK_LAB=str(REPO / "CascadeLab"),
                  CASCADE_BANK_SOCKET=str(root / "bank.sock"))
spec = importlib.util.spec_from_file_location("bank_service", REPO / "CascadeServer/bank/cascade_bank_service.py")
S = importlib.util.module_from_spec(spec)
spec.loader.exec_module(S)
S.REQ.mkdir(exist_ok=True)
passed = failed = 0


def check(cond, name):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + name)


def refused(fn, needle):
    try:
        fn()
        return False
    except S.Bad as e:
        return needle in str(e)


def draw(rid):
    return S.draw({"families": 1, "commission": "ENG-TEST", "participant_id": "eng", "purpose": "synthetic close test",
                   "request_id": rid})


draw("closetest-a1")
check(refused(lambda: S.close({"batch": "closetest-a1", "outcome": "done, nothing compared", "participant_id": "eng"}),
              "exactly one of completed, failed, withdrawn"), "free-text outcome refused, naming the three outcomes")
check(refused(lambda: S.close({"batch": "no-such-batch", "outcome": "withdrawn", "participant_id": "eng"}),
              "no drawn batch"), "unknown batch refused")
check(refused(lambda: S.close({"batch": "closetest-a1", "outcome": "withdrawn", "participant_id": ""}),
              "participant_id"), "participant_id required")
r = S.close({"batch": "closetest-a1", "outcome": "withdrawn", "participant_id": "eng", "note": "plumbing test"})
check(r == {"batch": "closetest-a1", "closed": True, "outcome": "withdrawn"}, "withdrawn closes")
e = json.loads((root / "wd/LEDGER.json").read_text())["events"][-1]
check((e.get("batch"), e.get("outcome"), e.get("note")) == ("closetest-a1", "withdrawn", "plumbing test"),
      "the closing and its note are in the ledger")
check(S.close({"batch": "closetest-a1", "outcome": "withdrawn", "participant_id": "eng"}).get("replayed") is True,
      "closing again replays and changes nothing")
draw("closetest-b1")
check(S.close({"batch": "closetest-b1", "outcome": "completed", "participant_id": "eng", "note": ""})["closed"],
      "completed closes a drawn (opened) batch; an empty note is no note")
print(f"\n{passed} passed, {failed} failed  ({root})")
sys.exit(1 if failed else 0)
