"""The case-text check at the gateway's exits, against a throwaway SYNTHETIC bank on a temporary socket.
    python3 CascadeServer/tests/protected_text_test.py
"""
import asyncio
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
root = Path(tempfile.mkdtemp(prefix="protected-text-test-"))
subprocess.run([sys.executable, "-I", "-B", str(REPO / "CascadeLab/bin/cascadelab"), "bank", "init-synthetic",
                str(root / "wd"), "--cases", "60"], check=True, stdout=subprocess.DEVNULL, env={**os.environ, "HOME": str(root)})
(root / "requests").mkdir()
# Synthetic narratives are one-liners; give one throwaway case a realistic narrative (test-only, temporary bank).
LONG = ("The homeowner reported that the upstairs bathroom fan ran constantly even with the wall switch off, and the "
        "inspector found the switch leg spliced into an always-hot conductor behind the ceiling grille near the attic hatch.")
cf = root / "wd/working/collection.json"
c = json.loads(cf.read_text()); c["cases"][0]["original"] = LONG; cf.write_text(json.dumps(c))
sock = str(root / "bank.sock")
env = {**os.environ, "CASCADE_BANK_ROOT": str(root), "CASCADE_BANK_LAB": str(REPO / "CascadeLab"), "CASCADE_BANK_SOCKET": sock}
svc = subprocess.Popen([sys.executable, "-I", "-B", str(REPO / "CascadeServer/bank/cascade_bank_service.py")], env=env,
                       stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT)
for _ in range(100):
    if os.path.exists(sock):
        break
    time.sleep(0.1)

os.environ["CASCADE_BANK_SOCKET"] = sock
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
spec = importlib.util.spec_from_file_location("core", REPO / "CascadeServer/gateway/cascade_gateway/core.py")
try:
    from cascade_gateway import core as C
except Exception:                                   # the gateway package's other imports may be absent locally
    C = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(C)

narrative = LONG
words = narrative.split()
passed = failed = 0


def check(cond, name):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + name)


def outcome(fn):
    try:
        fn()
        return "allowed"
    except C.Forbidden as e:
        return "forbidden:" + str(e)
    except C.GatewayError as e:
        return "error:" + str(e)


ordinary = ("A placement of a bearer is admissible when every attribute it carries is supported by an observation "
            "recorded in the same configuration, and two configurations agree on every such attribute.")
r = outcome(lambda: C.check_protected_sync(ordinary, "note.md"))
check(r == "allowed", "ordinary mathematical prose passes")
r = outcome(lambda: C.check_protected_sync("My summary.\n" + " ".join(words[:18]) + "\nEnd.", "note.md"))
check(r.startswith("forbidden"), "18 consecutive words of a narrative are refused")
check(" ".join(words[:18]) not in r, "the refusal does not repeat the bank text")
r = outcome(lambda: C.check_protected_sync(" ".join(words[:9]), "note.md"))
check(r == "allowed", "a 9-word fragment (shorter than one run) passes")
r = outcome(lambda: asyncio.run(C.check_protected({"title": "x", "claim": "See: " + narrative}, "this research-memory write")))
check(r.startswith("forbidden"), "async check (memory, library) refuses a record carrying a narrative")
r = outcome(lambda: asyncio.run(C.check_protected({"title": "x", "claim": ordinary}, "this research-memory write")))
check(r == "allowed", "async check passes an ordinary record")
svc.terminate()
svc.wait(10)
r = outcome(lambda: C.check_protected_sync(ordinary, "note.md"))
check(r.startswith("error") and "unavailable" in r, "with the bank down, the check fails closed")
print(f"\n{passed} passed, {failed} failed  ({root})")
sys.exit(1 if failed else 0)
