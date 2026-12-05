"""`lake check` in a workspace (E1, 5 Dec): the lake tool accepts exactly `check`, and the job sandbox has the empty
mount points Lake's own sandbox needs.   python3 CascadeServer/tests/lake_check_test.py   (gateway requirements)"""
import asyncio, os, sys, tempfile
from pathlib import Path
REPO = Path(__file__).resolve().parents[2]
T = tempfile.mkdtemp(prefix="lake-check-test-")
os.environ.update(CASCADE_ROOT=T, CASCADE_GW_STATE=T + "/gw")
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import app as A, core as C  # noqa: E402
P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:300]}]" if not c else ""))


A.PRINCIPAL.set(C.Principal("t1", "oauth:Claude", ["lean"]))
seen = {}


async def fake_job(ws, profile, args, timeout=0):
    seen["args"] = (profile, list(args)); return {"exit": 0}, "ok", ""
C.run_job, C.stamp_currency = fake_job, (lambda ws, r: r)
asyncio.run(A.op_lake("w", ["check"]))
check(seen["args"] == ("lake", ["check"]), "lake check runs as a lake job", seen)
for bad in (["check", "--paranoid"], ["check", "--inadvisably-no-sandbox"], ["check", "--from-export", "x"], ["exe", "x"]):
    try:
        asyncio.run(A.op_lake("w", bad)); check(False, f"refuses {bad}")
    except C.GatewayError:
        check(True, f"refuses {bad}")

src = (REPO / "CascadeServer/sbin/cascade-job").read_text()
check(src.count('"--dir", "/root", "--dir", "/run/user", "--dir", "/var"') == 2,
      "both job sandboxes create /root, /run/user and /var for Lake's nested sandbox (/home, /run, /tmp exist)")
check(src.count('str(SANDBOX_CODE / "gitconfig"), "/etc/gitconfig"') == 2
      and "directory = *" in (REPO / "CascadeServer/sandbox/gitconfig").read_text()
      and 'sandbox/gitconfig' in (REPO / "CascadeServer/deploy/60-services.sh").read_text(),
      "both job sandboxes see a system gitconfig trusting the shared checkouts (lake check clears the environment)")
print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
