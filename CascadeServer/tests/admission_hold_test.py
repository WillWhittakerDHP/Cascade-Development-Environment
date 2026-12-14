"""CE-21 L0: admission holds. A heavy ops job (deploy step 47) holds gateway admission for its whole run and the hold
ends however the job ends. Runs without a server:

1. the validity rule (gateway/cascade_gateway/hold.py): ceiling, owner process (with pid-reuse guard), owner unit;
2. the gateway queue under a hold: nothing new starts, a partial reserve, a removed or lapsed hold restarts the queue
   with no other event, and the snapshot reports the hold;
3. deploy/admission_hold.py: acquire, refuse a second holder, drained, release only by the owner;
4. step 47's own EXIT/TERM trap, extracted from the script and run in bash with a stub systemctl: a clean exit, a
   failure and a SIGTERM each stop the build unit and remove the hold; SIGKILL of the owner leaves a file that lapses
   when the unit ends.
    python3 CascadeServer/tests/admission_hold_test.py
"""
import asyncio
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SERVER = HERE.parent
T = Path(tempfile.mkdtemp(prefix="hold-test-"))
os.environ["CASCADE_GW_STATE"] = str(T / "state")
os.environ["CASCADE_SYSTEMD_TRANSIENT"] = str(T / "transient")
os.environ["CASCADE_HOLD_RECHECK_SECS"] = "0.2"
(T / "state").mkdir()
(T / "transient").mkdir()
sys.path.insert(0, str(SERVER / "gateway"))
from cascade_gateway import core as C, hold as H  # noqa: E402

C.get_ws = lambda ws, principal=None: {"commission": "A010"}
AH = [sys.executable, "-I", "-B", str(SERVER / "deploy/admission_hold.py")]
HOLD = T / "state/admission-hold.json"
JOBS = T / "state/jobs-active.json"
fails = 0


def check(cond, label, detail=None):
    global fails
    print(("PASS " if cond else "FAIL ") + label + ("" if cond or detail is None else f"  [{detail}]"))
    fails += 0 if cond else 1


def ah(*a):
    return subprocess.run(AH + [str(x) for x in a], capture_output=True, text=True)


def write_hold(**kw):
    rec = {"unit": None, "pid": os.getpid(), "pid_start": H.proc_start(os.getpid()), "reserve": "all",
           "until": time.time() + 60, **kw}
    HOLD.write_text(json.dumps(rec))
    if C.ADMISSION is not None:
        C.ADMISSION._hold_cache = (0.0, None)      # the gateway re-reads at most once a second; the step then drains
    return rec


# ------------------------------------------------------------------------------------------- 1. validity
me = os.getpid()
check(H.validity(None) == (False, "unreadable"), "no record: not valid")
check(H.validity({"pid": me, "pid_start": H.proc_start(me), "until": time.time() - 1})[0] is False,
      "a hold past its ceiling is not valid, even with a live owner")
check(H.validity({"pid": me, "pid_start": H.proc_start(me), "until": time.time() + 60}) == (True, "owner running"),
      "live owner (pid and start time) within the ceiling: valid")
check(H.validity({"pid": me, "pid_start": "1", "until": time.time() + 60})[0] is False,
      "a reused pid (same number, different start time) does not keep a hold alive")
(T / "transient/cascade-loogle-index-1.service").write_text("[Unit]\n")
check(H.validity({"pid": 2 ** 22 + 7, "pid_start": "1", "unit": "cascade-loogle-index-1", "until": time.time() + 60})
      == (True, "unit running"), "owner gone but its unit still running: valid")
(T / "transient/cascade-loogle-index-1.service").unlink()
check(H.validity({"pid": 2 ** 22 + 7, "pid_start": "1", "unit": "cascade-loogle-index-1", "until": time.time() + 60})
      == (False, "owner gone"), "owner and unit both gone: not valid")
check(H.validity({"until": "soon"})[0] is False and H.unit_alive("../etc/passwd") is False,
      "a malformed ceiling or a unit name with a path is never valid")
check(H.reserve_of({"reserve": "all"}, 4) == 4 and H.reserve_of({"reserve": 1}, 4) == 1
      and H.reserve_of({"reserve": 9}, 4) == 4 and H.reserve_of({"reserve": "x"}, 4) == 4,
      "reserve: all, a number, capped at the slots; anything unreadable means all")


# ----------------------------------------------------------------------------------- 2. the gateway queue
async def job(adm, ws, secs, log):
    t = adm.ticket(ws, "elab")
    await adm.acquire(t)
    try:
        log.append(("start", ws, time.time()))
        await asyncio.sleep(secs)
    finally:
        adm.release(t)


async def queue_tests():
    adm = C.ADMISSION = C.Admission(2)
    adm.start_publishing()
    write_hold()
    log = []
    a = asyncio.create_task(job(adm, "ws-a", 0.05, log))
    await asyncio.sleep(0.3)
    snap = adm.snapshot()
    check(not log and snap["queued"] == 1 and snap["capacity"] == 0 and snap["hold"]["valid"] is True
          and snap["hold"]["why"] == "owner running", "a valid hold (reserve all): a new job queues, nothing starts",
          snap)
    pub = json.loads(JOBS.read_text())
    check(pub.get("hold", {}).get("valid") is True and pub.get("capacity") == 0,
          "jobs-active.json reports the hold, so ops_status shows why work is queued", pub)
    t0 = time.time()
    HOLD.unlink()
    await asyncio.wait_for(a, 3)
    check(log and log[0][2] - t0 < 1.5, "removing the hold restarts the queue with no other event (re-check)",
          log)

    # partial reserve: one of two slots kept idle
    write_hold(reserve=1)
    adm._hold_cache = (0.0, None)
    log = []
    tasks = [asyncio.create_task(job(adm, f"ws-{i}", 0.4, log)) for i in range(3)]
    await asyncio.sleep(0.2)
    check(len(log) == 1 and adm.snapshot()["capacity"] == 1, "reserve 1 of 2: one job runs at a time", log)
    HOLD.unlink()
    await asyncio.wait_for(asyncio.gather(*tasks), 5)
    check(len(log) == 3, "all queued jobs finish once the hold ends")

    # a lapsed hold (owner gone, no unit) is reported but ignored
    write_hold(pid=2 ** 22 + 7, pid_start="1", unit="cascade-loogle-index-gone")
    adm._hold_cache = (0.0, None)
    log = []
    await asyncio.wait_for(job(adm, "ws-x", 0.01, log), 2)
    snap = adm.snapshot()
    check(log and snap["hold"]["valid"] is False and snap["hold"]["why"] == "owner gone" and snap["capacity"] == 2,
          "a hold whose owner is gone does not stop work, and says why", snap)

    # a hold that expires while a job waits
    write_hold(until=time.time() + 0.5)
    adm._hold_cache = (0.0, None)
    log = []
    t0 = time.time()
    await asyncio.wait_for(job(adm, "ws-y", 0.01, log), 3)
    check(log and 0.4 < log[0][2] - t0 < 2.0, "a waiting job starts once the hold reaches its ceiling", log)
    HOLD.unlink(missing_ok=True)
    adm._hold_cache = (0.0, None)

    # cancellation of a job waiting under a hold leaves nothing behind
    write_hold()
    adm._hold_cache = (0.0, None)
    w = asyncio.create_task(job(adm, "ws-z", 0.01, []))
    await asyncio.sleep(0.3)
    w.cancel()
    try:
        await w
    except asyncio.CancelledError:
        pass
    check(adm.snapshot()["queued"] == 0 and adm.snapshot()["running"] == 0,
          "a job cancelled while held leaves the queue clean")
    HOLD.unlink(missing_ok=True)


asyncio.run(queue_tests())

# -------------------------------------------------------------------------------- 3. admission_hold.py CLI
owner = subprocess.Popen(["sleep", "60"])
r = ah("acquire", HOLD, "--unit", "u-test", "--pid", owner.pid, "--secs", 60, "--reason", "test")
rec = json.loads(HOLD.read_text())
check(r.returncode == 0 and rec["pid"] == owner.pid and rec["pid_start"] == H.proc_start(owner.pid)
      and rec["reserve"] == "all" and oct(HOLD.stat().st_mode & 0o777) == "0o644",
      "acquire writes the hold with the owner's start time, readable by the gateway", (r.stderr, rec))
other = subprocess.Popen(["sleep", "60"])
r = ah("acquire", HOLD, "--unit", "u-other", "--pid", other.pid, "--secs", 60)
check(r.returncode == 3 and json.loads(HOLD.read_text())["pid"] == owner.pid, "a second holder is refused", r.stderr)
JOBS.write_text(json.dumps({"slots": 4, "running": 2}))
r = ah("drained", HOLD, JOBS, "--secs", 0.5, "--poll", 0.1)
check(r.returncode == 1 and "2 job(s)" in r.stderr, "drained: times out while jobs still run, and says how many", r.stderr)
JOBS.write_text(json.dumps({"slots": 4, "running": 0}))
check(ah("drained", HOLD, JOBS, "--secs", 2, "--poll", 0.1).returncode == 0, "drained: succeeds once nothing runs")
JOBS.write_text("{not json")
check(ah("drained", HOLD, JOBS, "--secs", 0.3, "--poll", 0.1).returncode == 1,
      "drained: an unreadable jobs file counts as busy")
r = ah("release", HOLD, "--pid", other.pid)
check(r.returncode == 3 and HOLD.exists(), "release by a process that does not own the hold is refused")
owner.kill(); owner.wait()
check(H.validity(json.loads(HOLD.read_text()))[0] is False, "owner killed (SIGKILL) and no unit: the hold lapses at once")
r = ah("acquire", HOLD, "--unit", "u-other", "--pid", other.pid, "--secs", 60)
check(r.returncode == 0, "a lapsed hold does not block a new holder", r.stderr)
check(ah("drained", HOLD, JOBS, "--secs", 0.3).returncode == 1, "")  # unreadable jobs file still busy
r = ah("release", HOLD, "--pid", other.pid)
check(r.returncode == 0 and not HOLD.exists(), "release by the owner removes the hold")
check(ah("release", HOLD, "--pid", other.pid).returncode == 0, "release with no hold is a no-op")
other.kill(); other.wait()

# ------------------------------------------------------------------------- 4. step 47's trap, run for real
src = (SERVER / "deploy/47-loogle-index.sh").read_text()
m = re.search(r"\ncleanup\(\) \{.*?\ntrap 'exit 130' INT TERM HUP\n", src, re.S)
check(m is not None and 'systemctl stop "$unit"' in m.group(0) and "release \"$HOLD\" --pid $$" in m.group(0),
      "step 47 defines a cleanup that stops the build unit and releases its own hold")
check('--unit="$unit"' in src and "--property=RuntimeMaxSec=\"$runmax\"" in src
      and src.index("cleanup()") < src.index("systemd-run --quiet --wait")
      and re.search(r"tail -5 \) &\nwait \$!", src) is not None,
      "the build runs under the named unit the trap stops, with the configured ceiling, in the background with "
      "`wait` (a foreground child would defer the trap until the build ends)")
stub = T / "bin"
stub.mkdir()
(stub / "systemctl").write_text(f"#!/bin/sh\necho \"$@\" >> {T}/systemctl.log\n")
(stub / "systemctl").chmod(0o755)


def run_trap(body, sig=None):
    """Run step 47's trap block with a hold acquired by the shell itself, then `body`."""
    (T / "systemctl.log").unlink(missing_ok=True)
    HOLD.unlink(missing_ok=True)
    script = ("set -euo pipefail\n"
              f'AH="{sys.executable} -I -B {SERVER}/deploy/admission_hold.py"\n'
              f'HOLD="{HOLD}"; unit="cascade-loogle-index-test"; tmp="{T}/tmp-index"; mkdir -p "$tmp"\n'
              + m.group(0) +
              '$AH acquire "$HOLD" --unit "$unit" --pid $$ --secs 60\n'
              f'touch {T}/acquired\n' + body + "\n")
    (T / "acquired").unlink(missing_ok=True)
    p = subprocess.Popen(["bash", "-c", script], env={**os.environ, "PATH": f"{stub}:{os.environ['PATH']}"})
    if sig:
        for _ in range(100):
            if (T / "acquired").exists():
                break
            time.sleep(0.05)
        held = HOLD.exists() and H.validity(json.loads(HOLD.read_text()))[0]
        p.send_signal(sig)
        p.wait(10)
        return p.returncode, held
    return p.wait(10), None


rc, _ = run_trap("true")
log = (T / "systemctl.log").read_text() if (T / "systemctl.log").exists() else ""
check(rc == 0 and not HOLD.exists() and "stop cascade-loogle-index-test" in log and (T / "tmp-index").exists(),
      "clean exit: unit stopped (a no-op once collected), hold released, the built index kept", (rc, log))
rc, _ = run_trap("( false ) &\nwait $!")
check(rc != 0 and not HOLD.exists() and not (T / "tmp-index").exists(),
      "failure (set -e): hold released and the partial index removed", rc)
rc, held = run_trap("( sleep 30 ) &\nwait $!", sig=signal.SIGTERM)
log = (T / "systemctl.log").read_text() if (T / "systemctl.log").exists() else ""
check(held and rc == 130 and not HOLD.exists() and "stop cascade-loogle-index-test" in log,
      "SIGTERM during the build: the hold was in force, then the unit is stopped and the hold released", (rc, held, log))
rc, held = run_trap("( sleep 30 ) &\nwait $!", sig=signal.SIGINT)
check(held and rc == 130 and not HOLD.exists(), "SIGINT: likewise", rc)
(T / "transient/cascade-loogle-index-test.service").write_text("[Unit]\n")
rc, held = run_trap("( sleep 30 ) &\nwait $!", sig=signal.SIGKILL)
rec = json.loads(HOLD.read_text()) if HOLD.exists() else None
check(held and rec is not None and H.validity(rec) == (True, "unit running"),
      "SIGKILL of the owner: no trap runs, but the hold stays in force while the build unit runs", rec)
(T / "transient/cascade-loogle-index-test.service").unlink()
check(H.validity(rec) == (False, "owner gone"), "...and lapses as soon as the unit has ended")

print(f"\n{'FAILED' if fails else 'ok'}: {fails} failure(s)")
sys.exit(1 if fails else 0)
