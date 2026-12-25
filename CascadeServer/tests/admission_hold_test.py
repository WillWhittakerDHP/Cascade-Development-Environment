"""CE-21 L0: admission holds. A heavy ops job (deploy step 47) holds gateway admission for its whole run, starts
only once the serving gateway has acknowledged that particular hold and runs nothing, and the hold ends however the
job ends but never while its build unit still runs. Runs without a server:

1. the validity rule (gateway/cascade_gateway/hold.py): ceiling, owner process (with pid-reuse guard), owner unit;
2. the gateway queue under a hold: nothing new starts, a partial reserve, a removed or lapsed hold restarts the queue
   with no job event (the watch), and the snapshot reports the hold by id;
3. acknowledgment (hold.acknowledged and `admission_hold.py drained`): a zero-running snapshot from before the hold,
   from a stopped gateway, from a gateway that knows nothing of holds, malformed, or acknowledging another hold never
   counts; an idle gateway acknowledges by itself; a job that raced in before the gateway saw the hold is waited for;
   a hold that ends, expires or changes owner while waiting stops the wait;
4. admission_hold.py acquire and release: one holder, release only by the owner and only once its unit has ended;
5. step 47's own EXIT/TERM trap, extracted from the script and run in bash with a stub systemctl: a clean exit, a
   failure and a SIGTERM each stop the build unit and remove the hold; a stop that fails leaves the hold in force;
   SIGKILL of the owner leaves a file that lapses when the unit ends; SIGKILL before the unit registers, with a
   research job admitted in the gap, does not let the late unit revive the hold (its guard refuses).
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
os.environ["CASCADE_HOLD_POLL_SECS"] = "0.1"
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
    rec = {"id": H.new_id(), "unit": None, "pid": os.getpid(), "pid_start": H.proc_start(os.getpid()),
           "reserve": "all", "until": time.time() + 60, **kw}
    HOLD.write_text(json.dumps(rec))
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


def published():
    try:
        return json.loads(JOBS.read_text())
    except (OSError, ValueError):
        return None


async def until(cond, secs=3.0):
    t0 = time.time()
    while time.time() - t0 < secs:
        if cond():
            return True
        await asyncio.sleep(0.02)
    return cond()


async def drained_cli(rec, secs):
    p = await asyncio.create_subprocess_exec(*AH, "drained", str(HOLD), str(JOBS), "--pid", str(rec["pid"]),
                                             "--secs", str(secs), "--poll", "0.05", stderr=asyncio.subprocess.PIPE)
    _, err = await p.communicate()
    return p.returncode, err.decode()


async def queue_tests():
    adm = C.ADMISSION = C.Admission(2)
    adm.start_publishing()
    watch = asyncio.create_task(adm.watch())
    rec = write_hold()
    log = []
    a = asyncio.create_task(job(adm, "ws-a", 0.05, log))
    await asyncio.sleep(0.3)
    snap = adm.snapshot()
    check(not log and snap["queued"] == 1 and snap["capacity"] == 0 and snap["hold"]["valid"] is True
          and snap["hold"]["why"] == "owner running" and snap["hold"]["id"] == rec["id"],
          "a valid hold (reserve all): a new job queues, nothing starts, the snapshot names the hold's id", snap)
    pub = published()
    check(pub.get("hold", {}).get("valid") is True and pub.get("capacity") == 0,
          "jobs-active.json reports the hold, so ops_status shows why work is queued", pub)
    t0 = time.time()
    HOLD.unlink()
    await asyncio.wait_for(a, 3)
    check(log and log[0][2] - t0 < 1.0, "removing the hold restarts the queue with no job event (the watch)", log)

    # partial reserve: one of two slots kept idle
    write_hold(reserve=1)
    log = []
    tasks = [asyncio.create_task(job(adm, f"ws-{i}", 0.4, log)) for i in range(3)]
    await asyncio.sleep(0.2)
    check(len(log) == 1 and adm.snapshot()["capacity"] == 1, "reserve 1 of 2: one job runs at a time", log)
    HOLD.unlink()
    await asyncio.wait_for(asyncio.gather(*tasks), 5)
    check(len(log) == 3, "all queued jobs finish once the hold ends")

    # a lapsed hold (owner gone, no unit) is reported but ignored
    write_hold(pid=2 ** 22 + 7, pid_start="1", unit="cascade-loogle-index-gone")
    log = []
    await asyncio.wait_for(job(adm, "ws-x", 0.01, log), 2)
    snap = adm.snapshot()
    check(log and snap["hold"]["valid"] is False and snap["hold"]["why"] == "owner gone" and snap["capacity"] == 2,
          "a hold whose owner is gone does not stop work, and says why", snap)

    # a hold that expires while a job waits
    write_hold(until=time.time() + 0.5)
    log = []
    t0 = time.time()
    await asyncio.wait_for(job(adm, "ws-y", 0.01, log), 3)
    check(log and 0.4 < log[0][2] - t0 < 1.5, "a waiting job starts once the hold reaches its ceiling", log)
    HOLD.unlink(missing_ok=True)

    # cancellation of a job waiting under a hold leaves nothing behind
    write_hold()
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

    # ---------------------------------------------------------------------- 3. acknowledgment, end to end
    await until(lambda: (published() or {}).get("hold", 1) is None)
    stale = published()
    check(stale["running"] == 0 and stale["hold"] is None, "setup: an idle gateway, zero running, no hold", stale)

    # the zero-running snapshot published before the hold existed does not count, even read at once
    rec = write_hold()
    ok, why = H.acknowledged(stale, rec)
    check(not ok and "not yet acknowledged" in why,
          "a zero-running snapshot from before the hold is not evidence of drainage", why)
    # no cached absence: a job arriving right after the hold is written, before the watch has looked, queues
    log = []
    racer = asyncio.create_task(job(adm, "ws-r", 0.01, log))
    await asyncio.sleep(0)
    check(not log and adm.snapshot()["queued"] == 1,
          "a job arriving the instant after the hold is written is held (every decision reads the hold afresh)", log)
    # an idle gateway acknowledges by itself (the watch), with no job event
    check(await until(lambda: H.acknowledged(published(), rec)[0], 2),
          "the serving gateway acknowledges the hold by id within its poll, with nothing else happening",
          published())
    rc, err = await drained_cli(rec, 2)
    check(rc == 0, "drained: succeeds once this hold is acknowledged and nothing runs", err)
    HOLD.unlink()
    await asyncio.wait_for(racer, 3)

    # a job that started before the gateway saw the hold is waited for, then the step may proceed
    log = []
    long = asyncio.create_task(job(adm, "ws-long", 0.8, log))
    await until(lambda: log)
    rec = write_hold()
    await until(lambda: ((published() or {}).get("hold") or {}).get("id") == rec["id"])
    ok, why = H.acknowledged(published(), rec)
    check(not ok and why == "1 job(s) still running",
          "a job admitted just before the hold: acknowledged, but not drained until it finishes", why)
    t0 = time.time()
    rc, err = await drained_cli(rec, 3)
    check(rc == 0 and long.done() and time.time() - t0 > 0.3, "drained: returns once that job has finished",
          (rc, err, long.done()))
    HOLD.unlink()

    # an acknowledgment of a different (earlier) hold does not count; nor one held by the same pid re-acquired
    old = write_hold()
    await until(lambda: H.acknowledged(published(), old)[0])
    new = dict(old, id=H.new_id())
    check(H.acknowledged(published(), new) == (False, "the gateway has not yet acknowledged this hold"),
          "the acknowledgment names one hold: a new hold, even by the same owner, needs its own")
    HOLD.unlink()

    # the hold ends, expires or changes owner while the step waits (a job keeps it from draining): exit 4
    busy = asyncio.create_task(job(adm, "ws-busy", 1.5, []))
    await until(lambda: adm.snapshot()["running"] == 1)
    rec = write_hold(until=time.time() + 0.4)
    rc, err = await drained_cli(rec, 5)
    check(rc == 4, "drained: a hold that expires while waiting ends the wait (exit 4)", err)
    rec = write_hold()
    rc, err = await drained_cli(dict(rec, pid=2 ** 22 + 9), 1)
    check(rc == 4, "drained: a hold owned by another process ends the wait (exit 4)", err)
    t = asyncio.create_task(drained_cli(rec, 5))
    await asyncio.sleep(0.3)
    HOLD.unlink()
    rc, err = await t
    check(rc == 4, "drained: a hold removed (cancelled) while waiting ends the wait (exit 4)", err)
    await asyncio.wait_for(busy, 3)

    watch.cancel()
    adm.publishing = False


asyncio.run(queue_tests())

# snapshots the gateway did not write, or that cannot be trusted
rec = write_hold()
gone = subprocess.Popen(["true"]); gone.wait()
good = {"pid": os.getpid(), "pid_start": H.proc_start(os.getpid()), "slots": 4, "running": 0, "capacity": 0,
        "hold": {"id": rec["id"], "valid": True}}
check(H.acknowledged(good, rec) == (True, "acknowledged and drained"), "control: a trustworthy acknowledgment counts")
cases = {
    "a gateway that has stopped": dict(good, pid=gone.pid),
    "a reused pid": dict(good, pid_start="1"),
    "an older gateway that knows nothing of holds (no hold, no pid_start)":
        {k: v for k, v in good.items() if k not in ("hold", "pid_start", "capacity")} | {"capacity": 4},
    "a malformed snapshot": dict(good, running="many"),
    "a snapshot without a running count": {k: v for k, v in good.items() if k != "running"},
    "an acknowledgment marked invalid": dict(good, hold={"id": rec["id"], "valid": False}),
    "an acknowledgment that does not enforce the reserve": dict(good, capacity=2),
    "a snapshot that is not an object": [good],
}
for label, snap in cases.items():
    check(H.acknowledged(snap, rec)[0] is False, f"not evidence of drainage: {label}", H.acknowledged(snap, rec))
check(H.acknowledged(good, dict(rec, id=None))[0] is False, "a hold without an id is never acknowledged")
# systemd's own count: job units the gateway no longer counts (outlived a restart, or a cancel that failed)
check(H.live_job_units() == 0, "setup: no job units")
orphan = T / "transient/cascade-job-orphan1.service"
orphan.write_text("[Unit]\n")
check(H.live_job_units() == 1 and H.acknowledged(good, rec, H.live_job_units())[0] is False
      and "outside the gateway's count" in H.acknowledged(good, rec, 1)[1],
      "an orphaned job unit blocks drainage even when the gateway reports running 0", H.acknowledged(good, rec, 1))
check(H.acknowledged(good, rec, None)[0] is False, "unreadable job units never count as drained")
# an inventory that cannot be read is unavailable, never empty: missing, not a directory, unreadable
real = H.TRANSIENT
H.TRANSIENT = T / "no-such-dir"
check(H.live_job_units() is None and H.acknowledged(good, rec, H.live_job_units())[0] is False,
      "missing transient directory: job units unavailable (None), not zero, and not drained", H.live_job_units())
(T / "a-file").write_text("")
H.TRANSIENT = T / "a-file"
check(H.live_job_units() is None, "transient path that is not a directory: unavailable")
H.TRANSIENT = real
_listdir = os.listdir
def _denied(path):
    if Path(path) == real:
        raise PermissionError(13, "Permission denied", str(path))
    return _listdir(path)
os.listdir = _denied
check(H.live_job_units() is None and H.unit_state("cascade-loogle-index-x") is None,
      "unreadable transient directory (EACCES): job units and unit state unavailable")
check(H.validity({"pid": 2 ** 22 + 7, "pid_start": "1", "unit": "cascade-loogle-index-x", "until": time.time() + 60})
      == (True, "unit state unknown (transient units cannot be listed)"),
      "a hold whose owner is gone stays in force while its unit's state cannot be read (until its ceiling)")
os.listdir = _listdir
(T / "empty-transient").mkdir()
H.TRANSIENT = T / "empty-transient"
check(H.live_job_units() == 0, "an empty, readable transient directory: zero job units (a verified empty inventory)")
H.TRANSIENT = real
JOBS.write_text(json.dumps(good))
r = subprocess.run(AH + ["drained", str(HOLD), str(JOBS), "--pid", str(os.getpid()), "--secs", "0.3", "--poll", "0.05"],
                   capture_output=True, text=True, env={**os.environ, "CASCADE_SYSTEMD_TRANSIENT": str(T / "no-such-dir")})
check(r.returncode == 1 and "cannot read the running job units" in r.stderr,
      "drained: with the transient directory missing, the step defers with the reason", r.stderr)
JOBS.write_text(json.dumps(good))
r = ah("drained", HOLD, JOBS, "--pid", os.getpid(), "--secs", 0.3, "--poll", 0.05)
check(r.returncode == 1 and "outside the gateway's count" in r.stderr,
      "drained: waits for an orphaned job unit, then defers with the reason", r.stderr)
rm = subprocess.Popen(["sh", "-c", f"sleep 0.3; rm {orphan}"])
r = ah("drained", HOLD, JOBS, "--pid", os.getpid(), "--secs", 5, "--poll", 0.05)
rm.wait()
check(r.returncode == 0, "drained: succeeds once the orphaned unit has ended", r.stderr)
# extend: the ceiling restarts at the build's start, keeping the id the gateway acknowledged
HOLD.write_text(json.dumps(dict(json.loads(HOLD.read_text()), until=time.time() + 300)))  # as in production: >60 s left
before = json.loads(HOLD.read_text())
r = ah("extend", HOLD, "--pid", os.getpid(), "--secs", 600)
after = json.loads(HOLD.read_text())
check(r.returncode == 0 and after["id"] == before["id"] and after["until"] > before["until"] + 200,
      "extend moves the ceiling and keeps the acknowledged id", (r.stderr, before, after))
check(ah("extend", HOLD, "--pid", 2 ** 22 + 9, "--secs", 600).returncode == 4, "extend by a non-owner is refused")
JOBS.write_text("{not json")
r = ah("drained", HOLD, JOBS, "--pid", os.getpid(), "--secs", 0.3, "--poll", 0.05)
check(r.returncode == 1 and "no readable gateway snapshot" in r.stderr,
      "drained: an unreadable jobs file is waited out, then the step defers with the reason", r.stderr)
JOBS.write_text(json.dumps(cases["an older gateway that knows nothing of holds (no hold, no pid_start)"]))
r = ah("drained", HOLD, JOBS, "--pid", os.getpid(), "--secs", 0.3, "--poll", 0.05)
check(r.returncode == 1 and "is not running" in r.stderr,
      "drained: an older gateway (a deploy runs step 47 before step 60 installs the new one) never satisfies it",
      r.stderr)
HOLD.unlink()

# -------------------------------------------------------------------------- 4. acquire and release
owner = subprocess.Popen(["sleep", "60"])
r = ah("acquire", HOLD, "--unit", "u-test", "--pid", owner.pid, "--secs", 60, "--reason", "test")
rec = json.loads(HOLD.read_text())
check(r.returncode == 0 and rec["pid"] == owner.pid and rec["pid_start"] == H.proc_start(owner.pid)
      and rec["reserve"] == "all" and len(rec["id"]) == 16 and oct(HOLD.stat().st_mode & 0o777) == "0o644",
      "acquire writes the hold with a fresh id and the owner's start time, readable by the gateway", (r.stderr, rec))
other = subprocess.Popen(["sleep", "60"])
r = ah("acquire", HOLD, "--unit", "u-other", "--pid", other.pid, "--secs", 60)
check(r.returncode == 3 and json.loads(HOLD.read_text())["pid"] == owner.pid, "a second holder is refused", r.stderr)
r = ah("release", HOLD, "--pid", other.pid)
check(r.returncode == 3 and HOLD.exists(), "release by a process that does not own the hold is refused")
owner.kill(); owner.wait()
check(H.validity(json.loads(HOLD.read_text()))[0] is False, "owner killed (SIGKILL) and no unit: the hold lapses at once")
r = ah("acquire", HOLD, "--unit", "u-other", "--pid", other.pid, "--secs", 60)
check(r.returncode == 0, "a lapsed hold does not block a new holder", r.stderr)
(T / "transient/u-other.service").write_text("[Unit]\n")
r = ah("release", HOLD, "--pid", other.pid, "--wait-unit", 0.3)
check(r.returncode == 5 and HOLD.exists() and H.validity(json.loads(HOLD.read_text()))[0],
      "release while the hold's unit still runs is refused, and the hold stays in force", r.stderr)
rm = subprocess.Popen(["sh", "-c", f"sleep 0.3; rm {T}/transient/u-other.service"])
r = ah("release", HOLD, "--pid", other.pid, "--wait-unit", 5)
rm.wait()
check(r.returncode == 0 and not HOLD.exists(), "release waits for the unit to end, then removes the hold", r.stderr)
check(ah("release", HOLD, "--pid", other.pid).returncode == 0, "release with no hold is a no-op")
r = ah("acquire", HOLD, "--unit", "u-other", "--pid", other.pid, "--secs", 60)
r = subprocess.run(AH + ["release", str(HOLD), "--pid", str(other.pid), "--wait-unit", "0.3"], capture_output=True,
                   text=True, env={**os.environ, "CASCADE_SYSTEMD_TRANSIENT": str(T / "no-such-dir")})
check(r.returncode == 5 and HOLD.exists() and "cannot be checked" in r.stderr,
      "release when the unit's state cannot be read: refused, the hold kept", r.stderr)
HOLD.unlink()

# guard: the build unit's own ExecStartPre, and the interruption window before the unit is registered
r = ah("acquire", HOLD, "--unit", "u-guard", "--pid", other.pid, "--secs", 60)
hid = r.stdout.strip()
check(r.returncode == 0 and hid == json.loads(HOLD.read_text())["id"], "acquire prints the hold's id", r.stdout)
check(ah("guard", HOLD, "--unit", "u-guard", "--id", hid).returncode == 0, "guard: passes for its own hold in force")
check(ah("guard", HOLD, "--unit", "u-guard", "--id", "0" * 16).returncode == 1
      and ah("guard", HOLD, "--unit", "u-elsewhere", "--id", hid).returncode == 1,
      "guard: refuses another hold's id or another unit")
# interrupted before the unit registered: release marks, sees no unit, removes; the late launch's guard refuses
r = ah("release", HOLD, "--pid", other.pid)
check(r.returncode == 0 and not HOLD.exists() and ah("guard", HOLD, "--unit", "u-guard", "--id", hid).returncode == 1,
      "a launch registering after release has looked: its guard finds no hold and the build never starts")
# the unit registered before release looked: release keeps the hold (marked), and the guard refuses the mark
hid = ah("acquire", HOLD, "--unit", "u-guard", "--pid", other.pid, "--secs", 60).stdout.strip()
(T / "transient/u-guard.service").write_text("[Unit]\n")
r = ah("release", HOLD, "--pid", other.pid, "--wait-unit", 0.3)
rec = json.loads(HOLD.read_text())
check(r.returncode == 5 and rec.get("released") and H.validity(rec)[0]
      and ah("guard", HOLD, "--unit", "u-guard", "--id", hid).returncode == 1,
      "a launch registered before release looked: the hold is kept in force (marked released) and its guard refuses",
      (r.stderr, rec))
(T / "transient/u-guard.service").unlink()
check(ah("release", HOLD, "--pid", other.pid).returncode == 0 and not HOLD.exists(),
      "...and the marked hold is released once the unit has gone")
other.kill(); other.wait()

# ------------------------------------------------------------------------- 5. step 47's trap, run for real
src = (SERVER / "deploy/47-loogle-index.sh").read_text()
m = re.search(r"\ncleanup\(\) \{.*?\ntrap 'exit 130' INT TERM HUP\n", src, re.S)
check(m is not None and 'systemctl stop "$unit"' in m.group(0) and "release \"$HOLD\" --pid $$ --wait-unit" in m.group(0)
      and m.group(0).index("systemctl stop") < m.group(0).index("release"),
      "step 47 defines a cleanup that stops the build unit, then releases its own hold only once the unit has ended")
check('drained "$HOLD" "$JOBS" --pid $$' in src, "step 47 waits for the gateway to acknowledge its own hold")
check('--property=ExecStartPre="+/usr/bin/python3 -I -B $DEPLOY_DIR/admission_hold.py guard $HOLD --unit $unit --id $hid"'
      in src and 'hid=$($AH acquire' in src,
      "the build unit starts only through its guard (as root, before the build), keyed to this hold's id")
check('--unit="$unit"' in src and "--property=RuntimeMaxSec=\"$runmax\"" in src
      and src.index("cleanup()") < src.index("systemd-run --wait")
      and re.search(r"tail -5 \) &\nwait \$!", src) is not None,
      "the build runs under the named unit the trap stops, with the configured ceiling, in the background with "
      "`wait` (a foreground child would defer the trap until the build ends)")
check("systemd-run --quiet" not in src and "'Memory peak: [^,]*'" in src,
      "the build's systemd-run keeps its closing summary, the only record of the build's memory peak (L1 logged "
      "\"unrecorded\" under --quiet)")
pre = SERVER / "deploy/loogle_preflight.sh"
ptxt = pre.read_text() if pre.exists() else ""
check(pre.exists() and subprocess.run(["bash", "-n", str(pre)]).returncode == 0
      and not re.match(r"[2-9][0-9]-", pre.name)
      and 'ExecStartPre="+$AH guard' in ptxt and "admission-hold.json" not in ptxt.split("\n. ", 1)[1]
      and all(f"P{i}" in ptxt for i in range(1, 7)),
      "the L1 host preflight parses, is not a deploy step, drives the real guard as a root ExecStartPre, and never "
      "names the real hold file")
stub = T / "bin"
stub.mkdir()
(stub / "systemctl").write_text(f"#!/bin/sh\necho \"$@\" >> {T}/systemctl.log\n"
                                f"[ -e {T}/stop-fails ] && exit 1\nexit 0\n")
(stub / "systemctl").chmod(0o755)


def run_trap(body, sig=None):
    """Run step 47's trap block with a hold acquired by the shell itself, then `body`."""
    (T / "systemctl.log").unlink(missing_ok=True)
    HOLD.unlink(missing_ok=True)
    script = ("set -euo pipefail\nlog() { echo \"$*\" >&2; }\n"
              f'AH="{sys.executable} -I -B {SERVER}/deploy/admission_hold.py"\n'
              f'HOLD="{HOLD}"; unit="cascade-loogle-index-test"; tmp="{T}/tmp-index"; mkdir -p "$tmp"\n'
              + m.group(0).replace("--wait-unit 60", "--wait-unit 1") +   # the production wait, shortened
              '$AH acquire "$HOLD" --unit "$unit" --pid $$ --secs 60 >/dev/null\n'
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
# SIGTERM while the background launch is still pending: the unit registers only after the trap has run
launch = (f'( sleep 0.6; touch {T}/transient/cascade-loogle-index-test.service; '
          f'hid=$(python3 -c "import json;print(json.load(open(\'{HOLD}\'))[\'id\'])" 2>/dev/null || echo none); '
          f'if $AH guard "$HOLD" --unit "$unit" --id "$hid" 2>/dev/null; then touch {T}/built; fi; '
          f'rm -f {T}/transient/cascade-loogle-index-test.service ) &\nwait $!')
(T / "built").unlink(missing_ok=True)
rc, held = run_trap(launch, sig=signal.SIGTERM)
time.sleep(1.2)
check(held and rc == 130 and not HOLD.exists() and not (T / "built").exists(),
      "SIGTERM before the build unit registers: the hold is released, and the late launch's guard refuses to build",
      (rc, held, (T / "built").exists()))
(T / "transient/cascade-loogle-index-test.service").write_text("[Unit]\n")
(T / "stop-fails").write_text("")
rc, held = run_trap("( sleep 30 ) &\nwait $!", sig=signal.SIGTERM)
rec = json.loads(HOLD.read_text()) if HOLD.exists() else None
check(held and rc == 130 and rec is not None and H.validity(rec) == (True, "unit running"),
      "SIGTERM, but stopping the build unit fails: the hold is NOT released and stays in force while the unit runs",
      (rc, rec))
(T / "stop-fails").unlink()
rc, held = run_trap("( sleep 30 ) &\nwait $!", sig=signal.SIGKILL)
rec = json.loads(HOLD.read_text()) if HOLD.exists() else None
check(held and rec is not None and H.validity(rec) == (True, "unit running"),
      "SIGKILL of the owner: no trap runs, but the hold stays in force while the build unit runs", rec)
(T / "transient/cascade-loogle-index-test.service").unlink()
check(H.validity(rec) == (False, "owner gone"), "...and lapses as soon as the unit has ended")

# SIGKILL of the owner while the launch is still pending: no trap runs; the hold lapses ("owner gone"), the gateway
# admits a research job in the gap, then the late unit registers, which makes the old hold read valid again ("unit
# running"). The guard must refuse it: a hold that was broken is not revived by its unit.
(T / "built").unlink(missing_ok=True)
launch = (f'( sleep 1.0; touch {T}/transient/cascade-loogle-index-test.service; touch {T}/registered; '
          f'hid=$(python3 -c "import json;print(json.load(open(\'{HOLD}\'))[\'id\'])" 2>/dev/null || echo none); '
          f'if $AH guard "$HOLD" --unit "$unit" --id "$hid" 2>/dev/null; then touch {T}/built; fi; '
          f'touch {T}/guarded ) &\nwait $!')
for f in ("registered", "guarded"):
    (T / f).unlink(missing_ok=True)
rc, held = run_trap(launch, sig=signal.SIGKILL)
lapsed = json.loads(HOLD.read_text()) if HOLD.exists() else None


async def intervening_admission():
    adm = C.Admission(2)
    log = []
    await asyncio.wait_for(job(adm, "ws-gap", 0.01, log), 2)
    return log, adm.snapshot()

gap_log, gap_snap = asyncio.run(intervening_admission())
admitted_in_gap = bool(gap_log) and not (T / "registered").exists()
for _ in range(60):
    if (T / "guarded").exists():
        break
    time.sleep(0.05)
check(held and lapsed is not None and admitted_in_gap and gap_snap["hold"]["why"] == "owner gone"
      and H.validity(lapsed) == (True, "unit running") and (T / "guarded").exists() and not (T / "built").exists(),
      "SIGKILL of the owner before the build unit registers, with a research job admitted in the gap: the late "
      "unit makes the lapsed hold read valid again, but its guard refuses and the build never starts",
      (held, admitted_in_gap, gap_snap.get("hold"), lapsed and H.validity(lapsed), (T / "built").exists()))
(T / "transient/cascade-loogle-index-test.service").unlink()
check(H.validity(lapsed) == (False, "owner gone"), "...and the revived-looking hold lapses again when the refused unit ends")
# the same guard still passes in the preserved case: a hold never broken, its owner alive, the unit registered
keeper = subprocess.Popen(["sleep", "60"])
hid = ah("acquire", HOLD, "--unit", "u-keep", "--pid", keeper.pid, "--secs", 600).stdout.strip()
(T / "transient/u-keep.service").write_text("[Unit]\n")
check(ah("guard", HOLD, "--unit", "u-keep", "--id", hid).returncode == 0,
      "guard passes for an unbroken hold whose owner is alive while its unit is registered")
keeper.kill(); keeper.wait()
check(H.validity(json.loads(HOLD.read_text())) == (True, "unit running")
      and ah("guard", HOLD, "--unit", "u-keep", "--id", hid).returncode == 1,
      "after the guard has passed, the owner's death leaves the hold in force while the build unit runs "
      "(and a second guard run, i.e. a restart, would refuse)")
(T / "transient/u-keep.service").unlink()
HOLD.unlink()
# extend moves the ceiling only with time to spare, so it cannot revive a hold that expires as it is extended
ext = subprocess.Popen(["sleep", "60"])
ah("acquire", HOLD, "--unit", "u-ext", "--pid", ext.pid, "--secs", 30)
r1 = ah("extend", HOLD, "--pid", ext.pid, "--secs", 600)
ah("acquire", HOLD, "--unit", "u-ext", "--pid", ext.pid, "--secs", 600)
rec = json.loads(HOLD.read_text()); rec["until"] = time.time() + 5; HOLD.write_text(json.dumps(rec))
r2 = ah("extend", HOLD, "--pid", ext.pid, "--secs", 600)
check(r1.returncode == 4 and r2.returncode == 4 and json.loads(HOLD.read_text())["until"] < time.time() + 10,
      "extend refuses a hold too close to its ceiling (under 60 s left)", (r1.stderr, r2.stderr))
ext.kill(); ext.wait()
HOLD.unlink()

print(f"\n{'FAILED' if fails else 'ok'}: {fails} failure(s)")
sys.exit(1 if fails else 0)
