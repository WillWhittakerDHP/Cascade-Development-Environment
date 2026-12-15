#!/usr/bin/env python3
"""An admission hold: how a heavy ops job outside the gateway (deploy step 47, the Loogle Mathlib index) keeps the
gateway from starting compute jobs for as long as it runs (CE-21 L0).

The hold is a file, `state/gateway/admission-hold.json`, that the gateway reads afresh at every admission decision
(core.Admission). While the hold is valid the gateway starts at most `slots - reserve` jobs; with reserve "all" it
starts none, and everything that arrives waits in the queue, as it does when the slots are full. A hold is valid only
while all of these are true, so it cannot outlive its owner:

- `until` (epoch seconds) has not passed: a hard ceiling, set from the build's own RuntimeMaxSec plus the drain time;
- its owner is alive: the owning process (pid with the same kernel start time, so a reused pid does not count) or
  the transient systemd unit the owner started (`/run/systemd/transient/<unit>`), whichever is still there.

So a clean exit, a failure, an interruption (the owner's trap stops the unit, then removes the file) and even a
SIGKILL of the owner (the unit is still running: the hold stays valid until it ends, then lapses) all end the hold.

`drained` does not trust a running count by itself. Each hold has a fresh random id; it waits until the serving
gateway's own snapshot (`jobs-active.json`, written by a process that is still running) names this id as the hold its
last admission decision enforced, and shows no more running jobs than the hold allows (hold.acknowledged). A count
published before the hold existed, by a gateway that has stopped, or by an older gateway that knows nothing of holds
never counts; the step then waits, and defers when the drain time runs out.

The running count is also checked against systemd itself: no more `cascade-job-*` transient units may be running
than the hold allows, so a job whose unit outlived a gateway restart, or whose cancel failed, is waited for too.

`extend` moves the ceiling to N seconds from now, keeping the hold's id; step 47 calls it just before the build
starts, so the ceiling is counted from the build's start and not from the drain.

`guard` runs inside the build's own unit, as root, before the build (ExecStartPre=+): it exits non-zero, so systemd
never starts the build, unless the hold is in force for this unit and id, has not been marked released, AND its
owner is still the process that acquired it. The last condition matters: by the time the guard runs the unit is
registered, and a registered unit makes a hold read valid ("unit running") even if the owner was killed before the
launch completed and the hold lapsed meanwhile, letting the gateway admit work. The unit preserves a hold that was
never broken (the owner dying after the guard has passed); it must not revive one that was.
`release` marks the hold released (atomically, still enforced by the gateway) *before* it looks for the unit. So a
launch still pending when the step is interrupted either registers its unit before that look (release then keeps
the hold) or runs its guard after the mark (and refuses to build): the build never starts unheld.

`release` removes the hold only once the unit it names has ended. If stopping the unit failed, the hold stays in
force (the running unit keeps it valid) and lapses when the unit ends, at the latest at its ceiling. The rule itself
is in gateway/cascade_gateway/hold.py, which the gateway uses too.

    admission_hold.py acquire  FILE --unit UNIT --pid PID --secs N [--reserve all|K] [--reason TEXT]   prints the id
    admission_hold.py guard    FILE --unit UNIT --id ID             exit 0 only if that hold is in force, unreleased,
                                                                    and its owner has been alive throughout
    admission_hold.py drained  FILE JOBS_FILE --pid PID --secs N [--poll S]
                               exit 0 once the gateway has acknowledged PID's hold and runs <= slots-reserve jobs;
                               1 on timeout (with the reason); 4 if the hold has ended or is no longer PID's
    admission_hold.py extend   FILE --pid PID --secs N           ceiling = now + N, if PID owns a hold in force for at
                                                                    least 60 s more (else 4)
    admission_hold.py release  FILE --pid PID [--wait-unit S]
                               marks PID's hold released, then removes it once its unit has ended (waiting up to
                               S seconds); 3 if another process owns it; 5 if the unit is still there or its state
                               cannot be read (the hold is kept, still enforced, and lapses with the unit)
    admission_hold.py show     FILE                                  the hold and whether it is valid now
"""
import json
import os
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway.hold import (acknowledged, live_job_units, new_id, owner_running, proc_start, read, unit_state,
                                  validity)  # noqa: E402  (standard library only)


EXTEND_MARGIN = 60  # seconds the hold must still have before its ceiling for `extend` to move it


def write(path, obj):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.{os.getpid()}.tmp")
    tmp.write_text(json.dumps(obj, indent=1))
    os.chmod(tmp, 0o644)
    os.replace(tmp, path)


def args(argv, flags):
    out, pos, i = {}, [], 0
    while i < len(argv):
        if argv[i].startswith("--") and argv[i][2:] in flags:
            out[argv[i][2:]] = argv[i + 1]
            i += 2
        else:
            pos.append(argv[i])
            i += 1
    return pos, out


def main(argv):
    if not argv:
        print(__doc__)
        return 2
    cmd, rest = argv[0], argv[1:]
    if cmd == "acquire":
        (f,), o = args(rest, {"unit", "pid", "secs", "reserve", "reason"})
        pid = int(o["pid"])
        cur = read(f)
        if cur and validity(cur)[0] and cur.get("pid") != pid:
            print(f"another valid hold exists: {json.dumps(cur)}", file=sys.stderr)
            return 3
        now = time.time()
        hid = new_id()
        write(f, {"schema": "CASCADE-ADMISSION-HOLD-1", "id": hid, "unit": o["unit"], "pid": pid, "pid_start": proc_start(pid),
                  "reserve": o.get("reserve", "all"), "reason": o.get("reason", ""),
                  "since": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(now)), "until": now + float(o["secs"])})
        print(hid)
        return 0
    if cmd == "guard":
        (f,), o = args(rest, {"unit", "id"})
        cur = read(f)
        # Not `validity`: the unit being guarded is registered by now, so a hold whose owner died before the launch
        # would read valid again ("unit running") although it lapsed, and the gateway may have admitted work in the
        # gap. Only the owner, alive since it acquired the hold, shows the hold was never broken.
        ok = (isinstance(cur, dict) and cur.get("unit") == o["unit"] and cur.get("id") == o["id"]
              and not cur.get("released") and owner_running(cur) and validity(cur)[0])
        if not ok:
            print(f"admission hold for {o['unit']} is not in force without a break (released, replaced, gone or its "
                  "owner has died): not starting", file=sys.stderr)
        return 0 if ok else 1
    if cmd == "drained":
        (f, jobs), o = args(rest, {"pid", "secs", "poll"})
        pid = int(o["pid"])
        deadline = time.time() + float(o["secs"])
        poll = float(o.get("poll", 2))
        while True:
            hold = read(f)
            if not hold or hold.get("pid") != pid or not validity(hold)[0]:
                print("the hold has ended, is no longer valid or is no longer this process's", file=sys.stderr)
                return 4
            ok, why = acknowledged(read(jobs), hold, live_job_units())
            if ok:
                return 0
            if time.time() >= deadline:
                print(f"not drained after {o['secs']}s: {why}", file=sys.stderr)
                return 1
            time.sleep(poll)
    if cmd == "extend":
        (f,), o = args(rest, {"pid", "secs"})
        cur = read(f)
        # The ceiling moves only while the hold is in force with time to spare, so an extension can never revive a
        # hold that expired between the check and the write.
        if (not cur or cur.get("pid") != int(o["pid"]) or not owner_running(cur) or not validity(cur)[0]
                or float(cur["until"]) - time.time() < EXTEND_MARGIN):
            print("no hold owned by this process in force with time to spare", file=sys.stderr)
            return 4
        write(f, dict(cur, until=time.time() + float(o["secs"])))
        return 0
    if cmd == "release":
        (f,), o = args(rest, {"pid", "wait-unit"})
        cur = read(f)
        if cur is None:
            return 0
        if cur.get("pid") != int(o["pid"]):
            print(f"not releasing a hold owned by pid {cur.get('pid')}", file=sys.stderr)
            return 3
        # Mark first, then look: a pending launch's guard runs after its unit is registered, so it either sees the
        # mark (and refuses) or its unit is already there when we look (and the hold is kept).
        if not cur.get("released"):
            write(f, dict(cur, released=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
        deadline = time.time() + float(o.get("wait-unit", 0))
        while (st := unit_state(cur.get("unit"))) is not False:
            if time.time() >= deadline:
                why = "is still there" if st else "cannot be checked (transient units cannot be listed)"
                print(f"unit {cur.get('unit')} {why}: the admission hold stays in force and lapses when the unit ends "
                      "(at the latest at its ceiling)", file=sys.stderr)
                return 5
            time.sleep(0.2)
        Path(f).unlink(missing_ok=True)
        return 0
    if cmd == "show":
        (f,), _ = args(rest, set())
        cur = read(f)
        print(json.dumps({"hold": cur, "valid": validity(cur) if cur else (False, "none")}))
        return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
