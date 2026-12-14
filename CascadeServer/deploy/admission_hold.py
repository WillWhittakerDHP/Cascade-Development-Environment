#!/usr/bin/env python3
"""An admission hold: how a heavy ops job outside the gateway (deploy step 47, the Loogle Mathlib index) keeps the
gateway from starting compute jobs for as long as it runs (CE-21 L0).

The hold is a file, `state/gateway/admission-hold.json`, that the gateway reads before it starts any queued job
(core.Admission). While the hold is valid the gateway starts at most `slots - reserve` jobs; with reserve "all" it
starts none, and everything that arrives waits in the queue, as it does when the slots are full. A hold is valid only
while all of these are true, so it cannot outlive its owner:

- `until` (epoch seconds) has not passed: a hard ceiling, set from the build's own RuntimeMaxSec plus the drain time;
- its owner is alive: the owning process (pid with the same kernel start time, so a reused pid does not count) or
  the transient systemd unit the owner started (`/run/systemd/transient/<unit>`), whichever is still there.

So a clean exit, a failure, an interruption (the owner's trap removes the file and stops the unit) and even a SIGKILL
of the owner (the unit is still running: the hold stays valid until it ends, then lapses) all end the hold. The rule
itself is in gateway/cascade_gateway/hold.py, which the gateway uses too.

    admission_hold.py acquire  FILE --unit UNIT --pid PID --secs N [--reserve all|K] [--reason TEXT]
    admission_hold.py drained  FILE JOBS_FILE --secs N [--poll S]   exit 0 once the gateway runs <= slots-reserve jobs
    admission_hold.py release  FILE --pid PID                        removes the hold only if PID owns it
    admission_hold.py show     FILE                                  the hold and whether it is valid now
"""
import json
import os
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway.hold import proc_start, read, reserve_of, validity  # noqa: E402  (standard library only)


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
        write(f, {"schema": "CASCADE-ADMISSION-HOLD-1", "unit": o["unit"], "pid": pid, "pid_start": proc_start(pid),
                  "reserve": o.get("reserve", "all"), "reason": o.get("reason", ""),
                  "since": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(now)), "until": now + float(o["secs"])})
        return 0
    if cmd == "drained":
        (f, jobs), o = args(rest, {"secs", "poll"})
        deadline = time.time() + float(o["secs"])
        poll = float(o.get("poll", 5))
        while True:
            hold, state = read(f), read(jobs)
            if not hold or not validity(hold)[0]:
                print("the hold is gone or no longer valid", file=sys.stderr)
                return 4
            if isinstance(state, dict):
                slots = int(state.get("slots") or 0)
                allowed = slots - reserve_of(hold, slots) if slots else 0
                if int(state.get("running") or 0) <= allowed:
                    return 0
            if time.time() >= deadline:
                running = state.get("running") if isinstance(state, dict) else "unknown"
                print(f"not drained after {o['secs']}s ({running} job(s) still running)", file=sys.stderr)
                return 1
            time.sleep(poll)
    if cmd == "release":
        (f,), o = args(rest, {"pid"})
        cur = read(f)
        if cur is None:
            return 0
        if cur.get("pid") != int(o["pid"]):
            print(f"not releasing a hold owned by pid {cur.get('pid')}", file=sys.stderr)
            return 3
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
