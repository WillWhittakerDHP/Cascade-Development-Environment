"""Admission holds (CE-21 L0): the rule both the gateway (core.Admission) and deploy/admission_hold.py use to decide
whether a hold in `state/gateway/admission-hold.json` is in force. Standard library only, so deploy steps can import
it without the gateway's dependencies.

A hold is valid only while its ceiling `until` has not passed AND its owner is alive: the owning process (pid with
the same kernel start time, so a reused pid does not count) or the transient systemd unit the owner started. A clean
exit, a failure or an interruption ends it (the owner removes the file and stops its unit); a SIGKILL of the owner
leaves the file, which lapses as soon as the unit it started has ended, and at the latest at `until`.

The unit keeps a hold in force only once the build is running; it never revives one. A unit can register after its
owner has died and the hold has lapsed (and the gateway has admitted work in between), and the hold reads valid
again from then on. So the build's launch guard (`admission_hold.py guard`) does not ask whether the hold is valid
now but whether it has been in force without a break since it was acquired, and the only witness of that is the
owner itself (`owner_running`): the owner alive, the ceiling not passed and only ever extended while in force, and
no release mark.

Each hold carries a fresh random `id`. The gateway publishes, in `jobs-active.json`, the id of the hold its last
admission decision enforced; `acknowledged` is how the deploy step knows that the serving gateway has seen *this*
hold and runs no more jobs than it allows, rather than trusting a running count published before the hold existed."""
import json
import os
import secrets
import time
from pathlib import Path

TRANSIENT = Path(os.environ.get("CASCADE_SYSTEMD_TRANSIENT", "/run/systemd/transient"))


def proc_start(pid):
    """The kernel start time (field 22 of /proc/<pid>/stat) of a live process, or None."""
    try:
        stat = Path(f"/proc/{int(pid)}/stat").read_text()
    except (OSError, ValueError, TypeError):
        return None
    return stat.rsplit(")", 1)[1].split()[19]


def transient_units():
    """The names in systemd's transient unit directory, or None when it cannot be listed (missing, unreadable, not a
    directory): an inventory that cannot be read is never taken for an empty one."""
    try:
        return set(os.listdir(TRANSIENT))
    except OSError:
        return None


def unit_state(unit):
    """True: the transient unit exists; False: it does not (or the name is not a unit name); None: unknown, because
    the transient directory cannot be listed."""
    if not isinstance(unit, str) or not unit or "/" in unit:
        return False
    names = transient_units()
    return None if names is None else (unit if "." in unit else unit + ".service") in names


def unit_alive(unit):
    """Conservative: an unknown state counts as alive."""
    return unit_state(unit) is not False


def owner_running(hold):
    """The hold's owning process is still the process that acquired it (same pid, same kernel start time). Unlike a
    unit's presence, this cannot become true again once it is false: a process that is running now with the recorded
    start time has been running continuously since the hold was acquired."""
    return (isinstance(hold, dict) and hold.get("pid") is not None and hold.get("pid_start") is not None
            and proc_start(hold["pid"]) == hold["pid_start"])


def validity(hold, now=None):
    """(valid, why) for a hold record."""
    now = time.time() if now is None else now
    if not isinstance(hold, dict):
        return False, "unreadable"
    try:
        until = float(hold.get("until"))
    except (TypeError, ValueError):
        return False, "no ceiling"
    if now >= until:
        return False, "expired"
    if owner_running(hold):
        return True, "owner running"
    st = unit_state(hold.get("unit"))
    if st is True:
        return True, "unit running"
    if st is None:
        return True, "unit state unknown (transient units cannot be listed)"
    return False, "owner gone"


def new_id():
    return secrets.token_hex(8)


def live_job_units():
    """Compute jobs systemd is running now (`cascade-job-<id>.service` transient units, sbin/cascade-job), whatever
    the gateway believes: a job whose unit outlived a gateway restart, or whose cancel failed, is still counted."""
    names = transient_units()
    return None if names is None else sum(1 for n in names if n.startswith("cascade-job-") and n.endswith(".service"))


def acknowledged(snap, hold, live=0):
    """(drained, why) from the gateway's published snapshot (`jobs-active.json`) and the hold record. True only when
    all of these hold, so a snapshot written before the hold, by a gateway that has since stopped, or by a gateway
    that does not know about holds (an older version still serving during a deploy) never counts:

    - the snapshot is readable and well formed;
    - the process that wrote it is still running (pid with the same kernel start time);
    - it names this hold's id as valid: the admission decision that wrote it enforced this hold, and every later
      decision reads the hold afresh, so from then on nothing starts beyond what the hold allows;
    - its capacity is within the hold's reserve, and so is the larger of its running count and `live`, the job
      units systemd is running (`live_job_units`; None, unreadable, never counts as drained)."""
    hid = hold.get("id") if isinstance(hold, dict) else None
    if not hid:
        return False, "the hold has no id"
    if not isinstance(snap, dict):
        return False, "no readable gateway snapshot"
    try:
        pid, slots, running, cap = (int(snap[k]) for k in ("pid", "slots", "running", "capacity"))
    except (KeyError, TypeError, ValueError):
        return False, "malformed gateway snapshot"
    if snap.get("pid_start") is None or proc_start(pid) != snap["pid_start"]:
        return False, "the gateway that wrote the snapshot is not running"
    sh = snap.get("hold")
    if not isinstance(sh, dict) or sh.get("id") != hid or sh.get("valid") is not True:
        return False, "the gateway has not yet acknowledged this hold"
    allowed = slots - reserve_of(hold, slots)
    if cap > allowed:
        return False, "the gateway acknowledged the hold but is not enforcing its reserve"
    if live is None:
        return False, "cannot read the running job units"
    if running > allowed:
        return False, f"{running} job(s) still running"
    if live > allowed:
        return False, f"{live} job unit(s) still running outside the gateway's count (orphaned or not stopped)"
    return True, "acknowledged and drained"


def reserve_of(hold, slots):
    """How many of `slots` the hold keeps idle: "all" (the default) or a number."""
    r = hold.get("reserve", "all") if isinstance(hold, dict) else "all"
    if r == "all":
        return slots
    try:
        return max(0, min(slots, int(r)))
    except (TypeError, ValueError):
        return slots


def read(path):
    try:
        return json.loads(Path(path).read_text())
    except (OSError, ValueError):
        return None
