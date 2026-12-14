"""Admission holds (CE-21 L0): the rule both the gateway (core.Admission) and deploy/admission_hold.py use to decide
whether a hold in `state/gateway/admission-hold.json` is in force. Standard library only, so deploy steps can import
it without the gateway's dependencies.

A hold is valid only while its ceiling `until` has not passed AND its owner is alive: the owning process (pid with
the same kernel start time, so a reused pid does not count) or the transient systemd unit the owner started. A clean
exit, a failure or an interruption ends it (the owner removes the file and stops its unit); a SIGKILL of the owner
leaves the file, which lapses as soon as the unit it started has ended, and at the latest at `until`."""
import json
import os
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


def unit_alive(unit):
    if not isinstance(unit, str) or not unit or "/" in unit:
        return False
    return (TRANSIENT / (unit if "." in unit else unit + ".service")).exists()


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
    if hold.get("pid") is not None and hold.get("pid_start") is not None and proc_start(hold["pid"]) == hold["pid_start"]:
        return True, "owner running"
    if unit_alive(hold.get("unit")):
        return True, "unit running"
    return False, "owner gone"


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
