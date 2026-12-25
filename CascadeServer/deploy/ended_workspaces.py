#!/usr/bin/env python3
"""One time only: remove the workspaces of finished commissions.

    ended_workspaces.py [--apply]      as root

The checkouts, Git stores, records and held commits of every workspace whose commission is stopped or closed, live or
retired, and of every retired workspace made without a commission; the end-to-end tests' old checkouts and stores; and the
marks of commits that finished commissions published. A workspace of an open commission stays, and so does a live one made
without any. The Owner agreed to these workspaces by name (25 December 2026): AGREED is the digest of the names, and
nothing goes when what is found differs. Without --apply it says what would go.
"""
import calendar
import collections
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import time

ENV = os.environ
AGREED = "0b597c264abbbed9bff3e3a8edbaad3ddd5b398ee848c9c1bc309374beb85bf8"
ROOT = pathlib.Path(ENV.get("CASCADE_ROOT", "/srv/cascade"))
STATE = pathlib.Path(ENV.get("CASCADE_GW_STATE", ROOT / "state/gateway"))
REGISTRY = pathlib.Path(ENV.get("CASCADE_COMMISSIONS_ROOT", "/srv/cascade-commissions")) / "repo/commissions"
MOUNTS = ROOT / "mounts"
WORK, STORES, HELD = ROOT / "workspaces", STATE / "git", STATE / "held-commits"


def state(commission):
    """A commission's state in the registry, or None when the registry has none of that name."""
    f = REGISTRY / commission / "commission.yaml"
    return re.search(r"^state: *['\"]?(\w+)", f.read_text(), re.M)[1] if f.is_file() else None


def loads(p):
    try:
        return json.loads(p.read_text())
    except (OSError, ValueError):
        return {}


def when(text):
    """`2026-12-20T10:11:12.5+00:00` and `20261220T101112Z` as seconds."""
    d = re.sub(r"\D", "", str(text or ""))[:14]
    return calendar.timegm(time.strptime(d, "%Y%m%d%H%M%S")) if len(d) == 14 else 0


def remove(apply):
    if not any(state(f.parent.name) == "open" for f in REGISTRY.glob("*/commission.yaml")):
        raise SystemExit("nothing was removed: no open commission was read in the registry")
    metas = {f.stem: loads(f) for f in sorted((STATE / "workspaces").glob("*.json"))}
    past = {a.parent: loads(a) for a in sorted(STATE.glob("handed-on/*/*/workspace.json"))}

    def ended(m):
        c = m.get("commission")
        return bool(c) and state(c) in ("stopped", "closed")

    def goes(m):
        return ended(m) or not m.get("commission") and bool(m.get("retired_at"))
    agreed = sorted(ws for ws, m in metas.items() if goes(m))
    if hashlib.sha256("\n".join(agreed).encode()).hexdigest() != ENV.get("CASCADE_AGREED", AGREED):
        raise SystemExit(f"nothing was removed: these {len(agreed)} workspaces are not the ones agreed on")
    go, last, stay, units = [], [], collections.Counter(), []
    for ws, m in metas.items():
        if ws != m.get("ws", ws) or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", ws):
            raise SystemExit(f"{ws}: its record names another workspace")
        if not goes(m):
            stay[f"{'retired' if m.get('retired_at') else 'live'}, commission {m.get('commission') or 'none'}"] += 1; continue
        if not m.get("retired_at"):
            units.append(ws); go += [WORK / ws, MOUNTS / ws, MOUNTS / f"{ws}.json"]
        go += [STORES / f"{ws}.git", HELD / ws]
        last.append(STATE / "workspaces" / f"{ws}.json")
    of = [(ws, when(m.get("retired_at")), m) for ws, m in metas.items() if m.get("retired_at")]
    of += [(a.parent.name, when(m.get("retired_at")), m) for a, m in past.items()]
    of += [(a.parent.parent.name, when(m.get("retired_at")), {"test": True}) for a in STATE.glob("test-history/*/*/workspace.json") for m in (loads(a),)]
    for d in sorted((WORK / ".retired").glob("*")):
        name, _, stamp = d.name.removesuffix(".json").rpartition("-")
        whose = [m for ws, t, m in of if ws == name and abs(t - when(stamp)) < 300]
        if name.startswith("e2e-") or whose and all(m.get("test") or goes(m) for m in whose):
            go.append(d)
        else:
            stay["retired checkout of " + ("another commission or none" if whose else "no known workspace")] += 1
            print(f"stays: {d.name}")
    go += sorted((STATE / "test-history").glob("*"))
    go += [f for f in sorted((STATE / "published").glob("*.json")) if ended(loads(f))]
    go += [a for a, m in past.items() if ended(m)] + last          # the records last: they say what the rest is
    go = [p for p in dict.fromkeys(go) if p.exists() or p.is_symlink()]
    busy = [ws for ws in units if any(j.get("workspace") == ws for j in loads(STATE / "jobs-active.json").get("jobs", []))]
    print(json.dumps({"apply": apply, "workspaces": len(agreed), "live ones": len(units), "at work": busy, "places": dict(collections.Counter(str(p.parent) for p in go).most_common(12)),
                      "stay": stay}, indent=1))
    if busy:
        raise SystemExit("nothing was removed: a workspace is at work")
    if not apply:
        return
    for ws in units:
        for m in (MOUNTS / ws / "foundation", MOUNTS / ws / "packages"):
            if os.path.ismount(m):
                subprocess.run(["umount", str(m)], check=True)
        user = loads(MOUNTS / f"{ws}.json").get("user") or f"cascade-w-{ws}"
        subprocess.run(["usermod", "--lock", "--expiredate", "1", user], capture_output=True)       # as when one is retired
    mounted = [x.split()[1] for x in pathlib.Path("/proc/mounts").read_text().splitlines()]
    for p in go:
        if any(x == str(p) or x.startswith(f"{p}/") for x in mounted):
            raise SystemExit(f"{p} still has a mount in it; stopped there")
        shutil.rmtree(p) if p.is_dir() and not p.is_symlink() else p.unlink()
    print(f"removed: {len(go)}; still there: {sum(p.exists() for p in go)}")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--apply"]):
        raise SystemExit(__doc__)
    remove(bool(sys.argv[1:]))
