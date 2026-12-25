#!/usr/bin/env python3
"""Each live research workspace's checkout and Git store, as the gateway keeps them.

    present_stores.py workspaces [--apply]     as cascade-gw

It names each whose Git store cannot be read, and exits 1 for those, which is worth knowing after a restore. With --apply it cuts
each to its own commits and the present tree, and marks those it cannot read. Running it again changes nothing.
"""
import argparse
import json
import os
import sys


def read(p):
    try:
        return json.loads(p.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None


def live(C, ws, m):
    return not (m.get("retired_at") or m.get("system") or (m.get("kind") or "research") != "research" or m.get("base") == "atlas") and (C.WS_ROOT / ws / "repo").is_dir()


def workspaces(apply):
    """Live research workspaces, each cut to its own commits and the present tree (core.cut). One whose store cannot be read is left whole, named,
    and marked: the gateway serves nothing from it until this runs clean on it, or it is retired. One at work is cut when
    its job ends."""
    sys.path.insert(0, os.environ.get("CASCADE_GATEWAY_CODE", "/opt/cascade/gateway"))
    from cascade_gateway import core as C
    n, broken, owed = 0, [], []
    for ws in sorted(p.stem for p in (C.STATE / "workspaces").glob("*.json")):
        m = read(C.ws_meta_path(ws)) or {}
        if not live(C, ws, m):
            continue
        n += 1
        try:
            C.git(ws, "rev-parse", "--verify", "HEAD^{commit}")
            C.git(ws, "rev-list", "--objects", "--quiet", "--all", "HEAD")          # everything it refers to is there
            if apply:
                C.cut(ws) or owed.append(ws)
            elif C.at_work(ws):
                owed.append(ws)
        except Exception as e:  # noqa: BLE001
            broken.append(f"{ws} ({type(e).__name__})")
            if apply:
                C._mark(ws, unreadable=type(e).__name__)
    return {"live research workspaces": n, "Git stores that cannot be read": broken, "at work": owed}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("store", choices=("workspaces",))
    ap.add_argument("--apply", action="store_true")
    a = ap.parse_args()
    done = workspaces(a.apply)
    print(json.dumps({"applied": a.apply, **done}, indent=1))
    return 1 if done["Git stores that cannot be read"] and not a.apply else 0


if __name__ == "__main__":
    raise SystemExit(main())
