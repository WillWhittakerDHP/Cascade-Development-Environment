#!/usr/bin/env bash
# One time only: remove the five workspaces of CE-40, which has ended. Nothing goes while CE-40 is open, while one of them
# is at work, or when what is found is not exactly those five.
. "$(dirname "$0")/lib.sh"; need_root
python3 -I - <<'PY'
import json, os, pathlib, re, shutil, subprocess
ENV = os.environ
ROOT = pathlib.Path(ENV.get("CASCADE_ROOT", "/srv/cascade"))
STATE = pathlib.Path(ENV.get("CASCADE_GW_STATE", ROOT / "state/gateway"))
RECORD = pathlib.Path(ENV.get("CASCADE_COMMISSIONS_ROOT", "/srv/cascade-commissions")) / "repo/commissions/CE-40/commission.yaml"
MOUNTS, SLOTS = ROOT / "mounts", ["cascade-research", *(f"cascade-research-{n}" for n in range(2, 6))]


def loads(p):
    return json.loads(p.read_text()) if p.is_file() else {}


def ours(p):
    return loads(p).get("commission") == "CE-40"


if not re.search(r"^state: *['\"]?(stopped|closed)", RECORD.read_text(), re.M):
    raise SystemExit("nothing was removed: CE-40 has not ended")
metas = sorted(f for f in (STATE / "workspaces").glob("*.json") if ours(f))
if sorted(f.stem for f in metas) != sorted(SLOTS) or any(loads(f).get("retired_at") for f in metas):
    raise SystemExit(f"nothing was removed: CE-40 has {[f.stem for f in metas]}")
if any(j.get("workspace") in SLOTS for j in loads(STATE / "jobs-active.json").get("jobs", [])):
    raise SystemExit("nothing was removed: a workspace is at work")
go = []
for ws in SLOTS:
    for m in (MOUNTS / ws / "foundation", MOUNTS / ws / "packages"):
        if os.path.ismount(m):
            subprocess.run(["umount", str(m)], check=True)
    user = loads(MOUNTS / f"{ws}.json").get("user") or f"cascade-w-{ws}"
    subprocess.run(["usermod", "--lock", "--expiredate", "1", user], capture_output=True)       # as when one is retired
    go += [ROOT / "workspaces" / ws, MOUNTS / ws, MOUNTS / f"{ws}.json", STATE / "git" / f"{ws}.git", STATE / "held-commits" / ws]
go += [f.parent for f in STATE.glob("handed-on/*/*/workspace.json") if ours(f)]
go += [f for f in (STATE / "published").glob("*.json") if ours(f)] + metas          # the records last
go = [p for p in go if p.exists()]
mounted = [x.split()[1] for x in pathlib.Path("/proc/mounts").read_text().splitlines()]
for p in go:
    if any(x == str(p) or x.startswith(f"{p}/") for x in mounted):
        raise SystemExit(f"{p} still has a mount in it; stopped there")
    shutil.rmtree(p) if p.is_dir() else p.unlink()
print(f"removed: {len(go)} places of {len(metas)} workspaces; still there: {sum(p.exists() for p in go)}")
PY
