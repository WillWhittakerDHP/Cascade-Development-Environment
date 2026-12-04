#!/usr/bin/env bash
# Measure Lean's native checking (`lake check`, `lake check --paranoid`) on a registered foundation build,
# without touching the shared store and without going through the research sandbox.
#
#   sudo bash measure.sh MODE [BUILD] [-- EXTRA LAKE ARGS]   MODE = standard | paranoid
#   sudo bash measure.sh status                               list runs and their results
#
# What it does (as root, then as cascade-lean):
#   1. overlays the build's compiled project (lower, read-only) with a scratch upper layer under
#      /srv/cascade/scratch/native-check/<run>/ (nothing is written to shared/foundations);
#   2. starts a transient systemd unit as cascade-lean: no network, its own /tmp, Nice 10, MemoryMax 9G,
#      CPUQuota 500%, RuntimeMaxSec 6h; outside cascade-research.slice so the research job limits (6G) don't
#      decide the measurement, and with a cap that leaves the services their memory;
#   3. runs `lake check [--paranoid]` in the overlay via run_lake.py, which writes result.json: exit code,
#      wall time, CPU, the largest single process's RSS, and the unit's cgroup memory.peak (which counts page
#      cache as well as anonymous memory, so it is an upper bound).
# Returns at once; poll with `status`. The unit is not collected, so `systemctl status <unit>` works afterwards.
# Engineering measurement only: no gateway tool, deploy step or research record changes.
set -euo pipefail
ROOT=/srv/cascade
BASE=$ROOT/scratch/native-check
HERE=$(cd "$(dirname "$0")" && pwd)

if [ "${1:-}" = status ]; then
  for d in "$BASE"/*/; do
    [ -d "$d" ] || continue
    printf '%s  ' "$(basename "$d")"
    if [ -f "$d/result.json" ]; then python3 -I -c "import json,sys;r=json.load(open(sys.argv[1]));print(json.dumps({k:r.get(k) for k in ('exit','wall_s','cpu_user_s','cpu_sys_s','max_rss_mib','cgroup_peak_mib')}))" "$d/result.json"
    else echo "running ($(systemctl is-active "$(cat "$d/unit")" 2>/dev/null || echo ?))"; fi
  done
  exit 0
fi

MODE=${1:?MODE: standard|paranoid|status}; shift
BUILD=${1:-1.0.0+lean4.35.0}; [ $# -gt 0 ] && shift
[ "${1:-}" = -- ] && shift
EXTRA=("$@")
case $MODE in standard) ARGS=(check);; paranoid) ARGS=(check --paranoid);; *) echo "MODE?" >&2; exit 2;; esac
ARGS+=("${EXTRA[@]}")

real=$(readlink -f "$ROOT/shared/foundations/$BUILD")
[ -f "$real/identity.json" ] || { echo "no such build $BUILD" >&2; exit 2; }
id=$(basename "$real")
tc=$(python3 -I -c "import json,sys;print(json.load(open(sys.argv[1]))['toolchain']['elan'])" "$real/identity.json")
TCB=$ROOT/shared/elan/toolchains/$(printf %s "$tc" | sed 's#/#--#; s#:#---#')/bin
[ -x "$TCB/lake" ] || { echo "toolchain bin missing: $TCB" >&2; exit 2; }

stamp=$(date -u +%Y%m%dT%H%M%SZ)
run="$id-$MODE-$stamp"; S=$BASE/$run; unit="native-check-$MODE-$stamp"
install -d -m 0755 "$ROOT/scratch" "$BASE"
install -d -m 0755 "$S"; install -d -m 0700 "$S/work"
install -d -o cascade-lean -g cascade-lean "$S/upper" "$S/merged" "$S/home"
mount -t overlay overlay -o "lowerdir=$real/project,upperdir=$S/upper,workdir=$S/work,redirect_dir=off,metacopy=off" "$S/merged"
install -m 0644 "$HERE/run_lake.py" "$S/run_lake.py"
echo "$unit" > "$S/unit"
python3 -I -c "import json,sys;json.dump({'build':sys.argv[1],'build_id':sys.argv[2],'toolchain':sys.argv[3],'args':sys.argv[4:]},open(sys.argv[5],'w'),indent=1)" \
  "$BUILD" "$id" "$tc" "${ARGS[@]}" "$S/run.json"
chown cascade-lean: "$S"

systemd-run --unit="$unit" --uid=cascade-lean --gid=cascade-lean --working-directory="$S/merged" \
  -p MemoryMax=9G -p MemorySwapMax=2G -p CPUQuota=500% -p Nice=10 -p RuntimeMaxSec=6h \
  -p PrivateNetwork=yes -p PrivateTmp=yes \
  -p StandardOutput="file:$S/lake.log" -p StandardError="file:$S/lake.log" \
  --setenv=PATH="$TCB:$ROOT/shared/elan/bin:/usr/bin:/bin" --setenv=ELAN_HOME="$ROOT/shared/elan" \
  --setenv=HOME="$S/home" --setenv=LANG=C.UTF-8 \
  /usr/bin/python3 -I -B "$S/run_lake.py" "$S/result.json" "${ARGS[@]}"
echo "started $unit  ->  $S"
