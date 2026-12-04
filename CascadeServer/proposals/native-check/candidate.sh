#!/usr/bin/env bash
# Build a Cascade commit on the server and run `lake check` on it, without the Mac (item 1, release evidence).
#   sudo bash candidate.sh COMMIT [paranoid] [MEMMAX]   e.g. candidate.sh 7ed92154749da8391eae5104c6bcce8076e2d30a
# Clones Cascade at COMMIT into a scratch dir (as cascade-lean; the only network use), checks that its lake-manifest
# pins exactly a Mathlib shelf entry's revisions for its toolchain, mounts that shelf entry as .lake/packages
# (overlay: the shared shelf is never written), then in one unit as cascade-lean with no network:
#   lake build (MATHLIB_NO_CACHE_ON_UPDATE=1)  ->  build.json
#   lake check [--paranoid]                      ->  check.json      (run_lake.py: wall, CPU, RSS, cgroup peak)
# Returns at once; follow with `measure.sh status`-style reads of the run directory.
set -euo pipefail
COMMIT=${1:?commit}; MODE=${2:-standard}; MEM=${3:-9G}
ROOT=/srv/cascade; BASE=$ROOT/scratch/native-check; HERE=$(cd "$(dirname "$0")" && pwd)
[[ $COMMIT =~ ^[0-9a-f]{40}$ ]] || { echo "full commit id" >&2; exit 2; }
stamp=$(date -u +%Y%m%dT%H%M%SZ); S=$BASE/cascade-${COMMIT:0:7}-$MODE-$stamp; unit=native-check-cand-$MODE-$stamp
install -d -m 0755 "$BASE"; install -d -o cascade-lean -g cascade-lean "$S" "$S/home"
sudo -u cascade-lean git -c advice.detachedHead=false clone -q --filter=blob:none https://github.com/WillWhittakerDHP/Cascade "$S/src"
sudo -u cascade-lean git -C "$S/src" checkout -q "$COMMIT"
P=$S/src/NATIVE/LEAN
sel=$(tr -d '[:space:]' < "$P/lean-toolchain")
key=$(python3 -I - "$P/lake-manifest.json" "$sel" "$ROOT/shared/mathlib" <<'PY'
import json, sys, pathlib
man = {p["name"]: p["rev"] for p in json.load(open(sys.argv[1]))["packages"]}
key = f"lean{sys.argv[2].split(':v')[1]}--{man['mathlib']}"
shelf = pathlib.Path(sys.argv[3]) / key / "shelf.json"
if not shelf.is_file(): sys.exit(f"no shelf entry {key}")
have = json.load(open(shelf))
if have["toolchain"] != sys.argv[2]: sys.exit(f"shelf {key} built with {have['toolchain']}")
diff = {n: (r, have["packages"].get(n)) for n, r in man.items() if have["packages"].get(n) != r}
if diff: sys.exit(f"manifest differs from shelf: {diff}")
print(key)
PY
)
TCB=$ROOT/shared/elan/toolchains/$(printf %s "$sel" | sed 's#/#--#; s#:#---#')/bin
[ -x "$TCB/lake" ] || { echo "toolchain $sel not installed" >&2; exit 2; }
install -d -o cascade-lean -g cascade-lean "$P/.lake" "$P/.lake/packages" "$S/ov" "$S/ov/upper"; install -d -m 700 "$S/ov/work"
mount -t overlay overlay -o "lowerdir=$ROOT/shared/mathlib/$key/packages,upperdir=$S/ov/upper,workdir=$S/ov/work,redirect_dir=off,metacopy=off" "$P/.lake/packages"
install -m 0644 "$HERE/run_lake.py" "$S/run_lake.py"
printf '{"commit":"%s","toolchain":"%s","shelf":"%s","mode":"%s","unit":"%s"}\n' "$COMMIT" "$sel" "$key" "$MODE" "$unit" > "$S/run.json"
args=(check); [ "$MODE" = paranoid ] && args+=(--paranoid)
systemd-run --unit="$unit" --uid=cascade-lean --gid=cascade-lean --working-directory="$P" \
  -p MemoryMax="$MEM" -p MemorySwapMax=4G -p CPUQuota=600% -p Nice=5 -p RuntimeMaxSec=8h \
  -p PrivateNetwork=yes -p PrivateTmp=yes \
  -p StandardOutput="file:$S/lake.log" -p StandardError="file:$S/lake.log" \
  --setenv=PATH="$TCB:$ROOT/shared/elan/bin:/usr/bin:/bin" --setenv=ELAN_HOME="$ROOT/shared/elan" \
  --setenv=HOME="$S/home" --setenv=LANG=C.UTF-8 --setenv=MATHLIB_NO_CACHE_ON_UPDATE=1 \
  /usr/bin/bash -c "python3 -I -B $S/run_lake.py $S/build.json build && python3 -I -B $S/run_lake.py $S/check.json ${args[*]}"
echo "started $unit -> $S (toolchain $sel, shelf $key)"
