#!/usr/bin/env bash
# Loogle's Mathlib index (CE-17 L5). HELD: does nothing unless config/loogle.json `index_build_for` names the current
# Mathlib shelf key (lean<ver>--<mathlib rev>) of the active release's ordinary build, so an ordinary deploy never
# starts this heavy job and a pin change never rebuilds by itself (it needs a new, explicit request).
# When requested it is an ops job, not a research job: preflight requires MemAvailable >= index_min_available_gib, a
# staged binary (step 46) built with the shelf's toolchain and a Lake trace for Mathlib (Loogle keys the index to
# Mathlib's depHash and refuses a stale one). It then holds gateway admission for the whole build (CE-21 L0; see
# admission_hold.py): new compute jobs wait in the gateway's queue, running ones finish, and the build starts only
# once the serving gateway has acknowledged this hold by id and runs nothing, and systemd runs no cascade-job unit
# either (up to index_drain_secs, else the build
# is deferred; a gateway that does not know holds never acknowledges). The hold ends however this step ends: the EXIT
# trap stops the build's unit and removes the hold once the unit has ended (if the stop fails, the hold is kept and
# lapses when the unit ends); if this shell is killed outright, the hold lapses when the unit ends, and at the latest
# at its ceiling. It
# repairs the shelf's .hash files (#350), then builds under systemd with MemoryMax=index_memory_max, below research on
# the CPU, and records the measured time, memory peak and Mathlib depHash in index.json (the gateway compares that
# hash with the shelf's trace and reports a stale index as unavailable). The index is versioned by shelf key and
# Loogle commit.
. "$(dirname "$0")/lib.sh"; need_root
CFG="$SERVER_DIR/config/loogle.json"; L="$CASCADE_ROOT/shared/loogle"
want=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1])).get("index_build_for") or "")' "$CFG")
[ -n "$want" ] || { log "Mathlib index: held (config/loogle.json index_build_for is null)"; exit 0; }
key=$(python3 -I - "$REPO_DIR" "$CASCADE_ROOT/shared/foundations" <<'PY'
import json, sys, os
repo, store = sys.argv[1:3]
sys.path.insert(0, os.path.join(repo, "scripts"))
import cascade_versions as cv
b = cv.ordinary_build(None, cv.load(repo))["name"]
ident = json.load(open(os.path.join(store, b, "identity.json")))
man = json.load(open(os.path.join(os.path.realpath(os.path.join(store, b)), "project", "lake-manifest.json")))
rev = next(p["rev"] for p in man["packages"] if p["name"] == "mathlib")
print(f"lean{ident['toolchain']['elan'].split(':v')[1]}--{rev}")
PY
)
[ "$want" = "$key" ] || { log "WARNING Mathlib index: requested for $want but the ordinary build's shelf is $key; nothing built (request the current key)"; exit 0; }
cur="$L/current.json"; [ -f "$cur" ] || { log "WARNING Mathlib index: no staged Loogle binary (run step 46); nothing built"; exit 0; }
read -r BIN COMMIT SEL < <(python3 -I -c 'import json,sys; c=json.load(open(sys.argv[1])); print(c["bin"], c["commit"], c["toolchain"])' "$cur")
shelf="$CASCADE_ROOT/shared/mathlib/$key"
[ -f "$shelf/shelf.json" ] || { log "WARNING Mathlib index: no shelf $key (step 52); nothing built"; exit 0; }
[ "$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["toolchain"])' "$shelf/shelf.json")" = "$SEL" ] \
  || { log "WARNING Mathlib index: shelf $key was built with another toolchain than Loogle ($SEL); nothing built"; exit 0; }
dir="$L/index/$key--loogle-${COMMIT:0:12}"
if [ -f "$dir/index.json" ] && [ -f "$dir/Mathlib.loogle-index" ]; then log "Mathlib index $(basename "$dir") present"; exit 0; fi
trace="$shelf/packages/mathlib/.lake/build/lib/lean/Mathlib.trace"
[ -f "$trace" ] || { log "WARNING Mathlib index: no Lake trace at $trace (Loogle cannot key the index); nothing built"; exit 0; }

# preflight: memory and a quiet research window, read at the moment of starting
min=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["index_min_available_gib"])' "$CFG")
avail=$(awk '/MemAvailable/ {printf "%d", $2/1048576}' /proc/meminfo)
[ "$avail" -ge "$min" ] || { log "WARNING Mathlib index deferred: MemAvailable ${avail} GiB < ${min} GiB required (config/loogle.json)"; exit 0; }
cfgv() { python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1])).get(sys.argv[2], sys.argv[3]))' "$CFG" "$1" "$2"; }
drain=$(cfgv index_drain_secs 1800); runmax=$(cfgv index_runtime_max_secs 7200)
GWS="$CASCADE_ROOT/state/gateway"; HOLD="$GWS/admission-hold.json"; JOBS="$GWS/jobs-active.json"
AH="python3 -I -B $DEPLOY_DIR/admission_hold.py"
unit="cascade-loogle-index-$(date +%s)"; tmp="$dir.tmp"
cleanup() {
  local rc=$?
  systemctl stop "$unit" 2>/dev/null || true             # an interrupted build must not keep running unheld
  # release refuses while the unit is still there: if the stop failed, the hold stays in force (the running unit
  # keeps it valid) and lapses when the unit ends, at the latest at its ceiling
  $AH release "$HOLD" --pid $$ --wait-unit 60 || log "WARNING admission hold kept: build unit $unit did not end" || true
  [ "$rc" = 0 ] || rm -rf "$tmp"
  exit "$rc"
}
trap cleanup EXIT
trap 'exit 130' INT TERM HUP
# The ceiling covers the drain, the build's own RuntimeMaxSec and ten minutes for recording; it is the latest the
# hold can last even if this shell and the unit both vanish without cleaning up.
hid=$($AH acquire "$HOLD" --unit "$unit" --pid $$ --secs $((drain + runmax + 600)) --reserve all \
  --reason "Loogle Mathlib index build (deploy step 47)") \
  || { log "WARNING Mathlib index deferred: another admission hold is in force"; trap - EXIT; exit 0; }
log "admission held for the Mathlib index: waiting up to ${drain}s for the gateway to acknowledge the hold and for running jobs to finish (new ones queue)"
if ! $AH drained "$HOLD" "$JOBS" --pid $$ --secs "$drain"; then
  log "WARNING Mathlib index deferred: the gateway did not acknowledge the hold or jobs still ran after ${drain}s; hold released, retry in a quiet window"
  exit 0
fi
avail=$(awk '/MemAvailable/ {printf "%d", $2/1048576}' /proc/meminfo)
[ "$avail" -ge "$min" ] || { log "WARNING Mathlib index deferred: MemAvailable ${avail} GiB < ${min} GiB after draining"; exit 0; }

# the ceiling now counts from the build's start: its RuntimeMaxSec plus ten minutes for stopping and recording
$AH extend "$HOLD" --pid $$ --secs $((runmax + 600)) || die "the admission hold ended before the build started"
python3 -I -B "$DEPLOY_DIR/lake_hashes.py" "$shelf/packages" > /tmp/cascade-loogle-hashes.json \
  || die "the shelf has .hash files Lake cannot read (see /tmp/cascade-loogle-hashes.json)"
mem=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["index_memory_max"])' "$CFG")
lp=$(find "$shelf/packages" -mindepth 4 -maxdepth 4 -path '*/.lake/build/lib' -printf '%p/lean:' 2>/dev/null)
tcl="$CASCADE_ROOT/shared/elan/toolchains/$(echo "$SEL" | sed 's#/#--#; s#:#---#')/lib/lean"
rm -rf "$tmp"; install -d -o cascade-lean -g cascade-lean "$tmp"
log "building the Mathlib index $(basename "$dir") (MemoryMax=$mem, MemAvailable ${avail} GiB)"
t0=$(date +%s)
# The unit's own ExecStartPre (as root, `+`) refuses to start the build unless this hold is still in force and not
# marked released, so a launch still pending when this step is interrupted can never build unheld (see release).
# In the background with `wait`: bash runs a trapped signal's handler only after a *foreground* child exits, which
# here could be two hours; `wait` returns at once on the signal, so the trap stops the unit and releases the hold.
# Not --quiet: with --wait, systemd-run's closing summary ("Memory peak: …") is the only record of the build's peak
# (--collect removes the unit, so it cannot be read afterwards); --quiet suppressed it and L1 logged "unrecorded".
( systemd-run --wait --pipe --collect --unit="$unit" --uid=cascade-lean --gid=cascade-lean \
  --property=MemoryMax="$mem" --property=MemorySwapMax=0 --property=CPUWeight=25 --property=Nice=10 \
  --property=RuntimeMaxSec="$runmax" \
  --property=ExecStartPre="+/usr/bin/python3 -I -B $DEPLOY_DIR/admission_hold.py guard $HOLD --unit $unit --id $hid" \
  --setenv=LEAN_PATH="${lp}${tcl}" --setenv=HOME=/tmp \
  "$BIN" --module Mathlib --index-mode write --index-file "$tmp/Mathlib.loogle-index" 2>&1 | tee /tmp/cascade-loogle-index.log | tail -5 ) &
wait $!
secs=$(( $(date +%s) - t0 ))
[ -s "$tmp/Mathlib.loogle-index" ] || die "the index build produced no index (see /tmp/cascade-loogle-index.log)"
peak=$(grep -o 'Memory peak: [^,]*' /tmp/cascade-loogle-index.log | tail -1 | cut -d' ' -f3- || true)
python3 -I - "$tmp/index.json" "$key" "$COMMIT" "$SEL" "$secs" "${peak:-unrecorded}" "$trace" "$tmp/Mathlib.loogle-index" <<'PY'
import json, sys, os, time
out, key, commit, sel, secs, peak, trace, idx = sys.argv[1:9]
json.dump({"schema": "CASCADE-LOOGLE-INDEX-1", "key": key, "loogle_commit": commit, "toolchain": sel,
           "mathlib_rev": key.split("--", 1)[1], "module": "Mathlib",
           "mathlib_dep_hash": json.load(open(trace)).get("depHash"), "build_secs": int(secs), "memory_peak": peak,
           "bytes": os.path.getsize(idx), "built_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())},
          open(out, "w"), indent=1)
PY
chown -R cascade-lean:cascade-lean "$tmp"; chmod -R a+rX,go-w "$tmp"; rm -rf "$dir"; mv "$tmp" "$dir"
log "Mathlib index $(basename "$dir"): ${secs}s, memory peak ${peak:-unrecorded}, $(du -sh "$dir" | cut -f1)"
