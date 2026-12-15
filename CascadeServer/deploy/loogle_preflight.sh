#!/usr/bin/env bash
# Host preflight for the Mathlib index's admission hold (CE-21 L1), run by hand as root BEFORE the first real index
# build is requested:   sudo bash /opt/cascade/src/CascadeServer/deploy/loogle_preflight.sh
# Not a deploy step (apply.sh runs only NN-*.sh). It is harmless: it never touches the real admission-hold.json (its
# holds are in a scratch directory the gateway does not read), starts no research work, never stops the gateway, and
# its transient units run `true` or `sleep` as cascade-lean for a few seconds. It checks, on this host, the
# assumptions the tests can only simulate:
#   P1  the transient unit directory is listable by root (deploy) and by cascade-gw (the gateway), and both count the
#       same cascade-job units;
#   P2  cascade-gw can read a root process's start time in /proc (otherwise every hold reads "owner gone");
#   P3  a transient unit started like the build's is listed while it runs and disappears once it is stopped and
#       collected (release's assumption), and the build's properties (MemoryMax from config/loogle.json, swap 0,
#       CPUWeight, Nice, RuntimeMaxSec) are accepted;
#   P4  the unit is already registered when its ExecStartPre=+ runs, and that root pre-step can see the owner's
#       /proc entry (the guard's two premises);
#   P5  the real guard lets the unit run for an unbroken hold whose owner is alive;
#   P6  the real guard refuses, and the command never runs, for a hold marked released, for another hold's id, and
#       for a hold whose owner died before the launch although its registered unit makes it read valid (the revival
#       case).
# Prints PASS/FAIL per check; exit 0 only if all pass.
. "$(dirname "$0")/lib.sh"; need_root
CFG="$SERVER_DIR/config/loogle.json"
AH="/usr/bin/python3 -I -B $DEPLOY_DIR/admission_hold.py"
PY="/usr/bin/python3 -I -B"
GWPATH="$SERVER_DIR/gateway"
TR="${CASCADE_SYSTEMD_TRANSIENT:-/run/systemd/transient}"
mem=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["index_memory_max"])' "$CFG")
w=$(mktemp -d /tmp/cascade-loogle-preflight.XXXXXX); chmod 755 "$w"
install -d -o cascade-lean -g cascade-lean -m 755 "$w/out"
fails=0; units=()
pass() { echo "PASS $*"; }
fail() { echo "FAIL $*"; fails=$((fails + 1)); }
done_() { for u in "${units[@]}"; do systemctl stop "$u" 2>/dev/null || true; done; rm -rf "$w"; }
trap done_ EXIT
H() { $PY -c "import sys; sys.path.insert(0, sys.argv[1]); from cascade_gateway import hold as H; $1" "$GWPATH" "${@:2}"; }
Hgw() { runuser -u cascade-gw -- $PY -c "import sys; sys.path.insert(0, sys.argv[1]); from cascade_gateway import hold as H; $1" "$GWPATH" "${@:2}"; }
props=(--uid=cascade-lean --gid=cascade-lean --property=MemoryMax="$mem" --property=MemorySwapMax=0
       --property=CPUWeight=25 --property=Nice=10 --property=RuntimeMaxSec=120)

# P1, P2
r=$(H 'n=H.transient_units(); print("None" if n is None else H.live_job_units())')
g=$(Hgw 'n=H.transient_units(); print("None" if n is None else H.live_job_units())' 2>&1)
[ "$r" != None ] && [ "$g" = "$r" ] && pass "P1 $TR listable by root and cascade-gw; both count $r cascade-job unit(s)" \
  || fail "P1 transient inventory: root=$r cascade-gw=$g (the gateway must be able to list $TR)"
s=$(Hgw 'print(H.proc_start(int(sys.argv[2])))' $$ 2>&1)
[ "$s" = "$(H 'print(H.proc_start(int(sys.argv[2])))' $$)" ] && [ "$s" != None ] \
  && pass "P2 cascade-gw reads a root process's start time ($s)" \
  || fail "P2 cascade-gw cannot read /proc/$$/stat ($s): every hold would read 'owner gone' (hidepid?)"

# P3: registration, properties, stop and collection
u="cascade-loogle-preflight-$$-run"; units+=("$u")
if systemd-run --quiet --collect --unit="$u" "${props[@]}" /bin/sleep 60; then
  st=$(H 'print(H.unit_state(sys.argv[2]))' "$u")
  systemctl stop "$u" || true
  for _ in $(seq 50); do [ "$(H 'print(H.unit_state(sys.argv[2]))' "$u")" = False ] && break; sleep 0.2; done
  en=$(H 'print(H.unit_state(sys.argv[2]))' "$u")
  [ "$st" = True ] && [ "$en" = False ] && pass "P3 unit listed while running ($TR/$u.service), gone once stopped; build properties accepted (MemoryMax=$mem)" \
    || fail "P3 unit state while running=$st, after stop=$en"
else
  fail "P3 systemd-run refused the build's properties (MemoryMax=$mem ...)"
fi

# P4: what a root ExecStartPre sees: its own unit registered, and the owner's /proc entry
cat > "$w/probe.py" <<'PY'
import sys
sys.path.insert(0, sys.argv[1])
from cascade_gateway import hold as H
unit, owner, out = sys.argv[2:5]
open(out, "w").write(f"{H.unit_state(unit)} {H.proc_start(int(owner))}\n")
PY
u="cascade-loogle-preflight-$$-probe"; units+=("$u")
systemd-run --quiet --wait --collect --unit="$u" "${props[@]}" \
  --property=ExecStartPre="+$PY $w/probe.py $GWPATH $u $$ $w/probe.out" /bin/true || true
read -r reg own < "$w/probe.out" 2>/dev/null || { reg=missing; own=missing; }
[ "$reg" = True ] && [ "$own" = "$(H 'print(H.proc_start(int(sys.argv[2])))' $$)" ] \
  && pass "P4 the root pre-step runs with its unit registered and sees the owner's start time" \
  || fail "P4 pre-step saw unit_state=$reg owner_start=$own (the guard's premises do not hold here)"

# P5, P6: the real guard, against holds in the scratch directory
launch() {  # launch NAME HOLDFILE ID: run `touch` as the stand-in build, behind the real guard; prints built|refused
  local u="cascade-loogle-preflight-$$-$1"; units+=("$u")
  rm -f "$w/out/$1"
  systemd-run --quiet --wait --collect --unit="$u" "${props[@]}" \
    --property=ExecStartPre="+$AH guard $2 --unit $u --id $3" /usr/bin/touch "$w/out/$1" >/dev/null 2>&1 || true
  [ -e "$w/out/$1" ] && echo built || echo refused
}
hold() {  # hold NAME OWNER_PID: a hold in the scratch directory for that launch's unit; prints its id
  $AH acquire "$w/$1.json" --unit "cascade-loogle-preflight-$$-$1" --pid "$2" --secs 300 --reason preflight
}
id=$(hold ok $$); [ "$(launch ok "$w/ok.json" "$id")" = built ] \
  && pass "P5 guard lets the unit run for an unbroken hold with its owner alive" || fail "P5 guard refused a good hold"
id=$(hold rel $$); $AH release "$w/rel.json" --pid $$ --wait-unit 0 >/dev/null 2>&1 || true
[ "$(launch rel "$w/rel.json" "$id")" = refused ] && pass "P6a guard refuses after release" || fail "P6a guard ran a released hold"
id=$(hold other $$); [ "$(launch other "$w/other.json" 0000000000000000)" = refused ] \
  && pass "P6b guard refuses another hold's id" || fail "P6b guard ran under a foreign id"
sleep 300 & dead=$!
id=$(hold dead $dead); kill -9 $dead; wait $dead 2>/dev/null || true
[ "$(launch dead "$w/dead.json" "$id")" = refused ] \
  && pass "P6c guard refuses a hold whose owner died before the launch (no revival by the registered unit)" \
  || fail "P6c guard ran a lapsed hold revived by its unit"

echo "$([ $fails = 0 ] && echo ok || echo FAILED): $fails failure(s)"
[ $fails = 0 ]
