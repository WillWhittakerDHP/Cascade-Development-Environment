#!/usr/bin/env bash
# Server-side end-to-end test (run as root). Uses a throwaway token kept in a root-only file, never printed.
#   e2e.sh [STEP...]   steps: auth commission ws check snippet probe beam lab decl deps bank research concurrency queue cleanup
#   (research is read-only against the live memory: it never commits a record)
set -uo pipefail
# e2e holds the deploy lock for its whole run (notes E-1): a deploy started meanwhile is refused instead of
# restarting the gateway under the tests, and e2e is refused while a deploy runs.
exec 9>"${CASCADE_DEPLOY_LOCK:-/run/cascade-deploy.lock}"
flock -n 9 || { echo "refused: a deploy (or another e2e run) holds the deploy lock; see apply.sh --log" >&2; exit 3; }
TOKF=/root/.cascade-e2e-token; U=http://127.0.0.1:8471
grep -q '^cgw_' $TOKF 2>/dev/null || cascade-admin token create e2e-test research,bank | grep '^cgw_' > $TOKF; chmod 600 $TOKF
# Tokens reach curl through root-only header files (-H @file), never its command line, where `ps` shows them to
# every user on the host (how te6c0d66b and t9cb170cd were exposed). printf is a builtin, so no argv carries them.
HD=$(mktemp -d); chmod 700 "$HD"; trap 'rm -rf "$HD"' EXIT   # replaced by finish() below
hf() { printf 'Authorization: Bearer %s\n' "$2" > "$HD/$1"; echo "$HD/$1"; }
TH=$(hf main "$(cat $TOKF)"); pass=0; fail=0
# The stored token can be revoked (5 Dec: the Owner revoked t9cb170cd, and 22 checks failed with 401). If it no longer
# authenticates, make a fresh one; the new secret never reaches argv or the log.
if [ "$(curl -s -o /dev/null -w '%{http_code}' -H @"$TH" -H 'Content-Type: application/json' -X POST $U/api/v1/status -d '{}')" = 401 ]; then
  echo "e2e: the stored e2e token no longer authenticates; making a fresh one"
  cascade-admin token create e2e-test research,bank | grep '^cgw_' > $TOKF; chmod 600 $TOKF
  TH=$(hf main "$(cat $TOKF)")
  [ "$(curl -s -o /dev/null -w '%{http_code}' -H @"$TH" -H 'Content-Type: application/json' -X POST $U/api/v1/status -d '{}')" = 200 ] || { echo "e2e: fresh token refused" >&2; exit 4; }
fi
# One call may take at most E2E_CALL_SECS (default 2100 s: the gateway's longest job timeout, 1800 s, plus queueing); a
# call that hangs past it fails its check instead of holding the deploy lock (cascade-ops also bounds the whole run).
api() { curl -sS -m "${E2E_CALL_SECS:-2100}" -H @"$TH" -H 'Content-Type: application/json' -X POST "$U/api/v1/$1" -d "${2:-{\}}"; }
ok() { if [ "$1" = 0 ]; then pass=$((pass+1)); echo "PASS $2"; else fail=$((fail+1)); echo "FAIL $2 ${3:-}"; fi; }
jqok() { python3 -I -c "import json,sys;d=json.load(sys.stdin);sys.exit(0 if ($1) else 1)"; }
show() { python3 -I -c "import json,sys;d=json.load(sys.stdin);print(json.dumps($1)[:${2:-600}])"; }
steps=${*:-auth commission ws check snippet probe beam lab decl deps bank research release concurrency queue}   # bank skips itself on a real bank
SRC=/opt/cascade/src/CascadeServer/tests
# Every run gets its own fresh workspace pair, created by `ws` and retired when the run ends, whether it passes, fails
# or is stopped (#255). A reused pair kept the checkout it was created from: on 6 Dec 2026 the Lab steps were still
# testing CascadeLab 1.2.2. Workspace names are never reusable once retired, so the pair is named for this run.
n=$(date +%s); WA=e2e-a-$n; WB=e2e-b-$n; MADE=""
WSF=/root/.cascade-e2e-workspaces   # the pair earlier versions kept between runs; `ws` retires it once
finish() {
  rc=$?
  [ "$rc" = 143 ] && echo "e2e: stopped (TERM: the run's time limit or an operator); retiring this run's workspaces"
  for w in $MADE; do api ws_retire "{\"workspace\":\"$w\",$BIND}" >/dev/null 2>&1 && echo "retired $w" || echo "e2e: could not retire $w" >&2; done
  rm -rf "$HD"; exit $rc
}
trap finish EXIT; trap 'exit 143' TERM INT HUP
# Steps that use the pair get it even when `ws` wasn't named.
case " $steps " in *" ws "*) ;; *" check "*|*" snippet "*|*" probe "*|*" beam "*|*" lab "*|*" decl "*|*" concurrency "*|*" queue "*) steps="ws $steps" ;; esac

# Every write names an open commission and an issued participant (design #79 step 3). e2e works under its own
# engineering commission, CE-99 (engineering, never research), as its lead; the `commission` step opens it once.
COM=CE-99; BIND="\"commission\":\"$COM\",\"participant_id\":\"lead\""

for s in $steps; do case $s in
auth)
  c=$(curl -s -o /dev/null -w '%{http_code}' -X POST $U/api/v1/status); [ "$c" = 401 ]; ok $? "no token → 401 ($c)"
  c=$(curl -s -o /dev/null -w '%{http_code}' -H 'Authorization: Bearer cgw_tdeadbeef_x' -X POST $U/api/v1/status); [ "$c" = 401 ]; ok $? "forged token → 401 ($c)"
  R=$(cascade-admin token create e2e-research-only research | grep '^cgw_')
  c=$(curl -s -o /dev/null -w '%{http_code}' -H @"$(hf r "$R")" -H 'Content-Type: application/json' -X POST $U/api/v1/bank_status -d '{}'); [ "$c" = 403 ]; ok $? "research-only token → bank 403 ($c)"
  tid=$(cascade-admin token list | awk '/e2e-research-only/ && !/REVOKED/{print $1}' | tail -1); cascade-admin token revoke "$tid" >/dev/null
  c=$(curl -s -o /dev/null -w '%{http_code}' -H @"$HD/r" -X POST $U/api/v1/status); [ "$c" = 401 ]; ok $? "revoked token → 401 ($c)"
  c=$(curl -s -o /dev/null -w '%{http_code}' -H @"$TH" -H 'Content-Type: application/json' -X POST $U/api/v1/ops_health -d '{}'); [ "$c" = 403 ]; ok $? "research,bank token → ops 403 ($c)" ;;
commission)
  M=$(cascade-admin token create e2e-commission memory | grep '^cgw_')
  MH=$(hf m "$M"); m() { curl -sS -m 300 -H @"$MH" -H 'Content-Type: application/json' -X POST "$U/api/v1/$1" -d "${2:-{\}}"; }
  if m commission_status "{\"commission\":\"$COM\"}" | jqok 'd["ok"]'; then ok 0 "e2e commission $COM already open"
  else m commission_open "{\"commission\":\"$COM\",\"title\":\"Server end-to-end tests (engineering; never research)\",\"text\":\"# Server end-to-end tests\n\nEngineering only: CascadeServer/tests/e2e.sh writes workspaces under this commission as its lead. No research is done or recorded here.\"}" | jqok 'd["ok"]'; ok $? "e2e commission $COM opened"; fi
  api publish '{"workspace":"e2e-unbound-probe","message":"x"}' | jqok '(not d["ok"]) and "commission" in d["error"]'; ok $? "publishing without a commission is refused (informal writes don't need one)"
  api ws_create '{"workspace":"e2e-unbound-probe","commission":"'"$COM"'","participant_id":"critic-99"}' | jqok '(not d["ok"]) and "was not issued" in d["error"]'; ok $? "a write by an unissued participant is refused"
  tid=$(cascade-admin token list | awk '/e2e-commission/ && !/REVOKED/{print $1}' | tail -1); cascade-admin token revoke "$tid" >/dev/null ;;
ws)
  if [ -s $WSF ]; then read -r OA OB < $WSF
    for w in $OA $OB; do api ws_retire "{\"workspace\":\"$w\",$BIND}" >/dev/null; done; rm -f $WSF; echo "retired the kept pair $OA $OB"; fi
  for w in $WA $WB; do
    t0=$(date +%s.%N); api ws_create "{\"workspace\":\"$w\",$BIND,\"purpose\":\"e2e run $n; retired when the run ends\"}" | tee /tmp/e2e-$w.json | jqok 'd["ok"]'
    r=$?; [ $r = 0 ] && MADE="$MADE $w"
    ok $r "fresh workspace $w created in $(python3 -c "print(round($(date +%s.%N)-$t0,1))")s"; show 'd.get("result",d)' 400 < /tmp/e2e-$w.json; done
  # It is on the current build and carries the CascadeLab that main carries now (workspaces start from main).
  api workspace_list "{\"name_prefix\":\"$WA\"}" | jqok 'd["ok"] and [w["ws"] for w in d["result"]["workspaces"]] == ["'"$WA"'"] and d["result"]["workspaces"][0]["current_build"]'
  ok $? "workspace_list name_prefix finds $WA on the current build"
  want=$(api file_read '{"workspace":"'"$WA"'","path":"CascadeLab/VERSION"}' | show 'd["result"]["content"].split()[-1]')
  api lab '{"workspace":"'"$WA"'","args":["--version"]}' > /tmp/e2e-labv.json
  jqok 'd["ok"] and '"$want"' in d["result"]["stdout"]' < /tmp/e2e-labv.json; ok $? "the pair runs the branch's CascadeLab $want" "$(show 'd.get("result",d)' 300 < /tmp/e2e-labv.json)"
  # The investigator listing (#275): a compact page, and a workspace past page one is still found by name.
  api workspace_list > /tmp/e2e-wsl.json
  jqok 'd["ok"] and len(json.dumps(d)) < 15000 and "purpose" not in d["result"]["workspaces"][0]' < /tmp/e2e-wsl.json
  ok $? "workspace_list default page is compact ($(show 'd["result"]["total"]' < /tmp/e2e-wsl.json) workspaces, $(wc -c < /tmp/e2e-wsl.json) chars)"
  last=$(api workspace_list '{"offset":0,"limit":500}' | python3 -I -c "import json,sys;d=json.load(sys.stdin)['result'];l=[w for w in d['workspaces'] if not w.get('retired_at')];print(l[-1]['ws'] if len(l)>50 else '')")
  if [ -n "$last" ]; then
    api workspace_list "{\"name_prefix\":\"$last\"}" | jqok '"'"$last"'" in [w["ws"] for w in d["result"]["workspaces"]]'
    ok $? "resume past page one: name_prefix finds $last"
  else echo "SKIP resume past page one: 50 or fewer live workspaces"; fi ;;
check)
  # A research file with a local import, written fresh (workspaces start from main, which carries no historical
  # commission Lean; historical files are checked at their own commits by inspect_experimental, step decl).
  api file_write '{"workspace":"'"$WA"'",'"$BIND"',"path":"scratch/e2echeck/E2EBase.lean","content":"import Cascade.Family\n\ntheorem e2e_base_le (n : Nat) : n ≤ n + 1 := Nat.le_succ n\n"}' >/dev/null
  api file_write '{"workspace":"'"$WA"'",'"$BIND"',"path":"scratch/e2echeck/E2ETop.lean","content":"import E2EBase\n\ntheorem e2e_top (n : Nat) : n ≤ n + 1 + 1 := Nat.le_trans (e2e_base_le n) (Nat.le_succ _)\n"}' >/dev/null
  t0=$(date +%s); api lean_check "{\"workspace\":\"$WA\",\"files\":[\"scratch/e2echeck/E2ETop.lean\"],\"poll\":false}" > /tmp/e2e-check.json
  jqok 'd["ok"] and d["result"]["report"]["ok"] and [r["module"] for m in d["result"]["report"]["modules"] for r in m["rows"]] == ["E2EBase", "E2ETop"]' < /tmp/e2e-check.json; ok $? "a research file and its local import elaborated in $(( $(date +%s)-t0 ))s"
  show '[(r["entry_point"],r["secs"],[(x.get("module"),x.get("ok"),len(x.get("warnings",[]))) for x in r["rows"]]) for r in d["result"]["report"]["modules"]]' 900 < /tmp/e2e-check.json
  # lean_verify's axiom rule (CE-18): only propext, Classical.choice, Quot.sound. Two declared axioms, one reached through
  # a local import, are both named and get no receipt; the allowed E2ETop verifies and gets one.
  api file_write '{"workspace":"'"$WA"'",'"$BIND"',"path":"scratch/e2echeck/E2EAxHelper.lean","content":"axiom e2eAxA : 1 = 2\n\ntheorem e2e_ax_helper : 1 = 2 := e2eAxA\n"}' >/dev/null
  api file_write '{"workspace":"'"$WA"'",'"$BIND"',"path":"scratch/e2echeck/E2EAxTop.lean","content":"import E2EAxHelper\n\naxiom e2eAxB : 2 = 3\n\ntheorem e2e_ax_top : 1 = 2 ∧ 2 = 3 := ⟨e2e_ax_helper, e2eAxB⟩\n"}' >/dev/null
  api lean_verify "{\"workspace\":\"$WA\",\"files\":[\"scratch/e2echeck/E2EAxTop.lean\",\"scratch/e2echeck/E2ETop.lean\"]}" > /tmp/e2e-verify.json
  jqok '(r := d["result"]["report"]) is not None and not r["ok"] and r["axiom_policy"]["rejected"] == {"scratch/e2echeck/E2EAxTop.lean": ["e2eAxA", "e2eAxB"]} and r["receipts"] == ["RECEIPTS/verify/scratch__e2echeck__E2ETop.json"]' < /tmp/e2e-verify.json
  ok $? "lean_verify names both forbidden axioms (one through an import), refuses that entry point, and verifies the allowed one"
  show '[d["result"]["report"].get("axiom_policy"), d["result"]["report"].get("receipts")]' 600 < /tmp/e2e-verify.json ;;
snippet)
  api lean_snippet '{"workspace":"'"$WA"'","code":"import Cascade.Reference\nexample : 2 + 2 = 4 := rfl\n"}' | jqok 'd["result"]["report"]["ok"]'; ok $? "snippet importing Cascade.Reference accepted"
  api lean_snippet '{"workspace":"'"$WA"'","code":"theorem bad : False := by sorry\n"}' | jqok 'not d["result"]["report"]["ok"]'; ok $? "sorry snippet rejected by admission audit" ;;
probe)
  api file_write "{\"workspace\":\"$WA\",$BIND,\"path\":\"scratch/probe.py\",\"content\":$(python3 -I -c "import json;print(json.dumps(open('$SRC/sandbox_probe.py').read()))")}" >/dev/null
  api python '{"workspace":"'"$WA"'","script":"scratch/probe.py"}' > /tmp/e2e-probe.json
  python3 -I -c "import json;d=json.load(open('/tmp/e2e-probe.json'));p=json.loads(d['result']['stdout'].strip().splitlines()[-1]);print(json.dumps(p['checks'],indent=0));raise SystemExit(1 if p['escapes'] else 0)"; ok $? "sandbox probe: no escapes"
  api file_write "{\"workspace\":\"$WA\",$BIND,\"path\":\"scratch/libs.py\",\"content\":$(python3 -I -c "import json;print(json.dumps(open('$SRC/sandbox_libs.py').read()))")}" >/dev/null
  api python '{"workspace":"'"$WA"'","script":"scratch/libs.py"}' > /tmp/e2e-libs.json
  python3 -I -c "import json;d=json.load(open('/tmp/e2e-libs.json'));v=json.loads(d['result']['stdout'].strip().splitlines()[-1]);print(v);raise SystemExit(0 if set(v['versions'])=={'numpy','sympy','networkx','hypothesis','z3'} and v['shrunk']==[0,0] and v['c5_3'][0]=='sat' and v['c5_2']==['unsat',None] else 1)"; ok $? "python_script sandbox: numpy, sympy, networkx (CE-02 step 8); hypothesis shrinks and z3 solves (CE-18)"
  u=$(python3 -I -c 'import json,sys;print(json.load(open(sys.argv[1]))["user"])' "/srv/cascade/mounts/$WA.json")
  id "$u" >/dev/null; ok $? "workspace pin names an existing OS account"
  for p in /srv/cascade-bank /srv/cascade/state/gateway/tokens.json /etc/cascade/secrets /srv/cascade/workspaces/$WB/repo; do
    sudo -u $u test -r $p 2>/dev/null && { ok 1 "host: $u cannot read $p"; } || ok 0 "host: $u cannot read $p"; done
  sudo -u $u python3 -c "import socket;s=socket.socket(socket.AF_UNIX);s.connect('/run/cascade-bank/bank.sock')" 2>/dev/null && ok 1 "host: $u cannot open bank socket" || ok 0 "host: $u cannot open bank socket"
  low=$(readlink -f /srv/cascade/shared/foundations/$(python3 -I -c "import json;print(json.load(open('/srv/cascade/mounts/$WA.json'))['build_id'])"))/project
  [ ! -e "$low/.probe-write" ] && [ -e /srv/cascade/workspaces/$WA/overlay/upper/.probe-write ]; ok $? "foundation write went to the workspace layer, shared build untouched"
  [ ! -e /srv/cascade/mounts/$WB/foundation/.probe-write ]; ok $? "other workspace does not see it" ;;
beam)
  api beam_tools '{"workspace":"'"$WA"'"}' | tee /tmp/e2e-beamtools.json | jqok 'd["ok"] and len(d["result"]["tools"])>5'; ok $? "Beam MCP started in sandbox; tools listed"
  show '[t["name"] for t in d["result"]["tools"]]' 800 < /tmp/e2e-beamtools.json
  api file_write '{"workspace":"'"$WA"'",'"$BIND"',"path":"scratch/BeamProbe.lean","content":"import Cascade.Reference\n\ntheorem beam_probe (n : Nat) : n + 0 = n := by\n  simp\n"}' >/dev/null
  api beam '{"workspace":"'"$WA"'","tool":"lean_sync","arguments":{"path":"W/scratch/BeamProbe.lean"}}' > /tmp/e2e-beam-sync.json
  jqok 'd["ok"] and not (d["result"]["result"] or {}).get("isError")' < /tmp/e2e-beam-sync.json; ok $? "Beam lean_sync of a workspace file importing Cascade"; show 'd' 700 < /tmp/e2e-beam-sync.json
  v=$(python3 -I -c "import json;d=json.load(open('/tmp/e2e-beam-sync.json'));r=d['result']['result'];sc=r.get('structuredContent') or json.loads(r['content'][0]['text']);print(sc.get('version',0))")
  api beam "{\"workspace\":\"$WA\",\"tool\":\"lean_goals\",\"arguments\":{\"path\":\"W/scratch/BeamProbe.lean\",\"version\":$v,\"line\":3,\"character\":2,\"mode\":\"before\"}}" > /tmp/e2e-beam-goals.json
  jqok 'd["ok"] and not d["result"]["result"].get("isError")' < /tmp/e2e-beam-goals.json; ok $? "Beam lean_goals (version $v)"; show 'd["result"]["result"].get("structuredContent", d)' 700 < /tmp/e2e-beam-goals.json
  # Lake rewrites a .hash it can't read, and the store is read-only: one short Mathlib hash failed Beam's setup-file
  # for `import Mathlib` with EACCES (10 Dec 2026). Every published foundation and shelf entry must read cleanly.
  R=/srv/cascade/shared; hb=0
  for d in $(readlink -f $R/foundations/* | sort -u); do [ -d "$d/project/.lake" ] && { python3 -I -B /opt/cascade/src/CascadeServer/deploy/lake_hashes.py --check "$d/project" > /tmp/e2e-hashes.json || { hb=1; show 'd' 500 < /tmp/e2e-hashes.json; }; }; done
  for d in $R/mathlib/*/packages; do [ -d "$d" ] && { python3 -I -B /opt/cascade/src/CascadeServer/deploy/lake_hashes.py --check "$d" > /tmp/e2e-hashes.json || { hb=1; show 'd' 500 < /tmp/e2e-hashes.json; }; }; done
  ok $hb "every foundation and shelf .hash is one Lake reads (no rewrite in the read-only store)" ;;
lab)
  api lab '{"workspace":"'"$WA"'","args":["--help"]}' | jqok 'd["ok"] and d["result"]["job"]["exit"]==0'; ok $? "CascadeLab runs remotely in the sandbox"
  # Usage (CE-15): a read carrying attribution is recorded with it, and lab_usage reports calls and Lab jobs.
  api search_theorems '{"query":"Nat.add_comm","limit":1,"commission":"'"$COM"'","participant_id":"lead"}' | jqok 'd["ok"]'
  ok $? "a read accepts commission and participant_id"
  api lab_usage '{"days":1}' > /tmp/e2e-usage.json
  jqok 'd["ok"] and d["result"]["calls"]["by_tool"].get("search_theorems",0) >= 1 and d["result"]["calls"]["by_participant"].get("'"$COM"'/lead",0) >= 1 and d["result"]["lab_jobs"]["by_instrument"] and d["result"]["calls"]["by_class"].get("test",0) >= 1' < /tmp/e2e-usage.json
  ok $? "lab_usage: calls recorded and attributed, Lab jobs counted" "$(show 'd.get("result",d)' 400 < /tmp/e2e-usage.json)" ;;
decl)
  api decl_lookup '{"query":"Cascade.Reference","limit":3}' | tee /tmp/e2e-decl.json | jqok 'd["ok"] and d["result"]["results"]'; ok $? "declaration lookup (Cascade)"; show 'd' 400 < /tmp/e2e-decl.json
  api decl_lookup '{"query":"Nat.add_comm","limit":2}' | jqok 'd["ok"] and d["result"]["results"]'; ok $? "declaration lookup (Mathlib/core)"
  pin=exp:8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd
  path=COMMISSIONS/B3-A09/inquiry/LinearRecovery.lean
  name=B3A09.LinearRecovery.pbh_necessary
  for attempt in $(seq 180); do
    api inspect_experimental "{\"workspace\":\"$WA\",\"source\":\"$pin\",\"path\":\"$path\",\"name\":\"$name\"}" > /tmp/e2e-exp-decl.json
    jqok 'd.get("result",{}).get("state") == "running"' < /tmp/e2e-exp-decl.json || break
    sleep 10
  done
  jqok 'd["ok"] and d["result"]["kind"] == "theorem" and d["result"]["name"] == "B3A09.LinearRecovery.pbh_necessary" and d["result"]["state"] == "complete" and d["result"]["modules"][-1]["sha256"] == "731a2ee4750d5a31a31c13afa6ca58957bb02f91c04dda2188666536d3d34b40" and "sorryAx" not in d["result"]["axioms"]' < /tmp/e2e-exp-decl.json
  ok $? "pinned A09 theorem compiled and inspected" "$(show 'd.get("error","")' 1100 < /tmp/e2e-exp-decl.json)" ;;
deps)
  # Proof-level dependencies (decision sheet B1, Dec 2026): known answers on every verified build, then the gateway
  # probe cross-checked against CascadeLab's DeclTrace on the ordinary build. Fixtures: tests/deps_check.py.
  DC="python3 -I $SRC/deps_check.py"
  builds=$(api status | $DC builds)
  for b in $builds; do
    for f in $($DC fixtures); do
      api trace_dependencies "$($DC request $f $b)" > /tmp/e2e-deps-$f.json
      msg=$($DC expect $f < /tmp/e2e-deps-$f.json); ok $? "deps [$b] $($DC label $f)" "$msg"
    done
  done
  # the last build in $builds is the ordinary one, so /tmp/e2e-deps-*.json now hold its answers.
  # The cross-check runs in a fresh workspace: a reused pair keeps the checkout it was created with (on 6 Dec 2026
  # theirs still carried CascadeLab 1.2.2 selecting N-r2, so DeclTrace never answered), and the cross-check must
  # compare against the CascadeLab on main now.
  WD=e2e-deps-$(date +%s)
  api ws_create '{"workspace":"'"$WD"'",'"$BIND"',"purpose":"deps cross-check; retired at the end of the step"}' |
    jqok 'd["ok"]'; ok $? "fresh workspace $WD for the CascadeLab cross-check"; MADE="$MADE $WD"
  api lab '{"workspace":"'"$WD"'","args":["dir","build"],"timeout":1800}' > /tmp/e2e-deps-build.json
  jqok 'd["ok"] and d["result"]["job"]["exit"]==0' < /tmp/e2e-deps-build.json
  ok $? "CascadeLab directory index built in $WD" "$(show 'd.get("result",d).get("stderr_tail",d.get("error",""))' 400 < /tmp/e2e-deps-build.json)"
  for f in $($DC fixtures); do
    la=$($DC lab-args $f); [ "$la" = "[]" ] && continue
    api lab '{"workspace":"'"$WD"'","args":'"$la"'}' > /tmp/e2e-lab-$f.json
    msg=$($DC cross $f /tmp/e2e-deps-$f.json /tmp/e2e-lab-$f.json); ok $? "deps cross-check $f: gateway probe = CascadeLab DeclTrace" "$msg"
  done
  api ws_retire '{"workspace":"'"$WD"'",'"$BIND"'}' > /dev/null; MADE=${MADE/ $WD/}
  # the served reference index (D1, deploy step 55) against the probe, on every verified build
  for b in $builds; do
    for f in $($DC whole); do
      api trace_dependencies "$($DC request-index $f $b)" > /tmp/e2e-idx-$f.json
      api trace_dependencies "$($DC request-probe $f $b)" > /tmp/e2e-prb-$f.json
      msg=$($DC pair $f /tmp/e2e-idx-$f.json /tmp/e2e-prb-$f.json); ok $? "deps [$b] $f: served index = probe" "$msg"
    done
  done
  api search_theorems '{"query":"cntR all any","match":"statement","limit":200}' | jqok 'd["ok"] and d["result"]["index"]["state"] == "served" and any(r["name"] == "Cascade.DescriptionCount.choice_count_interval" for r in d["result"]["results"])'
  ok $? "statement search over the served index"
  # CE-16: shape search (1.0.1 has an exact duplicate in two Examples modules; a later build may differ, so the check
  # asks only for a served, labelled answer that finds the declaration's own group when it has one)
  api search_theorems '{"query":"Cascade.Examples.Supplied.verdictOver_of","match":"shape","limit":20}' | jqok 'd["ok"] and d["result"]["match"] == "shape" and d["result"]["index"]["state"] == "served" and "establishes no equivalence" in d["result"]["note"] and (d["result"]["count"] == 0 or all(r["name"] != "Cascade.Examples.Supplied.verdictOver_of" for r in d["result"]["results"]))'
  ok $? "shape search over the served index, labelled"
  # Structural search (CASCADE-STRUCT-1): a Loogle-style pattern over the build's own statements, and a declaration's
  # structural relations (1.0.1: zoom_exact_via_exchange restates Abstraction.zoom_exact with binders reordered)
  api search_theorems '{"query":"Relation.ReflTransGen ?E ?a ?b","match":"pattern","limit":50}' | jqok 'd["ok"] and d["result"]["match"] == "pattern" and d["result"]["count"] > 0 and any(r["corpus"].startswith("adopted:") for r in d["result"]["results"]) and all(r["corpus"].startswith(("adopted:", "experimental:")) and (r["corpus"].startswith("adopted:") or "self-reported" in r["provenance"]) for r in d["result"]["results"]) and "never a finding" in d["result"]["note"] and "experimental_index" in d["result"]'
  ok $? "structural pattern search over Cascade's own statements (experimental rows labelled)"
  api search_theorems '{"query":"Cascade.Abstraction.zoom_exact","match":"related","limit":50}' | jqok 'd["ok"] and set(d["result"]["counts"]) == {"same_statement","equivalent","generalizations","specializations"} and "unused_binders" in d["result"]'
  ok $? "structural relations of a declaration"
  # The sweep store (CASCADE-SWEEP-1): state="all" lists without marking anything presented
  api sweep_candidates '{"state":"all","limit":3}' | jqok 'd["ok"] and "results" in d["result"] and (d["result"]["run"] is None or (d["result"]["inputs"]["build_id"] and all(c["fingerprint"] and c["members"] for c in d["result"]["results"])))'
  ok $? "sweep candidates listed from the latest deterministic run"
  # CE-16: pairwise unfolding (a declaration against itself: identical structure and definitionally equal; the call
  # long-polls, so it is repeated while running)
  for i in 1 2 3 4 5 6 7 8 9 10; do
    api compare_unfolded '{"a":"Cascade.Assembly.eqRep_iff_difunctional","b":"Cascade.Assembly.eqRep_iff_difunctional","depth":1}' > /tmp/e2e-cmp.json
    jqok 'd["ok"] and d["result"]["state"] == "running"' < /tmp/e2e-cmp.json || break
  done
  jqok 'd["ok"] and d["result"]["state"] == "complete" and d["result"]["same_structure_unfolded"]["same"] and d["result"]["definitionally_equal"] is True and d["result"]["a"]["unfolds"] >= 1 and "establishes nothing" in d["result"]["note"]' < /tmp/e2e-cmp.json
  ok $? "pairwise unfolding: a declaration against itself" "$(show 'd' 400 < /tmp/e2e-cmp.json)"
  # CE-17: Mathlib name lookup is unchanged; pattern search (Loogle) answers `unavailable` with a reason while
  # config/loogle.json disables it or no current index exists, and never an empty match it did not compute. Once
  # enabled: a known positive self-match and a known negative labelled no_match. The positive is List.reverse_reverse:
  # `(?a + ?b = ?b + ?a)` exhausts Loogle's 200000 heartbeats on full Mathlib (deterministic timeout at whnf, ~23 s,
  # L2 measurement 15 Dec 2026), so it answers query_error, not matches.
  api find_related_mathlib_results '{"query":"Finset.card_le_card","limit":5}' | jqok 'd["ok"] and any(r["name"] == "Finset.card_le_card" for r in d["result"]["results"])'
  ok $? "Mathlib name lookup (unchanged)"
  api find_related_mathlib_results '{"pattern":"(List.reverse (List.reverse ?l) = ?l)","limit":5}' > /tmp/e2e-loogle.json
  if jqok 'd["ok"] and d["result"]["state"] == "unavailable"' < /tmp/e2e-loogle.json; then
    jqok 'd["result"]["reason"] and "Mathlib" in d["result"]["corpus"] and d["result"]["covers_cascade"] is False and "results" not in d["result"]' < /tmp/e2e-loogle.json
    ok $? "pattern search unavailable, with its reason and corpus (not an empty match)" "$(show 'd' 400 < /tmp/e2e-loogle.json)"
  else
    for i in 1 2 3 4 5; do
      jqok 'd["ok"] and d["result"]["state"] == "running"' < /tmp/e2e-loogle.json || break
      api find_related_mathlib_results '{"pattern":"(List.reverse (List.reverse ?l) = ?l)","limit":5}' > /tmp/e2e-loogle.json
    done
    jqok 'd["ok"] and d["result"]["outcome"] == "matches" and d["result"]["count"] > 0 and any(r["name"] == "List.reverse_reverse" for r in d["result"]["results"]) and d["result"]["mathlib_rev"] and d["result"]["index"]["mathlib_dep_hash"] and "does not cover Cascade" in d["result"]["note"]' < /tmp/e2e-loogle.json
    ok $? "pattern search: known positive (List.reverse_reverse)" "$(show 'd' 400 < /tmp/e2e-loogle.json)"
    api find_related_mathlib_results '{"pattern":"(?a * ?b = ?b + ?a + 7777)","limit":5}' > /tmp/e2e-loogle2.json
    for i in 1 2 3 4 5; do
      jqok 'd["ok"] and d["result"]["state"] == "running"' < /tmp/e2e-loogle2.json || break
      api find_related_mathlib_results '{"pattern":"(?a * ?b = ?b + ?a + 7777)","limit":5}' > /tmp/e2e-loogle2.json
    done
    jqok 'd["ok"] and d["result"]["outcome"] == "no_match" and d["result"]["count"] == 0' < /tmp/e2e-loogle2.json
    ok $? "pattern search: known negative is no_match, labelled" "$(show 'd' 400 < /tmp/e2e-loogle2.json)"
  fi ;;
bank)
  # Draws consume families. Never against the real bank: the step runs only on a synthetic ledger.
  kind=$(api bank_status | python3 -I -c "import json,sys;print(json.load(sys.stdin)[\"result\"][\"status\"][\"kind\"])")
  if [ "$kind" != synthetic ]; then echo "SKIP bank: the server holds the $kind bank; draws would consume genuine families"; continue; fi
  rid=e2e-bank-$(date +%s)
  api bank_draw "{\"families\":3,$BIND,\"purpose\":\"synthetic service test\",\"request_id\":\"$rid\"}" > /tmp/e2e-bank1.json
  jqok 'd["ok"] and d["result"]["packet"]["packet"]=="CASCADELAB-READER-PACKET-1"' < /tmp/e2e-bank1.json; ok $? "bank draw returns reader packet"
  show 'd["result"]["provenance"]' 500 < /tmp/e2e-bank1.json
  api bank_draw "{\"families\":3,$BIND,\"purpose\":\"synthetic service test\",\"request_id\":\"$rid\"}" | jqok 'd["result"]["replayed"]'; ok $? "retry with same request id replays (no second draw)"
  api bank_draw "{\"families\":2,$BIND,\"purpose\":\"changed\",\"request_id\":\"$rid\"}" | jqok 'not d["ok"]'; ok $? "same id with different parameters refused"
  for i in 1 2 3; do api bank_draw "{\"families\":2,$BIND,\"purpose\":\"concurrent\",\"request_id\":\"$rid-c$i\"}" > /tmp/e2e-bankc$i.json & done; wait
  python3 -I - <<'EOF'; ok $? "concurrent draws: distinct families, chain verifies"
import json,subprocess,sys
sys.path.insert(0,'/opt/cascade/bank-lab')
out=subprocess.run(['sudo','-u','cascade-bank','python3','-I','-c','import sys,json;sys.path.insert(0,"/opt/cascade/bank-lab");from cascadelab.bank import workflow as W;L=W._ledger("/srv/cascade-bank/wd");s=W.state(L);print(json.dumps({"fam":{b:[x["family"] for x in e["selected"]] for b,e in s["selections"].items()},"ok":W.verify_chain(L)["ok"]}))'],capture_output=True,text=True).stdout
d=json.loads(out); allf=[f for v in d["fam"].values() for f in v]; print(len(d["fam"]),"batches",len(allf),"families")
sys.exit(0 if d["ok"] and len(allf)==len(set(allf)) else 1)
EOF
  systemctl restart cascade-bank; sleep 2
  api bank_draw "{\"families\":3,$BIND,\"purpose\":\"synthetic service test\",\"request_id\":\"$rid\"}" | jqok 'd["result"]["replayed"]'; ok $? "after bank restart, request replays from durable record" ;;
research)
  M=$(cascade-admin token create e2e-memory memory | grep '^cgw_')
  MH=$(hf m "$M"); m() { curl -sS -m 300 -H @"$MH" -H 'Content-Type: application/json' -X POST "$U/api/v1/$1" -d "${2:-{\}}"; }
  c=$(curl -s -o /dev/null -w '%{http_code}' -H @"$TH" -H 'Content-Type: application/json' -X POST $U/api/v1/research_status -d '{}'); [ "$c" = 403 ]; ok $? "research,bank token → memory 403 ($c)"
  m research_status | jqok 'd["ok"] and d["result"]["valid"]'; ok $? "memory status: record set valid"
  m research_schema | jqok 'd["ok"] and len(d["result"]["kinds"]) == 8'; ok $? "memory schema: eight kinds"
  m research_on '{"concept":"bearer"}' | jqok 'd["ok"] and d["result"]["depth"] == "orient" and len(json.dumps(d)) < 12000'; ok $? "memory orientation is compact"
  m research_on '{"concept":"bearer","depth":"dossier"}' | jqok 'd["ok"] and d["result"]["records"] and "claim" in d["result"]["records"][0]'; ok $? "memory dossier carries the claims' own text"
  # Maintained treatments (#444): the gateway reads the card index of the checked-out commit and adds `maintained` to
  # the cards it lists, and to no other. The index follows every deploy; the code that reads it needs step 60.
  cj=/opt/cascade/src/CascadeMemory/subjects/cards.json
  mc=$(python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); c=d["cards"] if d.get("format") == "MEMORY-CARDS-1" else {}; print("sh79jsfg" if "sh79jsfg" in c else min(c, default=""))' $cj 2>/dev/null)
  if [ -z "$mc" ]; then echo "SKIP maintained treatments: the deployed commit has no card index ($cj)"
  else
    hc=$(git -C /opt/cascade/src rev-parse HEAD)
    m research_get '{"id":"'"$mc"'"}' | jqok 'd["ok"] and d["result"]["record"]["id"] == "'"$mc"'" and d["result"]["maintained"]["treated"][0]["disposition"] in ("incorporated", "partly", "referenced", "outside") and d["result"]["maintained"]["index_commit"] == "'"$hc"'"'; ok $? "a card the deployed index lists ($mc) carries its maintained treatment, read at the deployed commit"
    m research_on '{"concept":"matching"}' | jqok 'd["ok"] and (lambda idx, shown, got: set(got) <= shown & set(idx) and len(got) == min(len(shown & set(idx)), 40) and all(isinstance(v, str) and v for v in got.values()))(json.load(open("'$cj'"))["cards"], {l.split(" ", 1)[0] for g in d["result"]["records"].values() for l in g}, d["result"].get("maintained", {}).get("cards", {}))'; ok $? "memory orientation names exactly the shown cards the index lists"
    uc=$(m research_on '{"concept":"bearer"}' | python3 -I -c 'import json,sys; idx=json.load(open(sys.argv[1]))["cards"]; d=json.load(sys.stdin)["result"]["records"]; print(next((l.split(" ", 1)[0] for g in d.values() for l in g if l.split(" ", 1)[0] not in idx), ""))' $cj)
    if [ -z "$uc" ]; then echo "SKIP unlisted card: the index lists every card shown for \"bearer\""
    else m research_get '{"id":"'"$uc"'"}' | jqok 'd["ok"] and d["result"]["record"]["id"] == "'"$uc"'" and "maintained" not in d["result"]'; ok $? "a card the index does not list ($uc) has no maintained field"
    fi
  fi
  m research_view '{"name":"cross-version"}' | jqok 'd["ok"] and d["result"]["markdown"].startswith("<!--")'; ok $? "memory view"
  # Working editions (CE-23, step 71): each listed edition answers as itself, on its own branch, and a read routed
  # there says so; production's head does not move for it.
  for ed in $(sed -e 's/#.*//' -e 's/[[:space:]]//g' /opt/cascade/src/CascadeServer/deploy/files/editions.txt | grep -v '^$'); do
    curl -sS -m 60 --unix-socket /run/cascade-research-edition-$ed/research.sock http://r/status | jqok 'd["edition"] == "'"$ed"'" and d["branch"] == "consolidation/'"$ed"'" and d["valid"]'; ok $? "edition $ed: its own service and branch"
    m research_on '{"concept":"bearer","store":"edition:'"$ed"'"}' | jqok 'd["ok"] and d["result"]["store"] == "edition:'"$ed"'"'; ok $? "edition $ed: a read with store=edition reaches it"
  done
  before=$(m research_status | show 'd["result"]["head"]')
  arch=archive:sha256:023f045e45a3603fd3925efcbc02cd70dac1260d7e9bbb3f71edf159da025e91
  api source_read "{\"source\":\"$arch\",\"path\":\"NATIVE/LEAN/BookI.lean\",\"start_line\":1,\"end_line\":1}" | jqok 'd["ok"] and d["result"]["from_line"] == 1 and len(d["result"]["sha256"]) == 64'; ok $? "original N archive member resolved by ZIP digest"
  api source_list '{"source":"exp:5014b89873ac318c8bf742b2ca197a08e144002b","path":"COMMISSIONS/RR-13"}' | jqok 'd["ok"] and any(f.endswith(".lean") for f in d["result"]["files"])'; ok $? "recovery commission Lean readable at its cited commit (#261)"
  api source_list '{"source":"exp:f6da3dd323dff2b504491dcc5e48600a1552594c","path":"Research"}' | jqok 'd["ok"] and any(f.startswith("Research/RR13/") for f in d["result"]["files"])'; ok $? "formalizer Research/ Lean readable at its cited commit (#261)"
  m research_record_batch '{"records":[{"kind":"note","title":"Archive fixture","claim":"Under the original definitions only, a synthetic preview.","version":"'"$arch"'","version_source":{"locator":"VERSIONS.json/foundations/N","member":"NATIVE/LEAN/BookI.lean"}}]}' | jqok 'd["ok"] and d["result"]["dry_run"] and "nearby_records" in d["result"] and d["result"]["items"][0]["outcome"] != "refused"'; ok $? "archive version with its version_source, and overlap preview, reach the live memory"
  m research_record_batch '{"records":[{"kind":"note","title":"Provenance probe","claim":"never stored","origin":"e2e"}]}' | jqok 'd["ok"] and d["result"]["items"][0]["outcome"] == "refused" and "unknown fields" in d["result"]["items"][0]["reason"] and "origin" in d["result"]["items"][0]["reason"]'; ok $? "a card with provenance is refused (Git keeps who wrote what)"
  m research_status | jqok 'd["result"]["service_matches_deployment"]'; ok $? "research service runs the deployed code"
  m research_search '{"source_commission":"B99-A999","limit":1}' | jqok 'd["result"]["count"] == 0'; ok $? "commission provenance filter reaches research service"
  m research_search '{"decl":"Cascade.Support.shrink_isSupport","limit":3}' | jqok 'd["ok"] and "counts" in d["result"] and all(x["match"] in ("exact","same_short_name","mention") for x in d["result"]["results"])'; ok $? "declaration lookup separates exact citations from short names and mentions"
  m research_log '{"commission":"'"$COM"'"}' | jqok 'd["ok"] and isinstance(d["result"]["events"], list)'; ok $? "commission write log read from trailers"
  m research_between '{"a":"bearer","b":"grain"}' | jqok 'd["ok"] and d["result"]["schema"] == "cascade.structure/1" and set(d["result"]["views"]) == {"all","specific"} and all(i < len(d["result"]["arcs"]) for w in d["result"]["views"]["all"]["witnesses"]["paths"] for st in w["steps"] for i in st)'; ok $? "structural search: between two subjects, both views, steps index arcs"
  sh=$(m research_between '{"a":"bearer","b":"grain"}' | show 'd["result"]["head"]' | tr -d '"')
  m research_between '{"a":"bearer","b":"grain","at":"'"$sh"'"}' | jqok 'd["ok"] and d["result"]["head"] == "'"$sh"'"'; ok $? "structural search pinned to a memory head"
  m research_partners '{"seed":"bearer","partners":3}' | jqok 'd["ok"] and d["result"]["mode"] == "partners" and len(d["result"]["views"]["all"]["partners"]) <= 3'; ok $? "structural search: unlinked partners of a subject"
  m research_changes '{"focus":"bearer","since":"2026-12-08"}' | jqok 'd["ok"] and d["result"]["schema"] == "cascade.changes/1" and isinstance(d["result"]["events"], list) and isinstance(d["result"]["history_limits"], list)'; ok $? "recorded changes of an area, with history limits"
  m research_view '{"name":"unlinked"}' | jqok 'd["ok"] and d["result"]["result"]["mode"] == "unlinked" and d["result"]["markdown"].startswith("# unlinked")'; ok $? "discovery: cards with no relation, with dossiers"
  api source_read '{"source":"exp:698ba9569117","path":"RESEARCH/records/R-20261201-directness-at-grain.md","end_line":5}' | jqok 'd["ok"] and d["result"]["from_line"] == 1 and "698ba9569117" in d["result"]["url"]'; ok $? "an unlinked card's earlier-register origin reads by its abbreviated commit"
  m research_view '{"name":"outrun"}' | jqok 'd["ok"] and d["result"]["result"]["mode"] == "outrun" and all("refiners" in e for e in d["result"]["result"]["entries"])'; ok $? "discovery: accounts later cards refine, by section"
  m research_between '{"a":"bearer","b":"grain"}' | jqok 'd["ok"] and d["result"]["query"]["release"] == d["result"]["active_release"] and len(d["result"]["query"]["at"]) == 40'; ok $? "structural search records the memory commit and release it read"
  m research_log '{"commission":"'"$COM"'"}' | jqok 'd["ok"] and isinstance(d["result"]["records_created"], list)'; ok $? "write log lists created records (batches included)"
  # The card atlas: the current memory's edition (built here if new, so the bookmark opens at once), the page's
  # source, and that it is open (no invitation). Editions are also read from the research socket directly.
  RS=/run/cascade-research/research.sock
  curl -sS -m 600 -D /tmp/e2e-atlas.hdr --unix-socket $RS -X POST http://r/atlas/edition -d '{}' | jqok 'd["schema"] == "cascade.atlas-edition/1" and d["counts"]["cards"] == len(d["cards"]) and all("x" in c and "n" in c for c in d["cards"])'; ok $? "atlas: the current memory's edition, every card placed"
  # the edition just built, by the commit it was built for (live research writes can move the head in between)
  AC=$(tr -d '\r' < /tmp/e2e-atlas.hdr | sed -n 's/^[Xx]-[Aa]tlas-[Cc]ommit: *//p')
  curl -sS -m 60 --unix-socket $RS -X POST http://r/atlas/editions -d '{}' | AC="$AC" python3 -I -c "import json,os,sys;d=json.load(sys.stdin);c=os.environ['AC'];sys.exit(0 if c and any(e['commit'] == c for e in d['editions']) else 1)"; ok $? "atlas: the edition is kept under its memory commit" "built for ${AC:-no X-Atlas-Commit header}"
  m atlas_info | jqok 'd["ok"] and d["result"]["source"]["page"] == "Atlas/app/index.html" and d["result"]["source"]["commit"]'; ok $? "atlas: page source on the atlas branch is reachable"
  LH=$(sed -n 's/^CASCADE_LESSONS_HOSTNAME=//p' /etc/cascade/server.env 2>/dev/null | tr -d '"'"'"' ')
  if [ -n "$LH" ]; then
    # Open site (Owner, 9 Dec 2026): no invitation needed.
    # Fetch whole, then test: with pipefail, `curl | grep -q` fails once the page outgrows a pipe buffer (grep exits
    # at the first match and curl dies writing the rest). Match the config the server injects, not the page's comment.
    curl -sS -m 60 -o /tmp/e2e-atlas.html -H "Host: $LH" $U/atlas/ && grep -q '<script id="atlas-config" type="application/json">' /tmp/e2e-atlas.html; ok $? "atlas: open, the page from the atlas branch"
    curl -s -H "Host: $LH" $U/atlas/data/latest | jqok 'd["schema"] == "cascade.atlas-edition/1"'; ok $? "atlas: open, the latest edition"
    curl -fsS -m 90 -H "Host: $LH" "$U/atlas/data/$AC/citations.json" | AC="$AC" python3 -I -c 'import json,os,sys; d=json.load(sys.stdin); sys.exit(0 if d["schema"]=="cascade.atlas-citations/1" and d["commit"]==os.environ["AC"] and d["cards"] else 1)'; ok $? "atlas: one complete citation index at the saved edition"
    c=$(curl -s -o /dev/null -w '%{http_code}' -H "Host: $LH" "$U/_lesson/state?lesson=books-i-ii&version=x"); [ "$c" = 200 ]; ok $? "lessons: a visitor without an invitation reads ($c)"
  fi
  m research_record_batch '{"dry_run":true,"records":[{"kind":"note","title":"Read-back","claim":"A.\n\n## Open\nB."}]}' | jqok 'd["result"]["items"][0]["preview"]["sections"] == ["claim","Open"]'; ok $? "preview includes all body sections"
  m research_record_batch '{"dry_run":true,"records":[],"body":"misplaced"}' | jqok 'not d["ok"] and "unknown fields" in d["error"]'; ok $? "extra card fields refused before dispatch"
  m research_record_batch '{"dry_run":true,"records":[{"kind":"note","title":"Batch preview","claim":"Synthetic preview"}]}' | jqok 'd["result"]["dry_run"] and not d["result"]["committed"] and len(d["result"]["ids"]) == 1'; ok $? "batch preview through the gateway"
  m research_record_batch '{"dry_run":true,"records":[{"kind":"note","title":"Key preview","claim":"Synthetic preview","request_id":"e2e-key-preview"}]}' | jqok '__import__("re").fullmatch(r"[a-hjkmnp-tv-z][2-9a-hjkmnp-tv-z]{7}", d["result"]["ids"][0]) and sum(c.isdigit() for c in d["result"]["ids"][0]) >= 2'; ok $? "a new card gets a key issued by the service (CE-09)"
  m research_record_batch '{"dry_run":true,"records":[{"kind":"note","title":"Dated","claim":"x","date":"2026-12-09"}]}' | jqok 'd["result"]["items"][0]["outcome"] == "refused"'; ok $? "a card naming its own date is refused"
  m research_rekey '{'"$BIND"'}' | jqok 'd["ok"] and d["result"]["dry_run"] and not d["result"]["exceptions"]'; ok $? "the rekey migration's dry run reaches the live memory, without exceptions"
  m research_validate | jqok 'd["ok"] and d["result"]["valid"]'; ok $? "research_validate: the live record set is valid"
  # Recording is informal since #117 (Owner, 4 Dec); a review still belongs to a commission. The gateway refuses it
  # first: commission and participant_id are required parameters ("bad arguments: ... missing ... 'commission'").
  m research_review '{"id":"e2e-no-such-record","verdict":"stands","text":"e2e refusal probe"}' | jqok '(not d["ok"]) and "commission" in d["error"]'; ok $? "review without a commission refused"
  m research_record '{"kind":"finding","grade":"formal","title":"e2e refusal probe","claim":"never stored",'"$BIND"'}' | jqok '(not d["ok"]) and "formal requires lean" in d["error"]'; ok $? "invalid record refused (formal without Lean)"
  # Live research writes during the run move the head (10 Dec: research_settle/revise mid-run), so the head check
  # alone races real writers: pass if the head is unchanged, or if no record of the refused probe exists.
  after=$(m research_status | show 'd["result"]["head"]')
  { [ "$after" = "$before" ] || m research_search '{"query":"e2e refusal probe"}' | jqok 'not any(r.get("title") == "e2e refusal probe" for r in d["result"]["results"])'; }
  ok $? "refused write left the memory unchanged (head $before -> $after)"
  tid=$(cascade-admin token list | awk '/e2e-memory/ && !/REVOKED/{print $1}' | tail -1); cascade-admin token revoke "$tid" >/dev/null ;;
concurrency)
  t0=$(date +%s)
  api lean_snippet '{"workspace":"'"$WA"'","code":"import Mathlib\nexample : (2:ℝ) + 2 = 4 := by norm_num\n"}' > /tmp/e2e-ca.json &
  api lean_snippet '{"workspace":"'"$WB"'","code":"import Cascade.Reference\nimport Mathlib\nexample : (3:ℕ) * 3 = 9 := by norm_num\n"}' > /tmp/e2e-cb.json &
  (for i in $(seq 1 30); do free -m | awk '/Mem/{print $3}'; sleep 2; done) > /tmp/e2e-mem.txt & m=$!
  wait %1 %2; kill $m 2>/dev/null
  jqok 'd["result"]["report"]["ok"]' < /tmp/e2e-ca.json && jqok 'd["result"]["report"]["ok"]' < /tmp/e2e-cb.json; ok $? "two workspaces elaborate Mathlib-importing modules concurrently in $(( $(date +%s)-t0 ))s (peak used MB $(sort -n /tmp/e2e-mem.txt | tail -1))" ;;
release)
  # a release workspace (item 0b): a Cascade checkout pinned to a shelf entry; never built or published here
  WR=e2e-release-probe-aa-$(date +%s); RB=candidate/e2e-probe-never-pushed
  api release_workspace_create '{"workspace":"'"$WR"'","branch":"'"$RB"'","purpose":"e2e release probe"}' > /tmp/e2e-rel.json
  jqok 'd["ok"]' < /tmp/e2e-rel.json && MADE="$MADE $WR"
  jqok 'd["ok"] and d["result"]["kind"] == "release" and d["result"]["ready"] and d["result"]["pins"]["shelf"].startswith("lean")' < /tmp/e2e-rel.json; ok $? "release workspace: Cascade checkout pinned to the Mathlib shelf" "$(show 'd' 300 < /tmp/e2e-rel.json)"
  api lake '{"workspace":"'"$WR"'","args":["env","lean","--version"]}' | jqok 'd["ok"] and "Lean (version" in d["result"]["stdout"]'; ok $? "release workspace: its toolchain runs in the sandbox"
  api publish '{"workspace":"'"$WR"'","message":"x",'"$BIND"'}' | jqok '(not d["ok"]) and "release_publish" in d["error"]'; ok $? "release workspace: research publishing refused"
  api ws_retire "{\"workspace\":\"$WR\",$BIND}" >/dev/null; MADE=${MADE/ $WR/}
  # a Mode B probe (D2): the same release-shaped checkout on a local probe/* branch; never published
  WP=e2e-mode-b-probe-$(date +%s); MADE="$MADE $WP"
  api release_workspace_create '{"workspace":"'"$WP"'","branch":"probe/e2e","probe":true,"purpose":"e2e Mode B probe",'"$BIND"'}' > /tmp/e2e-rprobe.json
  jqok 'd["ok"] and d["result"]["probe"] and d["result"]["publishable"] is False and d["result"]["ready"]' < /tmp/e2e-rprobe.json
  ok $? "probe workspace: release-shaped, pinned, marked unpublishable" "$(show 'd' 300 < /tmp/e2e-rprobe.json)"
  jqok '(lambda r: r["base"].startswith("tag:v") and len(r["base_commit"]) == 40 and r["commission"] == "'"$COM"'" and r["retire_after_idle_days"] == 14)(d["result"])' < /tmp/e2e-rprobe.json
  ok $? "probe workspace: starts at the adopted release's tag, records its commission, retires after 14 idle days" "$(show 'd' 300 < /tmp/e2e-rprobe.json)"
  api release_publish '{"workspace":"'"$WP"'","message":"must never push"}' | jqok '(not d["ok"]) and "probe" in d["error"]'
  ok $? "probe workspace: release_publish refuses it (before any permission check)"
  api ws_retire "{\"workspace\":\"$WP\",$BIND}" >/dev/null; MADE=${MADE/ $WP/} ;;
queue)
  # CE-16: pollable checks (REST lean_check stays synchronous unless poll=true) are accepted with a check_id and wait their turn instead of being refused; repeating a
  # call never starts a second job; the gateway publishes what is running and queued.
  mkdir -p /tmp/e2e-q; qok=0
  for i in 1 2 3 4 5 6; do
    api file_write "{\"workspace\":\"$WA\",\"path\":\"scratch/e2eq/Q$i.lean\",\"content\":\"theorem e2eq$i : $i + $i = 2 * $i := by omega\\n\",$BIND}" >/dev/null
    api lean_check "{\"workspace\":\"$WA\",\"files\":[\"scratch/e2eq/Q$i.lean\"],\"poll\":true}" > /tmp/e2e-q/$i.json &
  done
  wait
  for i in 1 2 3 4 5 6; do
    for n in $(seq 1 20); do
      jqok 'd["result"]["state"] == "complete"' < /tmp/e2e-q/$i.json && break
      cid=$(python3 -I -c 'import json,sys;print(json.load(sys.stdin)["result"]["check_id"])' < /tmp/e2e-q/$i.json 2>/dev/null) || break
      api lean_check "{\"workspace\":\"$WA\",\"files\":[\"scratch/e2eq/Q$i.lean\"],\"poll\":true,\"check_id\":\"$cid\"}" > /tmp/e2e-q/$i.json
    done
    jqok 'd["ok"] and d["result"]["state"] == "complete" and d["result"]["report"]["ok"] and d["result"]["check_id"]' < /tmp/e2e-q/$i.json || qok=1
  done
  ok $qok "six concurrent pollable checks in one workspace (more than the slots): all accepted and complete, none refused" "$(show 'd' 300 < /tmp/e2e-q/1.json)"
  python3 -I -c 'import json;d=json.load(open("/srv/cascade/state/gateway/jobs-active.json"));assert {"slots","running","queued","jobs"}<=set(d)'
  ok $? "the gateway publishes its running and queued jobs (jobs-active.json)" ;;
cleanup)
  # The pair is retired when the run ends in any case (finish); this step only does it now.
  for w in $MADE; do api ws_retire "{\"workspace\":\"$w\",$BIND}" >/dev/null; echo "retired $w"; done; MADE="" ;;
esac; done
echo "== $pass passed, $fail failed"
[ "$fail" -eq 0 ]          # the exit status says whether anything failed (it was always 0)
