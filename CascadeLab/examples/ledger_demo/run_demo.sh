#!/usr/bin/env bash
# SYNTHETIC end-to-end demonstration of the CL-03 ledger workflow (synthetic cases only; NOT the real ledger).
# usage: examples/ledger_demo/run_demo.sh OUT_DIR       (from the Lab root; ~20 s; no Lean, no network)
set -euo pipefail
O="$(mkdir -p "$1" && cd "$1" && pwd)"; L="python3 -I -B bin/cascadelab"
say() { printf '\n### %s\n' "$*"; }
fams() { python3 -I -c "import json,sys; r=json.load(sys.stdin); print(r['exit'], [x['family'] for x in json.loads(r['stdout'])['result']['selected']] if r['exit']==0 else r['stderr'])"; }
pr() {  # pr FILE ID BATCH ROLE PARTICIPANT SEED [REPAIR_OF]
  python3 -I - "$@" <<'PY'
import json, sys
f, pid, batch, role, part, seed = sys.argv[1:7]
p = {"prereg_id": pid, "claim": "SYNTHETIC claim", "scope": "synthetic", "candidate_sha256": "c" * 64,
     "counterexample_criterion": "synthetic", "kind": "evaluation", "batch_id": batch, "seed": seed,
     "commission": "CL03-DEMO", "role": role, "participant_id": part, "purpose": "synthetic demonstration",
     "rule": json.load(open(sys.argv[8])) if len(sys.argv) > 8 and sys.argv[8].endswith(".json") else None}
if len(sys.argv) > 7 and sys.argv[7] not in ("", "-"):
    p["repair_of"] = sys.argv[7]; p["regressions"] = ["(the case that prompted the repair)"]
json.dump(p, open(f, "w"))
PY
}
say "1. authoritative ledger (SYNTHETIC) and a metadata-only stratified rule"
$L bank init-synthetic "$O/main" --cases 80 | tail -2
$L bank rule "$O/main" --families 3 --seed demo > "$O/rule.json"; python3 -I -c "import json;d=json.load(open('$O/rule.json'));d.pop('lab_rule_template');json.dump(d,open('$O/rule.json','w'))"
say "2. lead and critic each register and draw their OWN families (central coordination)"
pr "$O/lead.json" LEAD B-LEAD lead lead-1 s-lead - "$O/rule.json";      $L bank prereg "$O/main" "$O/lead.json" >/dev/null
pr "$O/crit.json" CRIT B-CRIT critic critic-1 s-crit - "$O/rule.json";  $L bank prereg "$O/main" "$O/crit.json" >/dev/null
echo -n "lead:   "; $L bank select "$O/main" LEAD | fams
echo -n "critic: "; $L bank select "$O/main" CRIT | fams
say "3. blinded reader: packet with originals + neutral questions only; reading frozen before formalization"
$L bank open-batch "$O/main" B-LEAD --participant lead-1 >/dev/null
echo '{"questions": ["What does the record establish, rule out, or leave open?"]}' > "$O/q.json"
$L bank reader-packet "$O/main" B-LEAD --questions "$O/q.json" --participant reader-1 --out "$O/packets" >/dev/null
python3 -I -c "import json;p=json.load(open('$O/packets/reader_packet_B-LEAD_reader-1.json'));print('packet record keys:',sorted(p['records'][0]))"
echo "reading" > "$O/reading.md"; echo "-- encoding" > "$O/enc.lean"
$L bank record "$O/main" B-LEAD --kind reading --participant reader-1 --file "$O/reading.md" >/dev/null
$L bank record "$O/main" B-LEAD --kind formalization --participant lead-1 --file "$O/enc.lean" >/dev/null
say "4. repair: original case kept as regression; fresh, distinct families"
pr "$O/rep.json" REPAIR B-REPAIR lead lead-1 s-rep LEAD "$O/rule.json"; $L bank prereg "$O/main" "$O/rep.json" >/dev/null
echo -n "repair: "; $L bank select "$O/main" REPAIR | fams
say "5. isolated reviewer and investigator branches; planted collision (same rule and seed in isolation)"
$L bank export "$O/main" "$O/base.json" >/dev/null
$L bank branch "$O/base.json" "$O/rev" --branch reviewer-1 >/dev/null
$L bank branch "$O/base.json" "$O/inv" --branch investigator-2 >/dev/null
pr "$O/r.json" REV B-REV reviewer rev-1 same - "$O/rule.json";     $L bank prereg "$O/rev" "$O/r.json" >/dev/null; $L bank select "$O/rev" REV >/dev/null
pr "$O/i.json" INV B-INV investigator inv-2 same - "$O/rule.json"; $L bank prereg "$O/inv" "$O/i.json" >/dev/null; $L bank select "$O/inv" INV >/dev/null
$L bank open-batch "$O/rev" B-REV >/dev/null
$L bank export "$O/rev" "$O/rev.json" >/dev/null; $L bank export "$O/inv" "$O/inv.json" >/dev/null
rec() { python3 -I -c "import json,sys; r=json.load(sys.stdin); print(r['status'], [(c['kind'], c.get('family')) for c in r.get('conflicts',[])], '|', r.get('mutual_exclusion',''))"; }
echo -n "reviewer branch:     "; $L bank reconcile "$O/main" "$O/rev.json" | rec
echo -n "investigator branch: "; $L bank reconcile "$O/main" "$O/inv.json" | rec
say "6. handoff + relocation: identical history, continues elsewhere"
$L bank export "$O/main" "$O/handoff.json" --handoff >/dev/null
H=$(python3 -I -c "import json;print(json.load(open('$O/handoff.json'))['head'])")
$L bank restore "$O/handoff.json" "$O/relocated/main" --trust "$H" >/dev/null
python3 -I -c "
import json; a=json.load(open('$O/main/LEDGER.json'))['events']; b=json.load(open('$O/relocated/main/LEDGER.json'))['events']
print('identical history through the checkpoint:', b[:len(a)]==a, '| new events:', [e['event'] for e in b[len(a):]])"
$L bank prereg "$O/main" "$O/i.json" >/dev/null 2>&1 && echo "UNEXPECTED: old copy writable" || echo "old copy refuses mutation (handed off)"
say "7. status of the relocated authoritative ledger (SYNTHETIC)"
$L bank status "$O/relocated/main" | python3 -I -c "
import json,sys; d=json.load(sys.stdin); print(d['NOTICE']); print('ok', d['ok'], '|', d['authority'], '| excluded', d['excluded_families'])
for b in d['batches']: print(' ', b['batch'], b.get('role'), b.get('participant_id'), b['families'], 'conflicts:', len(b.get('independence_conflicts') or []), '|', b.get('record_first',''))"
