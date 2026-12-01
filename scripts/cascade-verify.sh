#!/usr/bin/env bash
# One verification entry point, used by GitHub Actions AND runnable in any session (same commands, same output).
#   scripts/cascade-verify.sh routine   cached integration: verified runtime artifacts → provision (no compile) →
#                                       Lab selftest --lean → directory build/check → post-run N integrity
#   scripts/cascade-verify.sh release   independent canonical check: N recompiled from source (`provision --fresh`,
#                                       Mathlib from its official cache) → kernel replay of every N module
#                                       (leanchecker) → N's README checks incl. negative controls → Lab selftest →
#                                       directory → post-run N integrity
# Runtime source: $CASCADE_BUNDLE (a verified local bundle dir), else this repo's private release
# (scripts/fetch-runtime.sh); release tier uses official upstream sources ONLY through CascadeRuntime's pinned,
# identity-checked `--network` path.  Writes $CASCADELAB_WORK/VERIFY_REPORT.json; exit 0 only if every step passed.
set -uo pipefail
tier="${1:-routine}"
here="$(cd "$(dirname "$0")/.." && pwd)"; . "$here/scripts/env.sh"
# CASCADELAB_WORK / CASCADE_RUNTIME_HOME come from scripts/env.sh ($CASCADE_HOME, default ~/.cascade)
export PYTHONDONTWRITEBYTECODE=1                     # plus -I -B on every Python call; N tools get an empty pycache prefix
mkdir -p "$CASCADELAB_WORK"
LAB="$here/CascadeLab"; RT="$here/CascadeRuntime/bin/cascade-runtime"; CL="python3 -I -B $LAB/bin/cascadelab"
REPORT="$CASCADELAB_WORK/VERIFY_REPORT.jsonl"; : > "$REPORT"; fail=0
finish() {  # always leave VERIFY_REPORT.json, also after an early refusal
  local rc=$? okrc=False
  [ "$rc" -eq 0 ] && okrc=True
  python3 -I -B - "$REPORT" "$tier" "$rc" "$okrc" "$here/VERSIONS.json" "$CASCADELAB_WORK/VERIFY_REPORT.json" <<'PY' || true
import json, sys
rep, tier, rc, okrc, ver, out = sys.argv[1:7]
rows = [json.loads(x) for x in open(rep) if x.strip()]
d = {"tier": tier, "ok": okrc == "True" and all(r["exit"] == 0 for r in rows), "exit": int(rc), "steps": rows,
     "source_archive_sha256": json.load(open(ver))["source"]["archive_sha256"],
     "meaning": "routine = cached restoration (N proofs NOT re-checked); release = N recompiled + kernel replay; "
                "Mathlib always from its official/pinned cache"}
json.dump(d, open(out, "w"), indent=1); print(json.dumps(d)[:2000])
PY
}
trap finish EXIT
step() {  # step NAME CMD...   (records exit and seconds; output kept in $CASCADELAB_WORK/logs/NAME.log)
  local name="$1"; shift; mkdir -p "$CASCADELAB_WORK/logs"; local t0; t0=$(date +%s)
  echo "::group::$name"; "$@" > "$CASCADELAB_WORK/logs/$name.log" 2>&1; local rc=$?; tail -25 "$CASCADELAB_WORK/logs/$name.log"; echo "::endgroup::"
  printf '{"step":"%s","exit":%d,"secs":%d}\n' "$name" "$rc" "$(( $(date +%s) - t0 ))" | tee -a "$REPORT"
  [ $rc -eq 0 ] || fail=1; return $rc
}
src_ok() { python3 -I -B - "$here" <<'PY'
import hashlib, json, pathlib, sys
r = pathlib.Path(sys.argv[1]); v = json.load(open(r / "VERSIONS.json")); s = v["source"]
z = r / s["archive"]; got = hashlib.sha256(z.read_bytes()).hexdigest()
lab = r / "CascadeLab" / "INPUTS" / pathlib.Path(s["archive"]).name
print(json.dumps({"archive": s["archive"], "sha256": got, "expected": s["archive_sha256"],
                  "lab_input_identical": lab.read_bytes() == z.read_bytes()}))
sys.exit(0 if got == s["archive_sha256"] and lab.read_bytes() == z.read_bytes() else 1)
PY
}
step source_identity src_ok || { echo "source identity failed: stopping"; exit 1; }
step lab_manifest $CL verify-lab
if [ "$tier" = release ]; then
  step extract_and_verify_n $CL setup
  step provision_fresh "$RT" --network provision --fresh --project "$CASCADELAB_WORK/N/NATIVE/LEAN"
  mods="$(python3 -I -B -c "
import tomllib,os,sys; L=sys.argv[1]; d=tomllib.load(open(L+'/META/modules.toml','rb'))
print(','.join(m for m in d if os.path.exists(L+'/.lake/build/lib/lean/'+m.replace('.','/')+'.olean')))" "$CASCADELAB_WORK/N/NATIVE/LEAN")"
  step kernel_replay_all_modules "$RT" verify --project "$CASCADELAB_WORK/N/NATIVE/LEAN" --replay "$mods"
  step n_readme_checks python3 -I -B -c "import sys,json; sys.path.insert(0,'$LAB'); from cascadelab import nchecks; s=nchecks.run_all(); print(json.dumps(s,indent=1,default=str)); sys.exit(0 if not s['failed'] else 1)"
else
  b="${CASCADE_BUNDLE:-$CASCADE_HOME/bundle}"
  if [ -z "${CASCADE_BUNDLE:-}" ]; then step fetch_runtime_minimal "$here/scripts/fetch-runtime.sh" --minimal "$b" || { echo "runtime artifacts unavailable: stopping (no upstream fallback in routine tier)"; exit 3; }; fi
  step provision_minimal_cached $CL up --bundle "$b" --minimal
fi
step runtime_identity "$RT" status --project "$CASCADELAB_WORK/N/NATIVE/LEAN"
step lab_selftest_lean $CL selftest --lean
step directory_build $CL dir build
step directory_check $CL dir check
step directory_lookup $CL dir show Organization.Correspondence.cback_graph_iff --source-lines 0
step n_integrity_after_run $CL verify-n
exit $fail
