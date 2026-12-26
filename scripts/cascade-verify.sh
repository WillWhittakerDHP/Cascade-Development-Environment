#!/usr/bin/env bash
# One verification entry point, used by GitHub Actions AND runnable in any session (same commands, same output).
#   scripts/cascade-verify.sh routine [--foundation ID]
#       cached integration: verified runtime artifacts → provision (no compile) → Lab selftest --lean →
#       directory build/check → post-run source integrity
#   scripts/cascade-verify.sh release [--compile|--check] [--foundation ID]
#       independent check: the foundation recompiled from source (`provision --fresh`, Mathlib from its official
#       cache) → kernel replay of every module (leanchecker) → the native README checks incl. negative controls →
#       Lab selftest → directory → post-run source integrity
#       --compile stops once the foundation is compiled, the only part that needs the network; --check does the rest
#       on what it left. Without either, all of it
# Foundation: the source of VERSIONS.json `cascade.active_release` unless --foundation names another registered one.  Every step runs against that one foundation and the report names it.
# Runtime source: $CASCADE_BUNDLE (a verified local bundle dir), else this repo's releases
# (scripts/fetch-runtime.sh); release tier uses official upstream sources ONLY through CascadeRuntime's pinned,
# identity-checked `--network` path.  Writes $CASCADELAB_WORK/VERIFY_REPORT.json; exit 0 only if every step passed.
set -uo pipefail
tier="${1:-routine}"; shift || true
part=all; case "${1:-}" in --compile|--check) part="${1#--}"; shift;; esac
fnd=""; [ "${1:-}" = --foundation ] && { fnd="$2"; shift 2; }
here="$(cd "$(dirname "$0")/.." && pwd)"; . "$here/scripts/env.sh"
# CASCADELAB_WORK / CASCADE_RUNTIME_HOME come from scripts/env.sh ($CASCADE_HOME, default ~/.cascade)
export PYTHONDONTWRITEBYTECODE=1                     # plus -I -B on every Python call; N tools get an empty pycache prefix
mkdir -p "$CASCADELAB_WORK"
fid="$(python3 -I -B "$here/scripts/foundation.py" get id ${fnd:+--foundation "$fnd"})" || { echo "unknown foundation"; exit 2; }
export CASCADE_FOUNDATION="$fid"     # every child (Lab, runtime) resolves the SAME foundation; reports name it
PROJ="$(python3 -I -B "$here/scripts/foundation.py" get project)"
LAB="$here/CascadeLab"; RT="$here/CascadeRuntime/bin/cascade-runtime"; CL="python3 -I -B $LAB/bin/cascadelab"
REPORT="$CASCADELAB_WORK/VERIFY_REPORT.jsonl"; [ "$part" = check ] || : > "$REPORT"; fail=0
FAILED="$CASCADELAB_WORK/FAILED.txt"; : > "$FAILED"      # what failed, by name: printed last, where a kept tail shows it
finish() {  # always leave VERIFY_REPORT.json, also after an early refusal
  local rc=$? okrc=False
  [ "$rc" -eq 0 ] && okrc=True
  python3 -I -B - "$REPORT" "$tier" "$rc" "$okrc" "$here/VERSIONS.json" "$CASCADELAB_WORK/VERIFY_REPORT.json" <<'PY' || true
import json, sys
rep, tier, rc, okrc, ver, out = sys.argv[1:7]
rows = [json.loads(x) for x in open(rep) if x.strip()]
import os
v = json.load(open(ver)); fid = os.environ["CASCADE_FOUNDATION"]; f = v["foundations"][fid]
d = {"tier": tier, "foundation": fid, "adopted": v["cascade"]["releases"][v["cascade"]["active_release"]]["source"], "ok": okrc == "True" and all(r["exit"] == 0 for r in rows),
     "exit": int(rc), "steps": rows, "source_archive_sha256": f["archive_sha256"], "build_key": f["runtime"]["build_key"],
     "meaning": "routine = cached restoration (the foundation's proofs NOT re-checked); release = foundation "
                "recompiled + kernel replay; Mathlib always from its official/pinned cache"}
json.dump(d, open(out, "w"), indent=1); print(json.dumps(d)[:2000])
PY
  [ ! -s "$FAILED" ] || { echo "What failed:"; cat "$FAILED"; }
}
trap finish EXIT
step() {  # step NAME CMD...   (records exit and seconds; output kept in $CASCADELAB_WORK/logs/NAME.log)
  local name="$1"; shift; mkdir -p "$CASCADELAB_WORK/logs"; local t0; t0=$(date +%s)
  echo "::group::$name"; "$@" > "$CASCADELAB_WORK/logs/$name.log" 2>&1; local rc=$?; tail -25 "$CASCADELAB_WORK/logs/$name.log"; echo "::endgroup::"
  printf '{"step":"%s","exit":%d,"secs":%d}\n' "$name" "$rc" "$(( $(date +%s) - t0 ))" | tee -a "$REPORT"
  if [ $rc -ne 0 ]; then
    fail=1; echo "$name (exit $rc)" >> "$FAILED"
    grep -aE '^(FAIL|ERROR|FAILED)\b|^[A-Za-z_.]*(Error|Exception|Failure)\b' "$CASCADELAB_WORK/logs/$name.log" | cut -c1-300 | head -30 | sed 's/^/  /' >> "$FAILED"
  fi; return $rc
}
src_ok() { python3 -I -B "$here/scripts/foundation.py" check && python3 -I -B "$here/scripts/foundation.py" show; }
step source_identity src_ok || { echo "source identity failed: stopping"; exit 1; }
step lab_manifest $CL verify-lab
if [ "$tier" = release ]; then
  if [ "$part" != check ]; then
    step extract_and_verify_source $CL setup
    step provision_fresh "$RT" --network provision --fresh --project "$PROJ"
  fi
  [ "$part" != compile ] || exit $fail
  mods="$(python3 -I -B -c "
import tomllib,os,sys; L=sys.argv[1]; d=tomllib.load(open(L+'/META/modules.toml','rb'))
print(','.join(m for m in d if os.path.exists(L+'/.lake/build/lib/lean/'+m.replace('.','/')+'.olean')))" "$PROJ")"
  # The gate is Lean's own kernel over the whole export (lake check --from-export), the check the server's native
  # check and the paranoid-check workflow run (Owner ruling). The per-module leanchecker
  # replay is kept as advisory: on 1.0.1 (Lean 4.36) leanchecker segfaults on 21 modules that every export-based
  # kernel accepts; the batched replay names them, and its result never decides the tier.
  ulimit -s unlimited 2>/dev/null || ulimit -s 1048576 2>/dev/null || true
  step kernel_check_export "$RT" verify --project "$PROJ" --export-check "$CASCADELAB_WORK/kernel-export"
  step kernel_replay_leanchecker_advisory "$RT" verify --project "$PROJ" --replay "$mods" --replay-batch 40 --replay-advisory
  # nchecks (the foundation README's checks and controls) is required here (Owner ruling): it runs inside
  # lab_selftest_lean below as NChecksRelease, so its outcome is recorded in the receipt.
  export CASCADE_VERIFY_TIER=release
else
  b="${CASCADE_BUNDLE:-$(python3 -I -B "$here/scripts/foundation.py" get bundle_dir)}"
  if [ -z "${CASCADE_BUNDLE:-}" ]; then step fetch_runtime_minimal "$here/scripts/fetch-runtime.sh" --foundation "$fid" --minimal "$b" || { echo "runtime artifacts unavailable: stopping (no upstream fallback in routine tier)"; exit 3; }; fi
  step provision_minimal_cached $CL up --bundle "$b" --minimal
fi
step runtime_identity "$RT" status --project "$PROJ"
step lab_selftest_lean $CL selftest --lean --receipt "$CASCADELAB_WORK/receipts/RECEIPT.json"
step directory_build $CL dir build
step directory_check $CL dir check
step directory_lookup $CL dir show Organization.Correspondence.cback_graph_iff --source-lines 0
step source_integrity_after_run $CL verify-n
exit $fail
