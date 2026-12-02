#!/bin/bash
# Compile the register-recovery research tree (CL-05) against the provisioned Version N build (never writes into N).
# usage: . scripts/env.sh && RESEARCH/register-recovery/lean/build.sh [--axioms]
set -u
here="$(cd "$(dirname "$0")" && pwd)"
: "${CASCADELAB_WORK:?source scripts/env.sh first}"
N="$CASCADELAB_WORK/N/NATIVE/LEAN"
BIN="$(ls -d "$CASCADE_RUNTIME_HOME"/toolchains/lean-4.35.0-*/bin | head -1)"
OUT="${REGISTER_RECOVERY_OUT:-$CASCADE_HOME/register-recovery-build}"
mkdir -p "$OUT"
LP="$OUT:$N/.lake/build/lib/lean"
for p in "$N"/.lake/packages/*; do LP="$LP:$p/.lake/build/lib/lean"; done
export LEAN_PATH="$LP"
fail=0
while read -r mod; do
  [ -z "$mod" ] && continue; case "$mod" in \#*) continue;; esac
  if [ -n "${REGISTER_ONLY:-}" ] && ! echo " $REGISTER_ONLY " | grep -q " $mod "; then continue; fi
  src="$here/$(echo "$mod" | tr . /).lean"
  dst="$OUT/$(echo "$mod" | tr . /).olean"
  mkdir -p "$(dirname "$dst")"
  if out=$("$BIN/lean" -o "$dst" "$src" 2>&1); then st=ok; else st=FAIL; fail=1; fi
  echo "[$st] $mod"; [ -n "$out" ] && echo "$out" | sed 's/^/    /'
done < "$here/MODULES.txt"
if [ "${1:-}" = "--axioms" ]; then
  if [ $fail = 0 ]; then
    # The audit is part of the result: a failed audit (non-standard axiom, sorry) fails the build with the audit's own
    # status. It is regenerated from MODULES.txt on every run, so every listed module is audited.
    "$here/gen_audit.sh" "$OUT/Audit.lean" && (cd "$OUT" && "$BIN/lean" Audit.lean) 2>&1
    st=$?
    if [ $st = 0 ]; then echo "[ok] axiom audit"; else echo "[FAIL] axiom audit"; fail=$st; fi
  else
    echo "[skipped] axiom audit (build failed)"
  fi
fi
exit $fail
