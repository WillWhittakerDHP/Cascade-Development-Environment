#!/bin/bash
# Compile the Gen 9 coverage follow-up research tree against the provisioned Version N build (never writes into N).
# usage: . scripts/env.sh && RESEARCH/gen9-coverage/lean/build.sh [--axioms]
set -u
here="$(cd "$(dirname "$0")" && pwd)"
: "${CASCADELAB_WORK:?source scripts/env.sh first}"
N="$CASCADELAB_WORK/N/NATIVE/LEAN"
BIN="$(ls -d "$CASCADE_RUNTIME_HOME"/toolchains/lean-4.35.0-*/bin | head -1)"
OUT="${GEN9_COVERAGE_OUT:-$CASCADE_HOME/gen9-coverage-build}"
mkdir -p "$OUT"
LP="$OUT:$N/.lake/build/lib/lean"
for p in "$N"/.lake/packages/*; do LP="$LP:$p/.lake/build/lib/lean"; done
export LEAN_PATH="$LP"
fail=0
while read -r mod; do
  [ -z "$mod" ] && continue; case "$mod" in \#*) continue;; esac
  if [ -n "${GEN9_ONLY:-}" ] && ! echo " $GEN9_ONLY " | grep -q " $mod "; then continue; fi
  src="$here/$(echo "$mod" | tr . /).lean"
  dst="$OUT/$(echo "$mod" | tr . /).olean"
  mkdir -p "$(dirname "$dst")"
  if out=$("$BIN/lean" -o "$dst" "$src" 2>&1); then st=ok; else st=FAIL; fail=1; fi
  echo "[$st] $mod"; [ -n "$out" ] && echo "$out" | sed 's/^/    /'
done < "$here/MODULES.txt"
if [ "${1:-}" = "--axioms" ] && [ $fail = 0 ]; then
  "$BIN/lean" "$here/Audit.lean" 2>&1
fi
exit $fail
