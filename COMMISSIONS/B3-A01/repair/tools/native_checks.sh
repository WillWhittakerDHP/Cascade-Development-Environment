#!/bin/bash
# Runs the "Building and checking" block of NATIVE/README.md command by command, recording each exit code
# and whether it matches the documented expectation (0, or nonzero for the `!` lines).
# usage: native_checks.sh NATIVE_DIR LOGDIR [PY_FLAGS]   (PY_FLAGS default "-I -B", as the candidate README documents)
set -u
N=$(cd "$1" && pwd); L=$(mkdir -p "$2" && cd "$2" && pwd); PY=${3:--I -B}
fails=0; n=0; : > "$L/SUMMARY.tsv"
run() { local name=$1 expect=$2 dir=$3; shift 3; n=$((n+1))
  ( cd "$dir" && "$@" ) > "$L/$(printf %02d $n)_$name.log" 2>&1; local e=$?
  local ok=no; if [ "$expect" = 0 ] && [ $e -eq 0 ]; then ok=yes; fi; if [ "$expect" = F ] && [ $e -ne 0 ]; then ok=yes; fi
  [ $ok = yes ] || fails=$((fails+1)); printf '%s\t%s\texpect=%s\texit=%s\t%s\n' "$n" "$name" "$expect" "$e" "$ok" | tee -a "$L/SUMMARY.tsv"; }
LE="$N/LEAN"
run lake_build 0 "$LE" lake build
for t in CaseBank ParitySetting ImplicationRoute ReplyScope CellScope; do run test_$t 0 "$LE" lake env lean tests/$t.lean; done
run modgraph 0 "$LE" bash -c 'lake env lean --run scripts/ModGraph.lean > .lake/graph.tsv'
run check_imports 0 "$LE" python3 $PY scripts/check_imports.py .lake/graph.tsv
run check_books 0 "$LE" python3 $PY scripts/check_books.py .lake/graph.tsv
for c in NegBookI NegBookIRoute; do run neg_books_$c F "$LE" python3 $PY scripts/check_books.py .lake/graph.tsv --source controls/$c.lean; done
run neg_books_NegUntaggedRoute F "$LE" python3 $PY scripts/check_books.py .lake/graph.tsv --source controls/NegUntaggedRoute.lean --layer technical
for c in ConflictingIdentifier InvalidEligibility FalseCertificate FalsePossibleAnswers NeverAnswers \
         FalseScopeWarranted FalseScopeEssential FalseEmptyDetermined FalseCellListed FalseUnclassifiedListed ListingHypothesisNeeded; do
  run control_$c F "$LE" lake env lean controls/$c.lean; done
run check_docs 0 "$N" python3 $PY tools/check_docs.py --examples
run check_order 0 "$N" python3 $PY tools/check_order.py --no-lean
run neg_order_O2 F "$N" python3 $PY tools/check_order.py --no-lean --plant-book-i LEAN/controls/OrderPlantedBookI.md
run neg_order_O6 F "$N" python3 $PY tools/check_order.py --no-lean --plant-doc Cascade.Answer.Setting=LEAN/controls/OrderPlantedDoc.lean
echo "steps=$n mismatches=$fails" | tee -a "$L/SUMMARY.tsv"; [ $fails -eq 0 ]
