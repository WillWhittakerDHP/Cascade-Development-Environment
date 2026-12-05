#!/bin/bash
# Regenerate the axiom audit from MODULES.txt; usage: gen_audit.sh [output path, default ./Audit.lean]
here="$(cd "$(dirname "$0")" && pwd)"
dest="${1:-$here/Audit.lean}"
{
  grep -v '^#' "$here/MODULES.txt" | sed '/^$/d; s/^/import /'
  cat <<'LEAN'

/-! Axiom audit of the register-recovery tree: every constant in namespace `RegisterRecovery` may depend only on
`propext`, `Classical.choice`, `Quot.sound`.  A violation (including `sorryAx`) is an error. -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut n := 0
  let mut thms := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, ci) in env.constants.toList do
    if (`RegisterRecovery).isPrefixOf c && !c.isInternal then
      n := n + 1
      if ci matches .thmInfo _ then thms := thms + 1
      for a in (← Lean.collectAxioms c) do
        if a != ``propext && a != ``Classical.choice && a != ``Quot.sound then bad := bad.push (c, a)
  if bad.size > 0 then
    throwError "AUDIT FAILED: non-standard axioms {bad}"
  logInfo m!"AUDIT OK: {n} constants ({thms} theorems) in RegisterRecovery; axioms ⊆ [propext, Classical.choice, Quot.sound]"
LEAN
} > "$dest"
