import RECOVERIES.«gen9-coverage».lean.Gen9Coverage.ObservationCoverage
import RECOVERIES.«gen9-coverage».lean.Gen9Coverage.TestContract
import RECOVERIES.«gen9-coverage».lean.Gen9Coverage.KindsOfChange
import RECOVERIES.«gen9-coverage».lean.Gen9Coverage.Withdrawal
import RECOVERIES.«gen9-coverage».lean.Gen9Coverage.JointBearing
import RECOVERIES.«gen9-coverage».lean.Gen9Coverage.RegisterExpansion
import RECOVERIES.«gen9-coverage».lean.Gen9Coverage.Quantities
import RECOVERIES.«gen9-coverage».lean.Gen9Coverage.ChangeDescent
import RECOVERIES.«gen9-coverage».lean.Gen9Coverage.Concerns

/-! Axiom audit of the Gen 9 coverage follow-up tree: every constant in namespace `Gen9Coverage` may depend only on
`propext`, `Classical.choice`, `Quot.sound`.  A violation (including `sorryAx`) is an error. -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut n := 0
  let mut thms := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, ci) in env.constants.toList do
    if (`Gen9Coverage).isPrefixOf c && !c.isInternal then
      n := n + 1
      if ci matches .thmInfo _ then thms := thms + 1
      for a in (← Lean.collectAxioms c) do
        if a != ``propext && a != ``Classical.choice && a != ``Quot.sound then bad := bad.push (c, a)
  if bad.size > 0 then
    throwError "AUDIT FAILED: non-standard axioms {bad}"
  logInfo m!"AUDIT OK: {n} constants ({thms} theorems) in Gen9Coverage; axioms ⊆ [propext, Classical.choice, Quot.sound]"
