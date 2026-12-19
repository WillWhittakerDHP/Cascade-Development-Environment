import RECOVERIES.«gen9-recovery».lean.Gen9Recovery.NecessaryObservations
import RECOVERIES.«gen9-recovery».lean.Gen9Recovery.RepeatedChanges
import RECOVERIES.«gen9-recovery».lean.Gen9Recovery.FiniteViews
import RECOVERIES.«gen9-recovery».lean.Gen9Recovery.KnowledgeDeterioration
import RECOVERIES.«gen9-recovery».lean.Gen9Recovery.Matchings
import RECOVERIES.«gen9-recovery».lean.Gen9Recovery.Statuses
import RECOVERIES.«gen9-recovery».lean.Gen9Recovery.Introduction
import RECOVERIES.«gen9-recovery».lean.Gen9Recovery.Discrimination
import RECOVERIES.«gen9-recovery».lean.Gen9Recovery.PortSummary
import RECOVERIES.«gen9-recovery».lean.Gen9Recovery.EvidenceSupports
import RECOVERIES.«gen9-recovery».lean.Gen9Recovery.FiniteSupport
import RECOVERIES.«gen9-recovery».lean.Gen9Recovery.Transfer
import RECOVERIES.«gen9-recovery».lean.Gen9Recovery.LaterBooks
import RECOVERIES.«gen9-recovery».lean.Gen9Recovery.Correspondences

/-! Axiom audit of the Gen 9 recovery tree: every constant in namespace `Gen9Recovery` may depend only on
`propext`, `Classical.choice`, `Quot.sound`.  A violation (including `sorryAx`) is an error. -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut n := 0
  let mut thms := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, ci) in env.constants.toList do
    if (`Gen9Recovery).isPrefixOf c && !c.isInternal then
      n := n + 1
      if ci matches .thmInfo _ then thms := thms + 1
      for a in (← Lean.collectAxioms c) do
        if a != ``propext && a != ``Classical.choice && a != ``Quot.sound then bad := bad.push (c, a)
  if bad.size > 0 then
    throwError "AUDIT FAILED: non-standard axioms {bad}"
  logInfo m!"AUDIT OK: {n} constants ({thms} theorems) in Gen9Recovery; axioms ⊆ [propext, Classical.choice, Quot.sound]"
