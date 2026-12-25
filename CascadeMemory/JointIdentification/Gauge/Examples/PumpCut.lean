import CascadeMemory.Histories.Equivalence.SamePresent
import CascadeMemory.JointIdentification.Gauge.Examples.PumpOffset

/-!
# Cutting the pump record between its two rounds

`plant` starts both pumps in every round, and its state is the time of the last start.  The identity transports its
continuations, it has a run through the starts of both rounds, and each round has a fit, but the two rounds have no
common fit (`plant_transports_no_fit`).  A fit of the first round and a fit of the second that agree on the pump alone,
or on the offset alone, need not give a common fit (`both_witnesses_needed`).
-/

set_option autoImplicit false

namespace Cascade.JointIdentification.Gauge.Examples.PumpOffset

open Pump Dynamics.Runs Histories.Equivalence Relational
open Dynamics.Bisimulation (LTS)

/-- A round starts both pumps, no earlier than the last start so far. -/
def plant : LTS ℤ (Pump → ℤ) := ⟨fun a t t' => (∀ p, t ≤ a p) ∧ t' = max (a P) (a Q)⟩

theorem plant_transports_no_fit :
    KeySim plant id ∧ Run plant 0 [r1.a, r2.a] 21 ∧ (roundFit r1).Nonempty ∧ (roundFit r2).Nonempty ∧
      fitSet ![r1, r2] = ∅ := by
  refine ⟨fun x x' a y e h => ⟨y, (show x = x' from e) ▸ h, rfl⟩,
    .cons (y := 1) ⟨fun p => by cases p <;> decide, rfl⟩ (.single ⟨fun p => by cases p <;> decide, rfl⟩), ?_, ?_,
    fitSet_r1_r2⟩
  · simp [roundFit_r1]
  · simp [roundFit_r2]

theorem both_witnesses_needed :
    let R : Round → Pump × ℤ → Prop := fun r w => Fits r w.1 w.2
    ¬ MiddleExchange R Prod.fst (fun w r => R r w) ∧ ¬ MiddleExchange R Prod.snd (fun w r => R r w) := by
  have key : ¬ ∃ w : Pump × ℤ, Fits r1 w.1 w.2 ∧ Fits r2 w.1 w.2 := fun ⟨w, h⟩ =>
    fitSet_r1_r2.le (show w ∈ fitSet ![r1, r2] from Fin.forall_fin_two.2 h)
  exact ⟨fun H => key (H r1 r2 ⟨_, ⟨(P, 10), rfl, rfl⟩, (P, 9), rfl, rfl⟩),
    fun H => key (H r1 r2 ⟨_, ⟨(P, 10), rfl, rfl⟩, (Q, 10), rfl, rfl⟩)⟩

end Cascade.JointIdentification.Gauge.Examples.PumpOffset
