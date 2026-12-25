import CascadeMemory.Inspection.Reach.Basic

/-!
# Clear readings can change probabilities where they change no possibility

A uniform law on four patterns of the floor and, independently, on the two placements of a shared mark.  All-clear
readings leave the possible single joists, the possible totals and the possible placements as they were, and change the
probability of a joist, of a total and of a placement.
-/

set_option autoImplicit false

namespace Cascade.Inspection.Reach.ClearProbabilities

open Mark ProbabilityTheory

/-- The joists examined under each placement of the shared mark (`FG_A`, `FG_B`). -/
def examined : Mark → Finset ℕ
  | A => SAf
  | B => SBf

/-- The equally likely situations, each a pattern of affected joists with a placement. -/
def prior : Finset (Finset ℕ × Mark) := {{3}, {4}, {3, 4}, {4, 5}} ×ˢ {A, B}

/-- The situations left by all-clear readings.  Conditioning the uniform law on `prior` on all-clear gives the uniform
law on `clear` (`clear_law`). -/
def clear : Finset (Finset ℕ × Mark) := prior.filter fun s => Disjoint s.1 (examined s.2)

local instance : MeasurableSpace (Finset ℕ × Mark) := ⊤
local instance : MeasurableSingletonClass (Finset ℕ × Mark) := ⟨fun _ => trivial⟩

theorem clear_law :
    (uniformOn (prior : Set (Finset ℕ × Mark)))[|{s | Disjoint s.1 (examined s.2)}] =
      uniformOn (clear : Set (Finset ℕ × Mark)) := by
  rw [uniformOn, cond_cond_eq_cond_inter' prior.measurableSet MeasurableSpace.measurableSet_top (by simp),
    uniformOn, clear, Finset.coe_filter]
  rfl

theorem same_possibilities :
    clear.biUnion Prod.fst = prior.biUnion Prod.fst ∧
      clear.image (fun s => s.1.card) = prior.image (fun s => s.1.card) ∧
      clear.image Prod.snd = prior.image Prod.snd := by decide

theorem changed_probabilities :
    uniformOn (prior : Set (Finset ℕ × Mark)) {s | 3 ∈ s.1} = 1 / 2 ∧
      uniformOn (clear : Set (Finset ℕ × Mark)) {s | 3 ∈ s.1} = 1 / 3 ∧
      uniformOn (prior : Set (Finset ℕ × Mark)) {s | s.1.card = 2} = 1 / 2 ∧
      uniformOn (clear : Set (Finset ℕ × Mark)) {s | s.1.card = 2} = 1 / 3 ∧
      uniformOn (prior : Set (Finset ℕ × Mark)) {s | s.2 = A} = 1 / 2 ∧
      uniformOn (clear : Set (Finset ℕ × Mark)) {s | s.2 = A} = 2 / 3 := by
  have key (C : Finset (Finset ℕ × Mark)) (p : Finset ℕ × Mark → Prop) [DecidablePred p] :
      uniformOn (C : Set (Finset ℕ × Mark)) {s | p s} = (C.filter p).card / C.card := by
    rw [← uniformOn_inter_self C.finite_toSet, show (C : Set _) ∩ {s | p s} = ↑(C.filter p) by ext; simp,
      uniformOn_apply_finset, Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
  have hp : prior.card = 8 := by decide
  have hc : clear.card = 3 := by decide
  simp only [key, hp, hc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (prior.filter fun s => 3 ∈ s.1).card = 4 by decide, ENNReal.div_eq_div_iff] <;> norm_num
  · rw [show (clear.filter fun s => 3 ∈ s.1).card = 1 by decide]; norm_num
  · rw [show (prior.filter fun s => s.1.card = 2).card = 4 by decide, ENNReal.div_eq_div_iff] <;> norm_num
  · rw [show (clear.filter fun s => s.1.card = 2).card = 1 by decide]; norm_num
  · rw [show (prior.filter fun s => s.2 = A).card = 4 by decide, ENNReal.div_eq_div_iff] <;> norm_num
  · rw [show (clear.filter fun s => s.2 = A).card = 2 by decide]; norm_num

end Cascade.Inspection.Reach.ClearProbabilities
