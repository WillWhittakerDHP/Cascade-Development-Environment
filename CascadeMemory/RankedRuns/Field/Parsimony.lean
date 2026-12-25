import CascadeMemory.RankedRuns.Field.GradedLaw

/-!
# Best explanations under positive additive rankings

An additive ranking (`addRank`) has a feasible set `F` and charges a feasible explanation `h` the sum of the weights of
its violated reports `V h`. It is the graded ranking (`gradedRank`) whose law cost is `0` on `F` and `⊤` off `F`. An
explanation is best for some strictly positive natural weights iff it is parsimonious (Reiter): feasible, with `V h`
inclusion-minimal among feasible ones, `MinimalFor (· ∈ F) V h` (`exists_mem_best_addRank_iff`). A feasible explanation
can be best under some ranking with the same feasible set and under no positive additive one
(`exists_best_not_best_additive`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.Field

namespace Parsimony

open Set

variable {H J : Type*}

open Classical in
/-- Additive ranking over a hard law: on `F`, the sum of the weights of the violated reports
`V h`; off `F`, `⊤`. -/
noncomputable def addRank (F : Set H) (V : H → Finset J) (w : J → ℕ) : H → ℕ∞ :=
  gradedRank (fun h => if h ∈ F then 0 else ⊤) V w

lemma feasible_addRank (F : Set H) (V : H → Finset J) (w : J → ℕ) :
    Feasible (addRank F V w) = F := by
  ext h; by_cases hh : h ∈ F <;> simp [Feasible, addRank, gradedRank, hh]

theorem exists_mem_best_addRank_iff (F : Set H) (V : H → Finset J) (h : H) :
    (∃ w : J → ℕ, (∀ j, 0 < w j) ∧ h ∈ Best (addRank F V w)) ↔ MinimalFor (· ∈ F) V h := by
  classical
  refine (exists_mem_best_gradedRank_iff _ V h).trans ?_
  by_cases hh : h ∈ F
  · simp only [hh, if_true, MinimalFor, true_and, zero_add]
    rw [and_iff_right (by simp)]
    refine forall_congr' fun h' => ?_
    by_cases hh' : h' ∈ F <;> simp [hh', Finset.sdiff_eq_empty_iff_subset]
  · simp [hh, MinimalFor]

theorem minimal_of_mem_best {F : Set H} {V : H → Finset J} {w : J → ℕ} (hw : ∀ j, 0 < w j)
    {h : H} (hb : h ∈ Best (addRank F V w)) : MinimalFor (· ∈ F) V h :=
  (exists_mem_best_addRank_iff F V h).1 ⟨w, hw, hb⟩

/-! ### An explanation that no positive additive ranking selects -/

/-- The states are `0, 1, 2`; report `0` says "state `0`" and report `1` says "state `1`". -/
def Vw (h : Fin 3) : Finset (Fin 2) := Finset.univ.filter fun j => (h : ℕ) ≠ j

theorem exists_best_not_best_additive :
    (2 : Fin 3) ∈ Feasible (addRank univ Vw (fun _ => 1)) ∧
    (∀ w : Fin 2 → ℕ, (∀ j, 0 < w j) → (2 : Fin 3) ∉ Best (addRank univ Vw w)) ∧
    (∃ θ : Fin 3 → ℕ∞, Feasible θ = univ ∧ (2 : Fin 3) ∈ Best θ) := by
  refine ⟨by rw [feasible_addRank]; trivial, fun w hw hb => ?_,
    ⟨pick univ 2, feasible_pick (mem_univ _), mem_best_pick _ _⟩⟩
  have hm := minimal_of_mem_best hw hb
  have := hm.2 (mem_univ 0) (by decide)
  exact absurd this (by decide)

end Parsimony

end Cascade.RankedRuns.Field
