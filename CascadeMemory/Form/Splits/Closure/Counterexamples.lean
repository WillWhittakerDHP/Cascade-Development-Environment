import CascadeMemory.Form.Splits.Closure.Groupings

/-!
# Infinitely many coordinates without a finest splitting

On `ℕ → Bool`, the finitely supported configurations split along every grouping with finitely many blocks
(`Infinite.splits_of_finite`) and have no finest splitting grouping (`Infinite.no_finest`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.Closure.Counterexamples

open Cascade.Form.Splits (Splits SplitsS glue)

namespace Infinite

abbrev Cfg := ℕ → Bool

/-! `C` is the set of finitely supported configurations, `Form.Splits.Examples.FiniteSupport.C`. -/

open Form.Splits.Examples.FiniteSupport (C)

theorem splits_of_finite {κ : Type} [Finite κ] (blk : ℕ → κ) : Splits blk C := by
  intro y hy
  refine (Set.finite_iUnion hy).subset ?_
  intro i hi
  exact Set.mem_iUnion.2 ⟨blk i, hi⟩

open Classical in
theorem not_splits_of_discrete (r : Setoid ℕ) (hr : ∀ {i j}, r i j → i = j) :
    ¬ SplitsS r C := by
  intro h
  have := h (fun q i => decide (Quotient.mk r i = q)) (by
    intro q
    refine Set.Subsingleton.finite ?_
    intro i hi j hj
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hi hj
    exact hr (Quotient.exact (hi.trans hj.symm)))
  apply Set.infinite_univ (α := ℕ)
  refine this.subset fun i _ => ?_
  simp [glue]

theorem no_finest : ¬ ∃ r : Setoid ℕ, SplitsS r C ∧ ∀ s : Setoid ℕ, SplitsS s C → r ≤ s := by
  rintro ⟨r, hr, hmin⟩
  apply not_splits_of_discrete r _ hr
  intro i j hij
  let f : ℕ → Bool := fun k => decide (k = i)
  have : Finite (Quotient (Setoid.ker f)) := Finite.of_injective _ (Setoid.kerLift_injective f)
  have hs : SplitsS (Setoid.ker f) C := splits_of_finite _
  have := Setoid.le_def.1 (hmin _ hs) hij
  rw [Setoid.ker_def] at this
  simp only [f, decide_true] at this
  exact (of_decide_eq_true this.symm).symm

end Infinite

end Cascade.Form.Splits.Closure.Counterexamples
