import CascadeMemory.Organization.Containment.PairLaw

/-!
# Equal single verdicts, one-way entailment

In the four-name order `A ⊆ C ∪ B` and `A ⊆ P ∪ B` are each possible and not forced, and the first entails the
second (`phi_entails_psi`). The second does not entail the first (`psi_not_entails_phi`), so the separate verdicts on
two inclusions do not decide entailment between them.
-/

set_option autoImplicit false

namespace Cascade.Organization.Containment.Examples.FourNames

theorem psi_not_entails_phi : ∃ (U : Type) (F : FourNames → Set U), Faithful F ∧
    unionF F {A} ⊆ unionF F {P, B} ∧ ¬ unionF F {A} ⊆ unionF F {C, B} := by
  let X : FourNames → Finset (Fin 4) := fun | A => {0, 1} | B => {1, 3} | C => {2} | P => {0, 2}
  refine ⟨Fin 4, fun g => X g, fun g h => ?_, ?_⟩
  · rw [Finset.coe_subset, le_iff]; revert g h; decide
  · simp only [Set.subset_def, mem_unionF, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, Finset.mem_coe]
    decide

end Cascade.Organization.Containment.Examples.FourNames
