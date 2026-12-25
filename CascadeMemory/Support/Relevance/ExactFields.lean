import CascadeMemory.Withdrawal.Survival.Futures

/-!
# Which answers are left, as an exclusion

Premises leave exactly the answers `F` when they exclude every other answer and each answer in `F` is that of an
admitted situation (`field_eq_iff`).  Removing one premise leaves the answers as they were exactly when it is not
essential to the exclusion of the answers that the catalogue rules out (`field_sdiff_singleton_eq_iff`).
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance

open Answer

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A}

theorem field_eq_iff {S : Set P} {F : Set A} : Field (fam base prem S) q = F ↔
    Excludes base prem q Fᶜ S ∧ ∀ a ∈ F, ∃ m ∈ fam base prem S, q m = a := by
  rw [Set.Subset.antisymm_iff, excludes_iff_field, Set.disjoint_compl_right_iff_subset]
  rfl

theorem field_sdiff_singleton_eq_iff {C : Set P} {p : P} :
    Field (fam base prem (C \ {p})) q = Field (fam base prem C) q ↔
      ¬ Essential base prem q (Field (fam base prem C) q)ᶜ C p := by
  rw [← Withdrawal.Survival.single_withdraw_iff_not_essential (field_eq_iff.1 rfl).1, field_eq_iff]
  exact and_iff_left (field_anti Set.sdiff_subset)

end Cascade.Support.Relevance
