import Mathlib.Data.Set.Lattice.Image
import Mathlib.Algebra.Group.End

/-!
# Selecting among entries that contradict one another

A rule keeps the entries `K` of a family `Γ` of entries and drops the others.  Every case that some entry admits is
admitted by all the entries kept exactly when each entry kept admits all the cases any entry admits; for `K = ∅` both
sides hold (`selection_loses_nothing_iff`).

Suppose that any two entries are exchanged by a permutation of the entries together with a renaming of the cases that
leaves the family as it is.  Then a rule that respects all such permutations and renamings keeps none of the entries
or all of them (`invariant_selection`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

variable {ι M : Type*}

theorem selection_loses_nothing_iff (Γ : ι → Set M) (K : Set ι) :
    ⋃ i, Γ i ⊆ ⋂ i ∈ K, Γ i ↔ ∀ i ∈ K, Γ i = ⋃ j, Γ j := by
  rw [Set.subset_iInter₂_iff]
  exact forall₂_congr fun i _ => ⟨(Set.subset_iUnion Γ i).antisymm, fun h => h.ge⟩

theorem invariant_selection (sel : (ι → Set M) → Set ι)
    (hsel : ∀ Γ (σ : Equiv.Perm ι) (π : Equiv.Perm M), sel (fun i => π '' Γ (σ i)) = σ ⁻¹' sel Γ) (Γ : ι → Set M)
    (hΓ : ∀ i j, ∃ (σ : Equiv.Perm ι) (π : Equiv.Perm M), σ i = j ∧ ∀ k, π '' Γ (σ k) = Γ k) :
    sel Γ = ∅ ∨ sel Γ = Set.univ := by
  refine (sel Γ).eq_empty_or_nonempty.imp_right fun ⟨j, hj⟩ => Set.eq_univ_of_forall fun i => ?_
  obtain ⟨σ, π, rfl, h⟩ := hΓ i j
  have := hsel Γ σ π
  rw [funext h] at this
  exact this ▸ hj

end Cascade.Inquiry.Revision
