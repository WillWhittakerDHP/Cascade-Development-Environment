import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Withdrawal.Infinite

/-!
# Reading a family from its maximal non-members needs a finite carrier

The infinite sets of naturals form an upward-closed family with no maximal non-member, so the criterion
`Inquiry.RestrictionFutures.MeetFutures.mem_iff_forall_maxOut`, by which a set is a member when it meets the
complement of every maximal non-member, fails at `∅` once `[Finite α]` is dropped. The criterion by minimal members
fails for this family too (`Cascade.Withdrawal.grounds_infSets`).
-/

namespace Cascade.Support.Grounds.Limits

open Family.UpperSets.Boundary (maximalsCompl)
open Cascade.Withdrawal (infSets isUpperSet_infSets grounds_infSets)

theorem no_maxOut_infSets (M : Set ℕ) : M ∉ maximalsCompl infSets := by
  rintro ⟨hM, hmax⟩
  have hfin : M.Finite := by
    by_contra h; exact hM h
  obtain ⟨x, hx⟩ := hfin.infinite_compl.nonempty
  exact hx (hmax (fun h => h (hfin.insert x)) (Set.subset_insert x M) (Set.mem_insert x M))

theorem maxOut_form_needs_finite :
    IsUpperSet infSets ∧ (∅ : Set ℕ) ∉ infSets ∧
      ∀ M ∈ maximalsCompl infSets, ((∅ : Set ℕ) ∩ Mᶜ).Nonempty :=
  ⟨isUpperSet_infSets, fun h => h Set.finite_empty, fun M hM => (no_maxOut_infSets M hM).elim⟩

end Cascade.Support.Grounds.Limits
