import CascadeMemory.Inquiry.RestrictionFutures.Compression

/-!
# The one-situation criterion needs a new situation

For `m ∈ Γ`, adding `m` leaves the family and so its future unchanged, but adding `m` to a part of `Γ` can still
change that part's report, so `rfut_insert_iff` fails without `m ∉ Γ`.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.RestrictionFutures.Limits.AddedSituation

open _root_.Inquiry.Resolution Compression
open Cascade.Withdrawal (SameFuture)

theorem insert_criterion_needs_new :
    SameFuture (partIssue (id : Bool → Bool)) Set.univ (insert true Set.univ) ∧
      ¬ ∀ T ⊆ (Set.univ : Set Bool), (T ∈ partIssue id ↔ insert true T ∈ partIssue id) := by
  refine ⟨by simp [SameFuture], fun h => ?_⟩
  obtain ⟨b, hb⟩ := (h {false} (Set.subset_univ _)).1 ⟨false, by simp⟩
  cases (hb true (by simp)).trans (hb false (by simp)).symm

end Cascade.Inquiry.RestrictionFutures.Limits.AddedSituation
