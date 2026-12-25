import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Inquiry.RestrictionFutures.MeetFutures

/-!
# Withdrawal · minimal losses and grounds are each other's minimal transversals

The sets meeting every minimal member of a family meet every member exactly when each member contains a minimal one
(`blocker_minimals_eq_iff`).  Hence, for an upward-closed family, on a complete stock the withdrawals that lose
membership are the transversals of the grounds (`setOf_dies_eq_blocker`), and on a finite stock the grounds are in turn
the minimal transversals of the minimal losses (`grounds_eq_minimals_blocker`).  In any stock and for any family, the
minimal losses are the complements of the maximal parts outside the family (`minimal_loss_iff_maximal_kept`).  At
`Excluding` the grounds are the supports of an exclusion, so on a complete catalogue the minimal withdrawals that lose
it are the minimal transversals of its supports.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal

open Family.UpperSets.Boundary
open Inquiry.RestrictionFutures.MeetFutures (isGround_iff_minimal)

variable {α : Type} {U : Set (Set α)} {C : Set α}

theorem blocker_minimals_eq_iff : blocker (minimals U) = blocker U ↔ MinComplete U Set.univ := by
  constructor
  · intro h S _ hS
    by_contra hn
    push Not at hn
    have : Sᶜ ∈ blocker U := h ▸ fun m hm => Set.inter_compl_nonempty_iff.2 fun hmS =>
      hn m hmS ((isGround_iff_minimal U m).2 hm)
    obtain ⟨x, hx, hx'⟩ := this S hS
    exact hx' hx
  · refine fun h => Set.Subset.antisymm (fun T hT S hS => ?_) fun T hT m hm => hT m hm.1
    obtain ⟨m, hmS, hm⟩ := h S (Set.subset_univ S) hS
    exact (hT m ((isGround_iff_minimal U m).1 hm)).mono (Set.inter_subset_inter_left T hmS)

theorem minimal_loss_iff_maximal_kept {Y : Set α} (hY : Y ⊆ C) :
    Minimal (fun Y => Y ⊆ C ∧ C \ Y ∉ U) Y ↔ Maximal (fun T => T ⊆ C ∧ T ∉ U) (C \ Y) := by
  constructor
  · refine fun ⟨h, hm⟩ => ⟨⟨Set.sdiff_subset, h.2⟩, fun T hT hle x hx => ⟨hT.1 hx, fun hy => ?_⟩⟩
    exact (hm (y := C \ T) ⟨Set.sdiff_subset, by rw [Set.sdiff_sdiff_cancel_left hT.1]; exact hT.2⟩
      (fun x hx => by_contra fun hn => hx.2 (hle ⟨hx.1, hn⟩)) hy).2 hx
  · refine fun ⟨h, hm⟩ => ⟨⟨hY, h.2⟩, fun T hT hle x hx => by_contra fun hn => ?_⟩
    exact (hm (y := C \ T) ⟨Set.sdiff_subset, hT.2⟩ (Set.sdiff_subset_sdiff_right hle) ⟨hY hx, hn⟩).2 hx

theorem setOf_dies_eq_blocker (hU : IsUpperSet U) (hc : MinComplete U C) :
    {Y | C \ Y ∉ U} = blocker (Grounds U C) :=
  Set.ext (dies_iff hU hc)

theorem grounds_eq_minimals_blocker (hU : IsUpperSet U) (hC : C.Finite) :
    Grounds U C = minimals (blocker (minimals {Y | C \ Y ∉ U})) := by
  set V := {Y | C \ Y ∉ U}
  have hW : IsUpperSet {T | C ∩ T ∈ U} := fun _ _ h => hU (Set.inter_subset_inter_right C h)
  have hV : V = blocker {T | C ∩ T ∈ U} := (blocker_eq hW).symm
  have hc : MinComplete V Set.univ := fun Y _ hY => by
    obtain ⟨S, hS, hg⟩ := exists_ground_of_finite V (hC.inter_of_left Y) (by simpa [V] using hY)
    exact ⟨S, hS.trans Set.inter_subset_right, hg⟩
  rw [blocker_minimals_eq_iff.2 hc, hV, blocker_blocker hW]
  ext S
  refine Iff.trans ?_ (isGround_iff_minimal _ S)
  constructor
  · rintro ⟨hS, hm, h⟩
    exact ⟨by rwa [Set.mem_setOf_eq, Set.inter_eq_right.2 hS], fun T hT =>
      show C ∩ T ∉ U from (Set.inter_eq_right.2 (hT.subset.trans hS)).symm ▸ h T hT⟩
  · rintro ⟨hm, h⟩
    have hS : S ⊆ C := by
      by_contra hn
      exact h (C ∩ S) ⟨Set.inter_subset_right, fun k => hn (k.trans Set.inter_subset_left)⟩
        (by simpa [← Set.inter_assoc] using hm)
    refine ⟨hS, by simpa [Set.inter_eq_right.2 hS] using hm, fun T hT hTU => h T hT ?_⟩
    rwa [Set.mem_setOf_eq, Set.inter_eq_right.2 (hT.subset.trans hS)]

end Cascade.Withdrawal
