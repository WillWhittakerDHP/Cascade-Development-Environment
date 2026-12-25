import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Inquiry.RestrictionFutures.MeetFutures
import CascadeMemory.Withdrawal.Cuts.Composition

/-!
# Supports by source

Let every premise have one source, and let withdrawing sources withdraw all their premises.  When each member of an
upper family `U` contains a minimal one, as on a finite catalogue, the sets of sources whose premises suffice are
those that contain the sources of some minimal member (`lift_wholeSource_eq_generated`).  So the supports by source are
the minimal sets among the images of the supports, and a withdrawal of sources is destructive iff it meets all these
images (`dies_wholeSource_iff`).
-/

set_option autoImplicit false

namespace Cascade.Support.Comparisons

open Withdrawal Family.UpperSets.Boundary

variable {C S : Type} {src : C → S} {U : Set (Set C)}

theorem lift_wholeSource_eq_generated (hU : IsUpperSet U) (hc : MinComplete U Set.univ) :
    lift (wholeSource src) U = Generated ((src '' ·) '' minimals U) := by
  ext T
  simp only [lift, wholeSource, Generated, Set.mem_preimage, SetLike.mem_coe, mem_upperClosure, Set.exists_mem_image,
    Set.image_subset_iff]
  refine ⟨fun h => ?_, fun ⟨P, hP, h⟩ => hU h hP.1⟩
  obtain ⟨P, h, hP⟩ := hc _ (Set.subset_univ _) h
  exact ⟨P, (Inquiry.RestrictionFutures.MeetFutures.isGround_iff_minimal _ _).1 hP, h⟩

theorem minimals_lift_wholeSource (hU : IsUpperSet U) (hc : MinComplete U Set.univ) :
    minimals (lift (wholeSource src) U) = minimals ((src '' ·) '' minimals U) :=
  lift_wholeSource_eq_generated hU hc ▸ Cuts.Composition.minSet_generated _

theorem dies_wholeSource_iff (hU : IsUpperSet U) (hc : MinComplete U Set.univ) (T : Set S) :
    (src ⁻¹' T)ᶜ ∉ U ↔ T ∈ blocker ((src '' ·) '' minimals U) := by
  have : (src ⁻¹' T)ᶜ ∈ U ↔ Tᶜ ∈ lift (wholeSource src) U := Iff.rfl
  rw [this, lift_wholeSource_eq_generated hU hc]
  simp [Generated, blocker, Set.subset_compl_iff_disjoint_right, Set.not_disjoint_iff_nonempty_inter]

end Cascade.Support.Comparisons
