import CascadeMemory.Inquiry.Revision.Acts
import CascadeMemory.Inquiry.RestrictionFutures.MeetFutures
import CascadeMemory.Withdrawal.Exclusion
import CascadeMemory.Withdrawal.Windows.JointField

/-!
# Withdrawing dependent entries and withdrawing windows

Two instances of the survival criterion for exclusions, on every minimal-ground complete catalogue, finite
(`minComplete_of_finite`) or not.  Withdrawing entries of an inquiry together with everything that rests on them keeps
an exclusion iff some support of it has no entry that depends on a withdrawn one
(`exclusion_survives_dependents_iff`).  After windows are withdrawn a reading is taken by some member of the joint set
iff every minimal set of windows that excludes the reading contains a withdrawn one
(`extends_iff_hits_minimal_of_minComplete`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal

open Cascade.Support Inquiry.RestrictionFutures.MeetFutures

theorem exclusion_survives_dependents_iff {M A Tok : Type} (I : Inquiry.Revision.Inquiry M Tok) {q : M → A}
    {X : Set A} (hc : MinComplete (Excluding I.base I.content q X) I.active) (W : Set Tok) :
    Excludes I.base I.content q X (I.withdraw W).active ↔
      ∃ S, IsSupport I.base I.content q X I.active S ∧ ∀ s ∈ S, ∀ u ∈ W, ¬ I.Depends s u := by
  have e : (I.withdraw W).active = I.active \ {s | ∃ u ∈ W, I.Depends s u} := by
    ext; simp [Inquiry.Revision.Inquiry.withdraw]
  simp [e, exclusion_survives_iff hc, Set.disjoint_left]

variable {X ι W Y : Type} {Γ : Set X} {π : ι → X → W} {E : ι → Set W} {ρ : X → Y} {r : Y}

theorem extends_iff_hits_minimal_of_minComplete
    (hc : MinComplete (Excluding Γ (fun i x => π i x ∈ E i) ρ {r}) Set.univ) (D : Set ι) :
    r ∈ ρ '' Windows.J Γ π E D ↔ 
      ∀ C, Minimal (Excludes Γ (fun i x => π i x ∈ E i) ρ {r}) C → (D ∩ C).Nonempty := by
  have e : Excludes Γ (fun i x => π i x ∈ E i) ρ {r} = (· ∈ Excluding Γ (fun i x => π i x ∈ E i) ρ {r}) := rfl
  rw [← not_iff_not, ← compl_compl D, ← Windows.excludes_iff_notMem_image_J, compl_compl,
    ← not_iff_not, Set.compl_eq_univ_sdiff, exclusion_dies_iff hc, not_not, e]
  simp only [← isGround_iff_minimal, Set.inter_comm D]
  exact forall_congr' fun S => imp_congr_left ⟨fun h => h.2, fun h => ⟨S.subset_univ, h⟩⟩

end Cascade.Withdrawal
