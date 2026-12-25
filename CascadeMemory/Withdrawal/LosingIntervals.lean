import CascadeMemory.Sufficiency.PointDetermination.AdditiveOperations
import CascadeMemory.Withdrawal.Exclusion

/-!
# When the losing withdrawals form an interval

For an upward-closed family without `∅` and a complete stock, the withdrawals from the stock that lose membership are
the hitting family of the grounds (`losing_eq_hitting`).  They form an interval exactly when every ground is a single
premise (`losing_interval_iff`), and then run from the set of those premises to the whole stock (`losing_eq_Icc`).  At
`Excluding` the grounds are the supports of an exclusion (`grounds_excluding_iff`); finite stocks are complete.  The
same criterion at the fields updated at one retained image is
`Sufficiency.PointDetermination.Ladder.updated_interval_iff`, and at the fields of multi-readings
`Sufficiency.PointDetermination.Ladder.reading_interval_iff`.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal

open Sufficiency.PointDetermination (hitting forced hitting_eq_Icc_forced hitting_interval_iff_general)

variable {α : Type} {U : Set (Set α)} {C : Set α}

theorem losing_eq_hitting (hU : IsUpperSet U) (hc : MinComplete U C) :
    {D | D ⊆ C ∧ C \ D ∉ U} = hitting (Grounds U C) C :=
  Set.ext fun D => and_congr_right fun _ => dies_iff hU hc D

theorem losing_eq_Icc (hU : IsUpperSet U) (hc : MinComplete U C) (h : ∀ S ∈ Grounds U C, ∃ p, S = {p}) :
    {D | D ⊆ C ∧ C \ D ∉ U} = Set.Icc {p | {p} ∈ Grounds U C} C := by
  rw [losing_eq_hitting hU hc]
  refine hitting_eq_Icc_forced (fun A hA => ⟨hA.1, ?_⟩) fun A hA => ?_ <;> obtain ⟨p, rfl⟩ := h A hA
  · exact Set.singleton_nonempty p
  · exact ⟨p, rfl, hA⟩

theorem losing_interval_iff (hU : IsUpperSet U) (hc : MinComplete U C) (h0 : ∅ ∉ U) :
    (∃ L H, {D | D ⊆ C ∧ C \ D ∉ U} = Set.Icc L H) ↔ ∀ S ∈ Grounds U C, ∃ p, S = {p} := by
  refine ⟨fun h S hS => ?_, fun h => ⟨_, _, losing_eq_Icc hU hc h⟩⟩
  have hA : ∀ A ∈ Grounds U C, A ⊆ C ∧ A.Nonempty := fun A hA =>
    ⟨hA.1, Set.nonempty_iff_ne_empty.2 fun e => h0 (e ▸ hA.2.1)⟩
  rw [losing_eq_hitting hU hc, hitting_interval_iff_general hA] at h
  obtain ⟨p, hp, hf⟩ := h S hS
  exact ⟨p, by_contra fun hne => hS.2.2 {p} ((Set.singleton_subset_iff.2 hp).ssubset_of_ne (Ne.symm hne)) hf.2.1⟩

end Cascade.Withdrawal
