import CascadeMemory.DutyAssignment.Services.SelectionRealization

/-!
# The compliant sets of the adequate divisions, and when one contains the others

The compliant sets are the hull-closed selections that cover the owed circumstances within the requirement
(`mem_compliantSets_iff`).  No history complies with one adequate division and not with another iff there is at most one
such selection (`no_discriminating_history_iff`).  Given an adequate division, one has a compliant set containing all
the others' iff the admitted histories in the hull of all of them together keep the requirement
(`exists_greatest_compliant_iff`); with finitely many parts, iff those in the hull of any two together do
(`exists_greatest_compliant_iff_pairwise`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Selection

open Form.Splits.LocalHull Division Realization

variable {ι J Cir : Type} {X : ι → Type} (u : J → Set ι) (Γ W : Set (∀ i, X i)) (circ : (∀ i, X i) → Cir)
  (Owed : Set Cir)

/-- The sets of histories that comply with some adequate division. -/
def compliantSets : Set (Set (∀ i, X i)) := {S | ∃ D, Adequate u Γ W circ Owed D ∧ Γ ∩ ⋂ j, D j = S}

variable {u Γ W circ Owed}

theorem mem_compliantSets_iff {S : Set (∀ i, X i)} :
    S ∈ compliantSets u Γ W circ Owed ↔ HullClosed u Γ S ∧ S ⊆ W ∧ Owed ⊆ circ '' S := by
  constructor
  · rintro ⟨D, hD, rfl⟩
    exact ⟨(compliant_selection u hD).2, hD.2.1, hD.2.2⟩
  · exact fun ⟨hS, hW, hC⟩ => ⟨_, realize u hS hW hC⟩

theorem no_discriminating_history_iff :
    ⋃₀ compliantSets u Γ W circ Owed ⊆ ⋂₀ compliantSets u Γ W circ Owed ↔
      {S | HullClosed u Γ S ∧ S ⊆ W ∧ Owed ⊆ circ '' S}.Subsingleton := by
  rw [show {S | HullClosed u Γ S ∧ S ⊆ W ∧ Owed ⊆ circ '' S} = compliantSets u Γ W circ Owed from
    Set.ext fun _ => mem_compliantSets_iff.symm]
  exact ⟨fun h S hS T hT => Set.Subset.antisymm (fun x hx => h ⟨S, hS, hx⟩ T hT) fun x hx => h ⟨T, hT, hx⟩ S hS,
    fun h x ⟨S, hS, hx⟩ T hT => h hS hT ▸ hx⟩

theorem exists_greatest_compliant_iff (hne : (compliantSets u Γ W circ Owed).Nonempty) :
    (∃ S, IsGreatest (compliantSets u Γ W circ Owed) S) ↔ Γ ∩ H u (⋃₀ compliantSets u Γ W circ Owed) ⊆ W := by
  constructor
  · rintro ⟨S, hS, hmax⟩ x ⟨hx, hH⟩
    obtain ⟨hc, hW, -⟩ := mem_compliantSets_iff.1 hS
    exact hW (hc.2 ⟨hx, hull_mono u (Set.sUnion_subset hmax) hH⟩)
  · intro h
    have hsub : ⋃₀ compliantSets u Γ W circ Owed ⊆ Γ ∩ H u (⋃₀ compliantSets u Γ W circ Owed) := fun x hx =>
      ⟨let ⟨_, hS, hxS⟩ := hx; (mem_compliantSets_iff.1 hS).1.1 hxS, subset_hull u _ hx⟩
    refine ⟨_, mem_compliantSets_iff.2 ⟨⟨Set.inter_subset_left, fun x hx => ⟨hx.1, ?_⟩⟩, h, ?_⟩, fun S hS =>
      (Set.subset_sUnion_of_mem hS).trans hsub⟩
    · exact hull_least u _ _ (hull_localConj u _) Set.inter_subset_right hx.2
    · obtain ⟨S, hS⟩ := hne
      exact (mem_compliantSets_iff.1 hS).2.2.trans
        (Set.image_mono ((Set.subset_sUnion_of_mem hS).trans hsub))

theorem exists_greatest_compliant_iff_pairwise [Finite J] (hne : (compliantSets u Γ W circ Owed).Nonempty) :
    (∃ S, IsGreatest (compliantSets u Γ W circ Owed) S) ↔
      ∀ S ∈ compliantSets u Γ W circ Owed, ∀ T ∈ compliantSets u Γ W circ Owed, Γ ∩ H u (S ∪ T) ⊆ W := by
  refine ⟨fun ⟨M, hM, hmax⟩ S hS T hT x hx => ?_, fun h => (exists_greatest_compliant_iff hne).2 ?_⟩
  · obtain ⟨hc, hW, -⟩ := mem_compliantSets_iff.1 hM
    exact hW (hc.2 ⟨hx.1, hull_mono u (Set.union_subset (hmax hS) (hmax hT)) hx.2⟩)
  · have hdir : DirectedOn (· ⊆ ·) (compliantSets u Γ W circ Owed) := fun S hS T hT => by
      have hST : S ∪ T ⊆ Γ ∩ H u (S ∪ T) := Set.subset_inter
        (Set.union_subset (mem_compliantSets_iff.1 hS).1.1 (mem_compliantSets_iff.1 hT).1.1) (subset_hull u _)
      exact ⟨_, mem_compliantSets_iff.2 ⟨⟨Set.inter_subset_left, fun x hx =>
          ⟨hx.1, hull_least u _ _ (hull_localConj u _) Set.inter_subset_right hx.2⟩⟩, h S hS T hT,
        (mem_compliantSets_iff.1 hS).2.2.trans (Set.image_mono (Set.subset_union_left.trans hST))⟩,
        Set.subset_union_left.trans hST, Set.subset_union_right.trans hST⟩
    rintro x ⟨hx, hH⟩
    choose d hd hxd using hH
    choose S hS hdS using hd
    have := hne.to_subtype
    obtain ⟨⟨M, hM⟩, hSM⟩ := hdir.directed_val.finite_le fun j => ⟨S j, hS j⟩
    exact (mem_compliantSets_iff.1 hM).2.1 ((mem_compliantSets_iff.1 hM).1.2 ⟨hx, fun j => ⟨d j, hSM j (hdS j), hxd j⟩⟩)

end Cascade.DutyAssignment.Services.Selection
