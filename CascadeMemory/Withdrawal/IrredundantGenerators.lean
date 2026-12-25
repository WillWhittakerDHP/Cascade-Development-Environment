import CascadeMemory.Withdrawal.Generated

/-!
# Generating the future of a stock

The restrictions that leave a stock sufficient are the sets containing one of its sufficient parts, so for an
upward-closed family the future of a stock is the family its sufficient parts generate.  A collection generates that
family with no member to spare exactly when the stock is minimal-ground complete and the collection is its set of
grounds; an incomplete stock has no such collection.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal

variable {α : Type} {U : Set (Set α)}

theorem mem_generated_parts_iff (hU : IsUpperSet U) {C E : Set α} :
    E ∈ Generated {T | T ⊆ C ∧ T ∈ U} ↔ C ∩ E ∈ U :=
  ⟨fun ⟨_, hT, hE⟩ => hU (Set.subset_inter hT.1 hE) hT.2,
    fun h => ⟨_, ⟨Set.inter_subset_left, h⟩, Set.inter_subset_right⟩⟩

theorem sameFuture_iff_generated_eq (hU : IsUpperSet U) {C C' : Set α} :
    SameFuture U C C' ↔ Generated {T | T ⊆ C ∧ T ∈ U} = Generated {T | T ⊆ C' ∧ T ∈ U} := by
  simp only [Set.ext_iff, mem_generated_parts_iff hU, SameFuture]

theorem irredundant_generators_iff {C : Set α} {𝓑 : Set (Set α)} :
    (Generated 𝓑 = Generated {T | T ⊆ C ∧ T ∈ U} ∧ ∀ 𝓑' ⊂ 𝓑, Generated 𝓑' ≠ Generated 𝓑) ↔
      MinComplete U C ∧ 𝓑 = Grounds U C := by
  constructor
  · rintro ⟨he, hi⟩
    have anti : ∀ S ∈ 𝓑, ∀ T ∈ 𝓑, S ⊆ T → S = T := by
      intro S hS T hT hST
      by_contra hne
      refine hi (𝓑 \ {T}) (Set.sdiff_singleton_ssubset.2 hT) (Set.Subset.antisymm
        (fun E ⟨R, hR, hE⟩ => ⟨R, hR.1, hE⟩) fun E ⟨R, hR, hE⟩ => ?_)
      by_cases h : R = T
      · exact ⟨S, ⟨hS, hne⟩, hST.trans (h ▸ hE)⟩
      · exact ⟨R, ⟨hR, h⟩, hE⟩
    have below : ∀ T ⊆ C, T ∈ U → ∃ S ∈ 𝓑, S ⊆ T := fun T hT hTU =>
      he.symm.subset ⟨T, ⟨hT, hTU⟩, subset_rfl⟩
    have ground : 𝓑 ⊆ Grounds U C := by
      intro S hS
      obtain ⟨R, ⟨hRC, hRU⟩, hRS⟩ := he.subset ⟨S, hS, subset_rfl⟩
      obtain ⟨S', hS', hS'R⟩ := below R hRC hRU
      obtain rfl : R = S := hRS.antisymm (anti S' hS' S hS (hS'R.trans hRS) ▸ hS'R)
      refine ⟨hRC, hRU, fun V hV hVU => ?_⟩
      obtain ⟨S'', hS'', h⟩ := below V (hV.subset.trans hRC) hVU
      exact hV.not_subset (anti S'' hS'' R hS (h.trans hV.subset) ▸ h)
    refine ⟨fun T hT hTU => ?_, ground.antisymm fun S hS => ?_⟩
    · obtain ⟨S, hS, hST⟩ := below T hT hTU
      exact ⟨S, hST, (ground hS).2⟩
    · obtain ⟨S', hS', h⟩ := below S hS.1 hS.2.1
      exact h.eq_or_ssubset.elim (· ▸ hS') fun hlt => absurd (ground hS').2.1 (hS.2.2 S' hlt)
  · rintro ⟨hc, rfl⟩
    refine ⟨Set.Subset.antisymm (fun E ⟨S, hS, hE⟩ => ⟨S, ⟨hS.1, hS.2.1⟩, hE⟩) ?_, fun 𝓑' h he => ?_⟩
    · rintro E ⟨T, hT, hE⟩
      obtain ⟨S, hST, hS⟩ := hc T hT.1 hT.2
      exact ⟨S, ⟨hST.trans hT.1, hS⟩, hST.trans hE⟩
    · refine h.not_subset fun S hS => ?_
      obtain ⟨S', hS', hs⟩ := he.symm.subset ⟨S, hS, subset_rfl⟩
      exact hs.eq_or_ssubset.elim (· ▸ hS') fun hlt => absurd (h.subset hS').2.1 (hS.2.2 S' hlt)

end Cascade.Withdrawal
