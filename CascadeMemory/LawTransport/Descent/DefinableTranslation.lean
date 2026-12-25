import CascadeMemory.LawTransport.Descent.Basic

/-!
# Translation into a supplied language of coarse descriptions

Let `𝓛` be the coarse sets that a supplied language defines, closed under finite unions and intersections.  A law has a
truth-preserving translation in `𝓛` along `f` throughout `Γ` iff finitely many sets of `𝓛` suffice as tests: a case of
`Γ` that passes every test some lawful case of `Γ` passes is lawful (`definable_descends_iff`).  With `f` the identity
the criterion says which subsets of `Γ` the language cuts out of it.  If `𝓛` is also closed under complements, adding
the complements of the tests makes the condition invariance under equal test results.
-/

set_option autoImplicit false

namespace Cascade.LawTransport

open Set

variable {X Y : Type*} {𝓛 : Set (Set Y)}

theorem definable_descends_iff (h0 : ∅ ∈ 𝓛) (h1 : univ ∈ 𝓛) (hi : ∀ S ∈ 𝓛, ∀ T ∈ 𝓛, S ∩ T ∈ 𝓛)
    (hu : ∀ S ∈ 𝓛, ∀ T ∈ 𝓛, S ∪ T ∈ 𝓛) (Γ : Set X) (f : X → Y) (L : Set X) :
    (∃ S ∈ 𝓛, ∀ x ∈ Γ, x ∈ L ↔ f x ∈ S) ↔ ∃ F : Set (Set Y), F.Finite ∧ F ⊆ 𝓛 ∧
      ∀ x ∈ Γ, x ∈ L → ∀ y ∈ Γ, (∀ t ∈ F, f x ∈ t → f y ∈ t) → y ∈ L := by
  constructor
  · rintro ⟨S, hS, h⟩
    exact ⟨{S}, finite_singleton S, by simpa, fun x hx hL y hy ht => (h y hy).2 (ht S rfl ((h x hx).1 hL))⟩
  · rintro ⟨F, hF, hF𝓛, h⟩
    have inter (G : Set (Set Y)) (hG : G.Finite) : G ⊆ 𝓛 → ⋂₀ G ∈ 𝓛 := by
      induction G, hG using Set.Finite.induction_on with
      | empty => simpa
      | insert _ _ ih => rw [insert_subset_iff, sInter_insert]; exact fun h => hi _ h.1 _ (ih h.2)
    have union (G : Set (Set Y)) (hG : G.Finite) : G ⊆ 𝓛 → ⋃₀ G ∈ 𝓛 := by
      induction G, hG using Set.Finite.induction_on with
      | empty => simpa
      | insert _ _ ih => rw [insert_subset_iff, sUnion_insert]; exact fun h => hu _ h.1 _ (ih h.2)
    refine ⟨⋃₀ ((fun x => ⋂₀ {t ∈ F | f x ∈ t}) '' (Γ ∩ L)), union _ ?_ ?_, fun y hy => ⟨fun hL => ?_, ?_⟩⟩
    · exact (hF.finite_subsets.image sInter).subset (image_subset_iff.2 fun x _ => ⟨_, sep_subset .., rfl⟩)
    · rintro _ ⟨x, -, rfl⟩
      exact inter _ (hF.subset (sep_subset ..)) ((sep_subset ..).trans hF𝓛)
    · exact ⟨_, ⟨y, ⟨hy, hL⟩, rfl⟩, fun t ht => ht.2⟩
    · rintro ⟨_, ⟨x, ⟨hx, hL⟩, rfl⟩, hy'⟩
      exact h x hx hL y hy fun t ht hxt => hy' t ⟨ht, hxt⟩

end Cascade.LawTransport
