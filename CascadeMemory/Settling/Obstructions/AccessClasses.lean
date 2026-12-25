import CascadeMemory.Settling.Obstructions.AccessWitnessExactness

/-!
# Obstructions one access class at a time

Situations that the accessible tests `A` do not tell apart form a class.  Restricting a demand to a class keeps its
obstructions, and with a response available these are the minimal A-obstructions inside the class
(`minimal_aObstruction_image_iff`).  The witness size under access is the largest one over the classes
(`kWitnessedOn_inseparable_iff`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Obstructions.AccessWitness

open _root_.Inquiry.Resolution Inquiry.Issues.ObstructionBreaking Inquiry.Issues.MentionSome
open Function (Injective)

variable {X X' Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι}

theorem image_mem_mentionSome_iff (f : X' → X) (S : Set X') :
    f '' S ∈ mentionSome R ↔ S ∈ mentionSome fun x => R (f x) := by
  simp [mentionSome]

theorem isObstruction_image_iff {f : X' → X} (hf : Injective f) (S : Set X') :
    IsObstruction (mentionSome R) (f '' S) ↔ IsObstruction (mentionSome fun x => R (f x)) S := by
  refine and_congr (not_congr (image_mem_mentionSome_iff f S)) ⟨fun h T hT => ?_, fun h T hT => ?_⟩
  · exact (image_mem_mentionSome_iff f T).1 (h _ (hf.image_strictMono hT))
  · obtain ⟨T, -, rfl⟩ := Set.subset_image_iff.1 hT.subset
    exact (image_mem_mentionSome_iff f T).2
        (h T ⟨(Set.image_subset_image_iff hf).1 hT.1, fun k => hT.2 (Set.image_mono k)⟩)

theorem minimal_aObstruction_image_iff [Nonempty Y] {C : Set X} (hC : Inseparable t A C) (S : Set C) :
    Minimal (IsAObstruction R t A) (Subtype.val '' S) ↔ IsObstruction (mentionSome fun x : C => R x) S := by
  rw [minimal_aObstruction_iff, isObstruction_image_iff Subtype.val_injective]
  exact and_iff_right (Inseparable.mono hC (Subtype.coe_image_subset C S))

theorem kWitnessedOn_inseparable_iff (k : ℕ) :
    KWitnessedOn k (mentionSome R) (Inseparable t A) ↔
      ∀ a, KWitnessed k (mentionSome fun x : {x // ∀ i ∈ A, t i x = t i a} => R x) := by
  constructor
  · intro h a Γ hΓ
    refine (image_mem_mentionSome_iff _ Γ).1 (h _ ?_ fun T hT hk => ?_)
    · rintro i hi _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
      exact (x.2 i hi).trans (y.2 i hi).symm
    · obtain ⟨T, hTΓ, rfl⟩ := Set.subset_image_iff.1 hT
      exact (image_mem_mentionSome_iff _ T).2 (hΓ T hTΓ (Subtype.val_injective.encard_image T ▸ hk))
  · intro h Γ hΓ hs
    obtain rfl | ⟨a, ha⟩ := Γ.eq_empty_or_nonempty
    · exact hs ∅ subset_rfl (by simp)
    have e : Subtype.val '' {x : {x // ∀ i ∈ A, t i x = t i a} | x.1 ∈ Γ} = Γ :=
      Set.Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx) fun x hx => ⟨⟨x, fun i hi => hΓ i hi x hx a ha⟩, hx, rfl⟩
    refine e ▸ (image_mem_mentionSome_iff _ _).2 (h a _ fun T hT hk => (image_mem_mentionSome_iff _ T).1 (hs _ ?_ ?_))
    · rintro _ ⟨x, hx, rfl⟩; exact hT hx
    · rwa [Subtype.val_injective.encard_image]

end Cascade.Settling.Obstructions.AccessWitness
