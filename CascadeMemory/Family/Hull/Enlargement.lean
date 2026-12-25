import CascadeMemory.Family.Hull.ResponseSets
import CascadeMemory.Inquiry.Issues.MentionSome

/-!
# The hull of a response field under enlargement

Whether a response is acceptable throughout a family of situations, and whether it is acceptable somewhere in it, are
together all that has to be kept to answer the same two questions after every enlargement of the family
(`enlargement_iff`). Over all responses this is the hull of the response field (`hull_enlargement_iff`). Whether one
response serves the whole enlarged family needs only the responses acceptable throughout the original one
(`mentionSome_union_congr`), and needs all of them when the situations are all the sets of responses
(`mentionSome_mem_enlargement_iff`). Under restriction the hull does not suffice
(`Limits.Restriction.hull_does_not_update`).
-/

set_option autoImplicit false

namespace Cascade.Family.Hull.ResponseSets
open _root_.Organization.Incidence _root_.Inquiry.Resolution Inquiry.Issues.MentionSome

variable {M A : Type} (R : M → A → Prop) {Γ Γ' : Set M}

theorem enlargement_iff (a : A) :
    (∀ D, (a ∈ up R (Γ ∪ D) ↔ a ∈ up R (Γ' ∪ D)) ∧ (a ∈ exImg R (Γ ∪ D) ↔ a ∈ exImg R (Γ' ∪ D))) ↔
      (a ∈ up R Γ ↔ a ∈ up R Γ') ∧ (a ∈ exImg R Γ ↔ a ∈ exImg R Γ') := by
  refine ⟨fun h => by simpa using h ∅, fun h D => ?_⟩
  have hu (Γ : Set M) : a ∈ up R (Γ ∪ D) ↔ a ∈ up R Γ ∧ a ∈ up R D := Set.union_subset_iff
  simp only [hu, exImg_union, Set.mem_union, h.1, h.2, and_self]

theorem hull_enlargement_iff :
    (∀ D, hull (respField R (Γ ∪ D)) = hull (respField R (Γ' ∪ D))) ↔
      hull (respField R Γ) = hull (respField R Γ') := by
  refine ⟨fun h => by simpa using h ∅, fun h D => ?_⟩
  simp only [respField, Set.image_union] at h ⊢
  exact hull_gc.l_sup.trans ((congrArg (· ⊔ _) h).trans hull_gc.l_sup.symm)

theorem mentionSome_union_congr (h : up R Γ = up R Γ') (D : Set M) :
    Γ ∪ D ∈ mentionSome R ↔ Γ' ∪ D ∈ mentionSome R := by
  have hu (Γ : Set M) : up R (Γ ∪ D) = up R Γ ∩ up R D := Set.ext fun _ => Set.union_subset_iff
  rw [mem_mentionSome_iff_up_nonempty, mem_mentionSome_iff_up_nonempty, hu, hu, h]

theorem mentionSome_mem_enlargement_iff {Γ Γ' : Set (Set A)} :
    (∀ D, Γ ∪ D ∈ mentionSome (fun S a => a ∈ S) ↔ Γ' ∪ D ∈ mentionSome (fun S a => a ∈ S)) ↔
      up (fun (S : Set A) a => a ∈ S) Γ = up (fun S a => a ∈ S) Γ' := by
  have key {Γ Γ' : Set (Set A)}
      (h : ∀ D, Γ ∪ D ∈ mentionSome (fun S a => a ∈ S) → Γ' ∪ D ∈ mentionSome (fun S a => a ∈ S)) :
      up (fun (S : Set A) a => a ∈ S) Γ ⊆ up (fun S a => a ∈ S) Γ' := fun a ha => by
    obtain ⟨b, hb⟩ := h {{a}} ⟨a, fun S hS => hS.elim (fun h => ha h) fun h => h ▸ Set.mem_singleton a⟩
    exact (hb _ (.inr rfl) : b = a) ▸ fun S hS => hb S (.inl hS)
  exact ⟨fun h => (key fun D => (h D).1).antisymm (key fun D => (h D).2), mentionSome_union_congr _⟩

end Cascade.Family.Hull.ResponseSets
