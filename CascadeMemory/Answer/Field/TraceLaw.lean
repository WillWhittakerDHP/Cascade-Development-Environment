import CascadeMemory.Answer.Field.LawCharacterization

/-!
# Functionals that obey the trace law

A functional assigning a set of answers to every family and question, and obeying the trace law, is fixed by what
it does to sets of answers under the identity question.  So it obeys locality, and it is the answer field exactly
when it preserves arbitrary unions of answer sets and fixes one-answer sets.
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.LawCharacterization
open Cascade.Answer

variable {Φ : ∀ {M A : Type}, Set M → (M → A) → Set A}

theorem eq_image_id_of_trace
    (h : ∀ {M' M A : Type} (Γ : Set M') (τ : M' → M) (q : M → A), Φ Γ (q ∘ τ) = Φ (τ '' Γ) q)
    {M A : Type} (Γ : Set M) (q : M → A) : Φ Γ q = Φ (q '' Γ) id := h Γ q id

theorem eq_field_iff_of_trace
    (h : ∀ {M' M A : Type} (Γ : Set M') (τ : M' → M) (q : M → A), Φ Γ (q ∘ τ) = Φ (τ '' Γ) q) :
    (∀ {M A : Type} (Γ : Set M) (q : M → A), Φ Γ q = Field Γ q) ↔
      ∀ A : Type, (∀ 𝒮 : Set (Set A), Φ (⋃₀ 𝒮) id = ⋃ S ∈ 𝒮, Φ S id) ∧ ∀ a : A, Φ {a} id = {a} := by
  constructor
  · intro hΦ A
    exact ⟨((field_iff fun S : Set A => Φ S id).2 ⟨id, fun S => hΦ S id⟩).1, fun a => by simp [hΦ, Field]⟩
  · intro hA M A Γ q
    obtain ⟨r, hr⟩ := (field_iff fun S : Set A => Φ S id).1 ⟨(hA A).1, fun a => ⟨a, (hA A).2 a⟩⟩
    have hid : r = id := funext fun a => by simpa [Field, (hA A).2 a, eq_comm] using hr {a}
    rw [eq_image_id_of_trace h, hr, hid, id_eq, Field]

end Cascade.Answer.Field.LawCharacterization
