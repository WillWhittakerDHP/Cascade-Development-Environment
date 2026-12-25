import Cascade.Answer.Field
import Cascade.Family

/-!
# Restricting one coordinate of a family

A situation is a pair: a physical account and a body of guidance.  A guidance act (`guidanceAct`) restricts a family of
situations by a condition on the guidance coordinate alone, a physical act (`physicalAct`) by one on the physical
coordinate alone.

* `fields_through_iff`: two families have the same answer field for every question that reads a situation only through
  a map `α` iff they have the same image under `α`.  So a guidance act leaves the answer field of every physical
  question unchanged iff it removes no physical account from the family, and the same holds for physical acts and
  questions about guidance.
* `rectangle_silent`: on a product of accounts and guidance, every guidance act that leaves some guidance standing
  removes no physical account.
* `rectangle_physical_silent`: the same for physical acts and guidance.
* `Examples.Correlated.guidance_act_changes_physics`: on a family that is not a product, a guidance act can settle a
  physical question.
* `fixed_guidance_settles`: when the physical account is known, fixing any guidance still open leaves it unchanged and
  settles every question about the pair, at the answer that guidance gives.  So a guidance act that removes no physical
  account can settle a question that reads both coordinates.
-/

namespace Cascade.Family.Restriction
open Cascade.Answer

variable {P G A : Type}

/-- Restrict a family by a condition on the guidance coordinate alone. -/
def guidanceAct (Γ : Set (P × G)) (g : G → Prop) : Set (P × G) := restrict Γ fun s => g s.2

/-- Restrict a family by a condition on the physical coordinate alone. -/
def physicalAct (Γ : Set (P × G)) (p : P → Prop) : Set (P × G) := restrict Γ fun s => p s.1

theorem guidanceAct_subset (Γ : Set (P × G)) (g : G → Prop) : guidanceAct Γ g ⊆ Γ := fun _ h => h.1

theorem fields_through_iff {M V : Type} (Γ Δ : Set M) (α : M → V) :
    (∀ (B : Type) (q : V → B), Field Δ (q ∘ α) = Field Γ (q ∘ α)) ↔ α '' Δ = α '' Γ := by
  simp only [Field.comp]; exact Field.eq_iff_forall

theorem rectangle_silent (S : Set P) (T : Set G) (g : G → Prop) (hg : ∃ t ∈ T, g t) :
    Prod.fst '' guidanceAct (S ×ˢ T) g = Prod.fst '' (S ×ˢ T) := by
  obtain ⟨t, ht, hgt⟩ := hg
  apply Set.Subset.antisymm
  · exact Set.image_mono (guidanceAct_subset _ g)
  · rintro _ ⟨⟨p, t'⟩, ⟨hp, -⟩, rfl⟩
    exact ⟨(p, t), ⟨⟨hp, ht⟩, hgt⟩, rfl⟩

theorem rectangle_physical_silent (S : Set P) (T : Set G) (p : P → Prop) (hp : ∃ s ∈ S, p s) :
    Prod.snd '' physicalAct (S ×ˢ T) p = Prod.snd '' (S ×ˢ T) := by
  obtain ⟨s, hs, hps⟩ := hp
  refine Set.Subset.antisymm (Set.image_mono fun _ (h : _ ∧ _) => h.1) ?_
  rintro _ ⟨⟨_, t⟩, ⟨-, ht⟩, rfl⟩
  exact ⟨(s, t), ⟨⟨hs, ht⟩, hps⟩, rfl⟩

theorem fixed_guidance_settles {P G A : Type} {Γ : Set (P × G)} {p : P} (hp : ∀ s ∈ Γ, s.1 = p) {g : G}
    (hg : (p, g) ∈ Γ) (q : P × G → A) :
    Prod.fst '' guidanceAct Γ (· = g) = Prod.fst '' Γ ∧ Field.Determined (guidanceAct Γ (· = g)) q (q (p, g)) := by
  refine ⟨(Set.image_mono (guidanceAct_subset Γ _)).antisymm ?_, ⟨_, hg, rfl⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, ⟨hg, rfl⟩, (hp s hs).symm⟩
  · rintro ⟨a, b⟩ ⟨hs, rfl⟩
    rw [show a = p from hp _ hs]

/-! ## Correlated account and guidance -/

namespace Examples.Correlated

/-- Physical account: built before (`false`) or after (`true`) a change of practice.  Guidance: which edition
applies, old (`false`) or new (`true`).  There are two situations: old building under the old edition,
new building under the new one. -/
def Γ : Set (Bool × Bool) := {s | s.1 = s.2}

theorem guidance_act_changes_physics :
    Field.Underdetermined Γ (id ∘ Prod.fst) ∧
      Field.Determined (guidanceAct Γ (fun e => e = true)) (id ∘ Prod.fst) true := by
  refine ⟨⟨(false, false), rfl, (true, true), rfl, by decide⟩, ⟨(true, true), rfl, rfl⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨h1, h2⟩
  have h1' : a = b := h1
  have h2' : b = true := h2
  show a = true
  rw [h1']; exact h2'

end Examples.Correlated

end Cascade.Family.Restriction
