import CascadeMemory.Reference.Presentations.AvailableMeanings

/-!
# Reading a dependent family at one organization, and without statuses

Restricted to one organization, a dependent family has the field of an ordinary family of that organization's
configurations (`field_restrict_organization`).  The question whose answers are the values and *inapplicable* has an
answer in every admitted case exactly when no admitted case lacks a meaning (`exists_ordinary_iff`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Presentations.DependentCarrier
open Cascade.Answer Cascade.Family

variable {P : Pres} {A : Type}

theorem field_restrict_organization (Γ : Set P.Case) (o : P.O) (q : P.Case → A) :
    Field (restrict Γ fun x => x.1 = o) q = Field {f : P.Cfg o | (⟨o, f⟩ : P.Case) ∈ Γ} fun f => q ⟨o, f⟩ := by
  ext a
  constructor
  · rintro ⟨⟨_, f⟩, ⟨hf, rfl⟩, rfl⟩
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨o, f⟩, ⟨hf, rfl⟩, rfl⟩

theorem exists_ordinary_iff (Γ : Set P.Case) (q : IQ P A) :
    (∃ g : P.Case → Option A, ∀ x ∈ Γ, q.eval x = (g x).elim .inapplicable .value) ↔
      Status.uninterpreted ∉ Field Γ q.eval := by
  constructor
  · rintro ⟨g, hg⟩ ⟨x, hx, e⟩
    rw [hg x hx] at e
    cases h : g x <;> simp [h] at e
  · refine fun h => ⟨fun x => (q.interp x.1).bind (· x.2), fun x hx => ?_⟩
    cases hi : q.interp x.1 with
    | none => exact (h ((uninterpreted_mem_iff Γ q).2 ⟨x, hx, hi⟩)).elim
    | some f => cases hf : f x.2 <;> simp [IQ.eval, hi, hf]

end Cascade.Reference.Presentations.DependentCarrier
