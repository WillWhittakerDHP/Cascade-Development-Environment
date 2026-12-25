import Cascade.Language.Basic

/-!
# Formulas pulled back along a definable interpretation

Suppose each situation has an interpretation `I ω` of one signature and an interpretation `J ω` of another on the same
elements and names, and one formula for each sort and each relation atom of the second signature defines it from the
first in every situation.  Then every formula of the second signature is equivalent, in all situations and at all
assignments, to one formula of the first (`exists_sat_iff_of_definable`).  A sort may be read as any definable part of a
sort.  So no sentence about what is defined separates two situations which the first signature does not.
-/

set_option autoImplicit false

namespace Cascade.Language

theorem exists_sat_iff_of_definable {σ τ : Signature} {Ω : Type*} {E : Ω → Type} (I : ∀ ω, Interp σ (E ω))
    (J : ∀ ω, Interp τ (E ω)) (hc : ∀ ω, (J ω).const = (I ω).const)
    (hd : ∀ (s : τ.sort) (x : ℕ), ∃ (a : σ.sort) (δ : Formula σ), ∀ ω ρ e,
      e ∈ (J ω).dom s ↔ e ∈ (I ω).dom a ∧ sat (I ω) (Function.update ρ x (some e)) δ)
    (hr : ∀ r ts, ∃ δ : Formula σ, ∀ ω ρ, sat (I ω) ρ δ ↔ sat (J ω) ρ (.rel r ts)) (φ : Formula τ) :
    ∃ ψ : Formula σ, ∀ ω ρ, sat (I ω) ρ ψ ↔ sat (J ω) ρ φ := by
  induction φ with
  | tt => exact ⟨.tt, fun _ _ => Iff.rfl⟩
  | ff => exact ⟨.ff, fun _ _ => Iff.rfl⟩
  | not φ h => obtain ⟨a, h⟩ := h; exact ⟨.not a, fun ω ρ => not_congr (h ω ρ)⟩
  | and φ ψ h k => obtain ⟨⟨a, h⟩, b, k⟩ := And.intro h k; exact ⟨.and a b, fun ω ρ => and_congr (h ω ρ) (k ω ρ)⟩
  | or φ ψ h k => obtain ⟨⟨a, h⟩, b, k⟩ := And.intro h k; exact ⟨.or a b, fun ω ρ => or_congr (h ω ρ) (k ω ρ)⟩
  | rel r ts => exact hr r ts
  | eq t u =>
    have e (ω ρ) (t : Term) : t.eval (J ω) ρ = t.eval (I ω) ρ := by cases t <;> simp [Term.eval, hc]
    exact ⟨.eq t u, fun ω ρ => by simp only [sat, e]⟩
  | ex x s φ h =>
    obtain ⟨⟨ψ, h⟩, a, δ, hδ⟩ := And.intro h (hd s x)
    exact ⟨.ex x a (.and δ ψ), fun ω ρ => by simp only [sat, h, hδ ω ρ, and_assoc]⟩
  | all x s φ h =>
    obtain ⟨⟨ψ, h⟩, a, δ, hδ⟩ := And.intro h (hd s x)
    exact ⟨.all x a (.or (.not δ) ψ), fun ω ρ => by simp only [sat, h, hδ ω ρ, and_imp, ← imp_iff_not_or]⟩

end Cascade.Language
