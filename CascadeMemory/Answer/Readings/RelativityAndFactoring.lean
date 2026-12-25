import Cascade.Answer.Readings

/-!
# Relative readings that factor through an observation

A relative reading uniform through `π` exists exactly when each fibre of `π` in the stratum has one meaning that is
within the contract at all its members (`exists_relative_factors_iff`).  Relativity itself is factorization through some
map only when the contract excludes nothing on the stratum (`within_of_relative_iff_factorsThrough`), since a constant
reading factors through every map.
-/

set_option autoImplicit false

namespace Cascade.Answer.Readings.Space

variable {X Sig A : Type}

theorem exists_relative_factors_iff (S : Space X Sig A) {Y : Type} (π : X → Y) :
    (∃ M, S.Relative M ∧ Factors π M) ↔ ∀ y, ∃ σ, ∀ x, S.base x → π x = y → S.within x σ := by
  constructor
  · rintro ⟨M, hM, g, hg⟩ y
    exact ⟨g y, fun x hx e => e ▸ hg x ▸ hM x hx⟩
  · intro h
    choose g hg using h
    exact ⟨fun x => g (π x), fun x hx => hg _ x hx rfl, g, fun _ => rfl⟩

theorem within_of_relative_iff_factorsThrough (S : Space X Sig A) {Z : Type} {f : X → Z}
    (h : ∀ M : X → Sig, S.Relative M ↔ Function.FactorsThrough M f) {x : X} (hx : S.base x) (σ : Sig) :
    S.within x σ :=
  (h fun _ => σ).2 (fun _ _ _ => rfl) x hx

end Cascade.Answer.Readings.Space
