import CascadeMemory.Withdrawal.FollowUps.Referent

/-!
# Interchangeable replies on a complete catalogue

Two replies are interchangeable exactly when their follow-ups have the same supports for Yes and the same for No, on any
catalogue that is minimal-ground complete for the Yes and the No of both follow-ups; a finite one always is
(`minComplete_of_finite`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.FollowUps.Referent

open Cascade.Support

theorem interch_iff_supports_of_minComplete {M A P : Type} {base : Set M} {prem : P → M → Prop} {C : Set P}
    {Q : A → M → Prop} {a b : A}
    (hYa : MinComplete (Excluding base prem (Q a) {False}) C)
    (hYb : MinComplete (Excluding base prem (Q b) {False}) C)
    (hNa : MinComplete (Excluding base prem (fun m => ¬ Q a m) {False}) C)
    (hNb : MinComplete (Excluding base prem (fun m => ¬ Q b m) {False}) C) :
    Interch base prem C Q a b ↔
      (∀ S, IsSupport base prem (Q a) {False} C S ↔ IsSupport base prem (Q b) {False} C S) ∧
      (∀ S, IsSupport base prem (fun m => ¬ Q a m) {False} C S ↔
        IsSupport base prem (fun m => ¬ Q b m) {False} C S) := by
  have key {q₁ q₂ : M → Prop} (h₁ : MinComplete (Excluding base prem q₁ {False}) C)
      (h₂ : MinComplete (Excluding base prem q₂ {False}) C) :
      (∀ S ⊆ C, Excludes base prem q₁ {False} S ↔ Excludes base prem q₂ {False} S) ↔
        ∀ S, IsSupport base prem q₁ {False} C S ↔ IsSupport base prem q₂ {False} C S :=
    ⟨isSupport_congr, fun h S hS => by simp only [excludes_sub_iff h₁ hS, excludes_sub_iff h₂ hS, h]⟩
  rw [interch_iff_grounds, YesG, YesG, NoG, NoG, Dset_eq_iff_excludes, Dset_eq_iff_excludes]
  exact and_congr (key hYa hYb) (key hNa hNb)

end Cascade.Withdrawal.FollowUps.Referent
