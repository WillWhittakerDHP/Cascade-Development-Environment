import CascadeMemory.Organization.Correspondence.AssemblyOrder
import CascadeMemory.Organization.Correspondence.ClosureLaw

/-!
# Closure and the order of assembly and redescription

Two laws for when closing after redescribing the parts and assembling agrees with closing the assembly and then
redescribing.  Under covering the reverse inclusion always holds (`transR_tc_le`).

* `sum_tc_exact_iff`: two parts `X`, `Y` with steps inside them and links across, in both directions, form one
  relation on `X ⊕ Y`, redescribed along `Sum.LiftRel C₁ C₂`.  Redescribing it is the same as redescribing each part
  and the links and then assembling (`transR_liftRel`).  Closure is exact exactly when the exchange through
  co-participation in `C₁` or in `C₂` holds, if both cover.  For parts on one carrier, redescription along a single
  correspondence preserves unions (`transR_or`), so `transR_tc_exact_iff` at the union is the law.
* `comp3_tc_exact_iff`: a composite of three parts, redescribed part by part.  If the three correspondences cover,
  closure is exact exactly when two exchanges hold: one step through the two middle co-participations, and the
  closure law of the assembled relation.
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.ClosureLaw
open Cascade.Relational _root_.Organization.Incidence _root_.Organization.Correspondence
open Relation AssemblyOrder Cascade.Organization.Correspondence.CoParticipation

theorem shareW_liftRel {X Y X' Y' : Type} (C₁ : X → X' → Prop) (C₂ : Y → Y' → Prop) :
    ShareW (Sum.LiftRel C₁ C₂) = Sum.LiftRel (ShareW C₁) (ShareW C₂) := by
  ext (a | a) (b | b) <;> simp [ShareW]

theorem transR_liftRel {X Y X' Y' : Type} (C₁ : X → X' → Prop) (C₂ : Y → Y' → Prop) (R : X ⊕ Y → X ⊕ Y → Prop) :
    transR (Sum.LiftRel C₁ C₂) R = Sum.elim
      (fun x' => Sum.elim (tH C₁ C₁ (fun x y => R (.inl x) (.inl y)) x') (tH C₁ C₂ (fun x y => R (.inl x) (.inr y)) x'))
      (fun x' => Sum.elim (tH C₂ C₁ (fun x y => R (.inr x) (.inl y)) x')
        (tH C₂ C₂ (fun x y => R (.inr x) (.inr y)) x')) := by
  ext (a | a) (b | b) <;> simp [transR, tH]

theorem transR_or {A B : Type} (C : A → B → Prop) (R S : A → A → Prop) :
    transR C (fun a a' => R a a' ∨ S a a') = fun x y => transR C R x y ∨ transR C S x y := by
  ext x y
  simp only [transR, and_or_left, exists_or]

theorem sum_tc_exact_iff {X Y X' Y' : Type} {C₁ : X → X' → Prop} {C₂ : Y → Y' → Prop}
    (h₁ : Organization.Grain.Covers C₁) (h₂ : Organization.Grain.Covers C₂) {R : X ⊕ Y → X ⊕ Y → Prop} :
    (∀ x y, TransGen (transR (Sum.LiftRel C₁ C₂) R) x y → transR (Sum.LiftRel C₁ C₂) (TransGen R) x y) ↔
      ExchangeVia (LeftF (Sum.LiftRel C₁ C₂) (TransGen R)) (Sum.LiftRel (ShareW C₁) (ShareW C₂))
        (RightF (Sum.LiftRel C₁ C₂) R) (transR (Sum.LiftRel C₁ C₂) (TransGen R)) := by
  rw [← shareW_liftRel]
  refine transR_tc_exact_iff fun a => ?_
  rcases a with a | a
  · exact (h₁ a).imp' _ fun _ => .inl
  · exact (h₂ a).imp' _ fun _ => .inr

theorem comp3_tc_exact_iff {A B : Type} {C Cv Cw : A → B → Prop} (hC : Organization.Grain.Covers C)
    (hv : Organization.Grain.Covers Cv) (hw : Organization.Grain.Covers Cw) {P Q S : A → A → Prop} :
    (∀ x z, TransGen (comp (comp (tH C Cv P) (tH Cv Cw Q)) (tH Cw C S)) x z →
        transR C (TransGen (comp (comp P Q) S)) x z) ↔
      ExchangeVia (comp (comp (LeftF C P) (ShareW Cv)) Q) (ShareW Cw) (RightF C S)
          (transR C (TransGen (comp (comp P Q) S))) ∧
        ExchangeVia (LeftF C (TransGen (comp (comp P Q) S))) (ShareW C) (RightF C (comp (comp P Q) S))
          (transR C (TransGen (comp (comp P Q) S))) := by
  rw [← transR_tc_exact_iff hC]
  constructor
  · intro h
    refine ⟨?_, fun x z hxz => h x z (TransGen.mono ?_ _ _ hxz)⟩
    · rintro x z ⟨c', ⟨c, ⟨b', ⟨b, ⟨a, ha, hp⟩, v, hb, hb'⟩, hq⟩, w, hc, hc'⟩, d, hs, hd⟩
      exact h x z (.single ⟨w, ⟨v, ⟨a, b, ha, hb, hp⟩, b', c, hb', hc, hq⟩, c', d, hc', hd, hs⟩)
    · rintro x z ⟨a, d, ha, hd, c, ⟨b, hp, hq⟩, hs⟩
      obtain ⟨v, hv⟩ := hv b
      obtain ⟨w, hw⟩ := hw c
      exact ⟨w, ⟨v, ⟨a, b, ha, hv, hp⟩, b, c, hv, hw, hq⟩, c, d, hw, hd, hs⟩
  · rintro ⟨h1, h2⟩ x z hxz
    have step : ∀ x z, comp (comp (tH C Cv P) (tH Cv Cw Q)) (tH Cw C S) x z →
        TransGen (transR C (comp (comp P Q) S)) x z := by
      rintro x z ⟨w, ⟨v, ⟨a, b, ha, hb, hp⟩, b', c, hb', hc, hq⟩, c', d, hc', hd, hs⟩
      exact transR_tc_le hC (h1 x z ⟨c', ⟨c, ⟨b', ⟨b, ⟨a, ha, hp⟩, v, hb, hb'⟩, hq⟩, w, hc, hc'⟩, d, hs, hd⟩)
    exact h2 x z (TransGen.lift' id step _ _ hxz)

end Cascade.Organization.Correspondence.ClosureLaw
