import CascadeMemory.Observation.Views.CommonInformation
import CascadeMemory.Observation.Filtering.Counterexamples
import CascadeMemory.Inquiry.EvidenceRestriction.ComponentInterface
import Mathlib.Order.Setoid.Basic

/-!
# Components of cases and the join of the two readings

Two cases have one incidence component exactly when they are joined by steps that each keep the inside or the
outside value (`K_eq_iff`).  So the components are the classes of the join interface
(`Form.Glue.JoinInterface.joinSetoid`) and of the links of a case family (`K_eq_iff_link`), and depend only on which
cases share a value (`K_comp_iff`).  They are also the components of the incidence relation,
`Inquiry.EvidenceRestriction.StableDescent.insideComp` (`K_eq_iff_insideComp`).

The zigzag condition holds exactly when the interface determines the component (`zigzag_iff_determines_K`).  In
the family `Filtering.Counterexamples.ell` of three of the four corners of a square all cases have one component
(`ell_one_component`), so every common label is constant, though the fourth corner is not realized.
-/

set_option autoImplicit false

namespace Cascade.Observation.Views.CommonInformation

open Cascade.Assembly
open Inquiry.EvidenceRestriction.StableDescent (insideComp retainsComp_iff_ifaceDet)
open Inquiry.EvidenceRestriction.StableDescent.Bridge (incidence zigzag_iff_retainsComp)

section Cases
variable {Case A B : Type} {inside : Case → A} {outside : Case → B}

theorem K_eq_iff {c c' : Case} :
    K inside outside c = K inside outside c' ↔ (Setoid.ker inside ⊔ Setoid.ker outside) c c' := by
  constructor
  · let r := Setoid.ker inside ⊔ Setoid.ker outside
    have hi : ∀ {a b}, inside a = inside b → r a b := fun h => le_sup_left (a := Setoid.ker inside) h
    have ho : ∀ {a b}, outside a = outside b → r a b := fun h => le_sup_right (b := Setoid.ker outside) h
    intro h
    -- the class of a case is readable from either value
    obtain ⟨e, he, h'⟩ := (congrFun (interface_determined_by_K inside outside
      (fun c d => ∃ e, inside e = inside c ∧ r e d)
      ⟨fun a d => ∃ e, inside e = a ∧ r e d, fun b d => ∃ e, outside e = b ∧ r e d, fun c => ⟨rfl, funext fun d =>
        propext ⟨fun ⟨e, he, h⟩ => ⟨c, rfl, r.trans (hi he.symm) h⟩,
          fun ⟨e, he, h⟩ => ⟨c, rfl, r.trans (ho he.symm) h⟩⟩⟩⟩ h) c').mpr ⟨c', rfl, r.refl _⟩
    exact r.trans (hi he.symm) h'
  · exact fun h => (sup_le (c := Setoid.ker (K inside outside))
      (fun a b (e : inside a = inside b) => congrArg (fun x => Quot.mk _ (Sum.inl x)) e)
      (fun a b (e : outside a = outside b) => by
        rw [Setoid.ker_def, K_eq_outside, K_eq_outside, e])) h

theorem K_eq_iff_insideComp {R : A → B → Prop} (hR : ∀ a b, R a b ↔ ∃ c, inside c = a ∧ outside c = b)
    {c c' : Case} : K inside outside c = K inside outside c' ↔
      insideComp R (inside c) = insideComp R (inside c') := by
  obtain rfl : R = fun a b => ∃ c, inside c = a ∧ outside c = b := funext₂ fun a b => propext (hR a b)
  exact Iff.rfl

theorem determines_outside_iff {L : Type} (q : A → L) :
    Function.FactorsThrough (fun c => q (inside c)) outside ↔
      Function.FactorsThrough (fun c => q (inside c)) (K inside outside) :=
  ⟨fun h _ _ e => (sup_le (c := Setoid.ker fun c => q (inside c))
      (fun _ _ (e : inside _ = inside _) => congrArg q e) (fun _ _ e => h e)) (K_eq_iff.1 e),
    fun h _ _ e => h (by rw [K_eq_outside, K_eq_outside, e])⟩

theorem K_comp_iff {A' B' : Type} {i : A → A'} {j : B → B'}
    (hi : ∀ c c', i (inside c) = i (inside c') → inside c = inside c')
    (hj : ∀ c c', j (outside c) = j (outside c') → outside c = outside c') {c c' : Case} :
    K (i ∘ inside) (j ∘ outside) c = K (i ∘ inside) (j ∘ outside) c' ↔
      K inside outside c = K inside outside c' := by
  have h₁ : Setoid.ker (i ∘ inside) = Setoid.ker inside := Setoid.ext fun a b => ⟨hi a b, congrArg i⟩
  have h₂ : Setoid.ker (j ∘ outside) = Setoid.ker outside := Setoid.ext fun a b => ⟨hj a b, congrArg j⟩
  rw [K_eq_iff, K_eq_iff, h₁, h₂]

end Cases

section Family
variable {M X Y I : Type} {Γ : Set M} (S : PreSurgery Γ X Y I)

theorem K_eq_iff_link (m m' : Γ) :
    K (fun c : Γ => S.ins c) (fun c : Γ => S.out c) m = K (fun c : Γ => S.ins c) (fun c : Γ => S.out c) m' ↔
      Relation.EqvGen (Surgery.Zigzag.Link S) m m' := by
  constructor
  · intro h
    have hle : Setoid.ker (fun c : Γ => S.ins c) ⊔ Setoid.ker (fun c : Γ => S.out c) ≤
        (Relation.EqvGen.setoid (Surgery.Zigzag.Link S)).comap Subtype.val :=
      sup_le (fun a b e => Relation.EqvGen.rel _ _ ⟨a.2, b.2, .inl e⟩)
        fun a b e => Relation.EqvGen.rel _ _ ⟨a.2, b.2, .inr e⟩
    exact hle (K_eq_iff.1 h)
  · refine Filtering.Counterexamples.const_of_eqvGen S (fun x => Quot.mk _ (Sum.inl x)) fun a ha b hb e => ?_
    exact (K_eq_outside (fun c : Γ => S.ins c) (fun c : Γ => S.out c) ⟨a, ha⟩).trans
      ((congrArg (fun y => Quot.mk _ (Sum.inr y)) e).trans (K_eq_outside _ _ (⟨b, hb⟩ : Γ)).symm)

theorem zigzag_iff_determines_K :
    Surgery.Zigzag.Zigzag S ↔
      Function.FactorsThrough (K (fun c : Γ => S.ins c) (fun c : Γ => S.out c)) fun m : Γ => S.ι (S.ins m) := by
  have hR : ∀ x y, incidence S x y ↔ ∃ c : Γ, S.ins c = x ∧ S.out c = y := fun _ _ =>
    ⟨fun ⟨m, hm, h⟩ => ⟨⟨m, hm⟩, h⟩, fun ⟨m, h⟩ => ⟨m, m.2, h⟩⟩
  rw [zigzag_iff_retainsComp, retainsComp_iff_ifaceDet]
  constructor
  · exact fun h m m' e => (K_eq_iff_insideComp hR).2
      (h _ _ _ _ ((hR _ _).2 ⟨m, rfl, rfl⟩) ((hR _ _).2 ⟨m', rfl, rfl⟩) e)
  · rintro h x x' y y' hx hx' e
    obtain ⟨m, rfl, rfl⟩ := (hR _ _).1 hx
    obtain ⟨m', rfl, rfl⟩ := (hR _ _).1 hx'
    exact (K_eq_iff_insideComp hR).1 (h e)

end Family

open Filtering.Counterexamples in
theorem ell_one_component (c c' : ell) :
    K (fun c : ell => ellS.ins c) (fun c : ell => ellS.out c) c = K _ _ c' :=
  (zigzag_iff_determines_K ellS).1 ell_zigzag rfl

end Cascade.Observation.Views.CommonInformation
