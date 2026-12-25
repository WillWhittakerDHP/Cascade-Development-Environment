import Organization.Occurrence
import Organization.Lift
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# The counting theorem for span composition

Multiplicity, the cardinality of endpoint fibres, is the complete invariant of finite occurrence
structures (`Organization.Occurrence.iso_iff_mult`), and the image of the span composite is the
relational composite of the images (`Organization.Occurrence.img_spanComp`).  Multiplicities of
composites are counted by the matrix product:

* `mult ends : Matrix A B ℕ` is the matrix of the fibre cardinalities in `iso_iff_mult`;
* `mult_spanComp`: the multiplicity matrix of the span composite is the matrix product;
* `img_iff_mult_pos`: the image relation is the support of the multiplicity;
* `spanComp_isoOver`: isomorphism over the ends is preserved by span composition, without finiteness;
* `card_matchings_eq_permanent`: perfect matchings are counted by the permanent of the 0/1 matrix; they are the
  `Organization.Lift.Matching` on full sets (`matching_univ_iff`).

The image does not determine the composite up to isomorphism
(`Examples.SpanComposition.two_middles_same_img_not_iso`).
-/

namespace Cascade.Organization.Occurrence.SpanMultiplicity
open _root_.Organization.Occurrence

/-! ## The multiplicity matrix -/

section Mult
variable {O A B : Type} [Fintype O] [DecidableEq A] [DecidableEq B]

/-- The multiplicity matrix: entry `(a, b)` is the number of occurrences with endpoints `(a, b)`
(the fibre cardinality used in `Organization.Occurrence.iso_iff_mult`). -/
def mult (ends : O → A × B) : Matrix A B ℕ := fun a b => Fintype.card (fibre ends (a, b))

theorem mult_apply (ends : O → A × B) (a : A) (b : B) :
    mult ends a b = Fintype.card (fibre ends (a, b)) := rfl

theorem isoOver_iff_mult_eq {O' : Type} [Fintype O'] (ends : O → A × B) (ends' : O' → A × B) :
    IsoOver ends ends' ↔ mult ends = mult ends' := by
  rw [iso_iff_mult]
  constructor
  · intro h; funext a b; exact h (a, b)
  · rintro h ⟨a, b⟩; exact congrFun (congrFun h a) b

theorem img_iff_mult_pos (ends : O → A × B) (a : A) (b : B) :
    img ends a b ↔ 0 < mult ends a b := by
  rw [mult_apply, Fintype.card_pos_iff]
  constructor
  · rintro ⟨o, ho⟩; exact ⟨⟨o, ho⟩⟩
  · rintro ⟨⟨o, ho⟩⟩; exact ⟨o, ho⟩

end Mult

/-! ## The counting theorem for span composition -/

section Span
variable {O₁ O₂ A B C : Type} (e₁ : O₁ → A × B) (e₂ : O₂ → B × C)

/-- The fibre of the span composite over `(a, c)` decomposes over the middle endpoint. -/
def spanFibreEquiv (a : A) (c : C) :
    fibre (spanEnds e₁ e₂) (a, c) ≃ (Σ b : B, fibre e₁ (a, b) × fibre e₂ (b, c)) where
  toFun p := ⟨(e₁ p.val.val.1).2,
    ⟨p.val.val.1, Prod.ext (congrArg (Prod.fst : A × C → A) p.property) rfl⟩,
    ⟨p.val.val.2, Prod.ext p.val.property.symm (congrArg (Prod.snd : A × C → C) p.property)⟩⟩
  invFun
    | ⟨b, ⟨i, hi⟩, ⟨j, hj⟩⟩ =>
      ⟨⟨(i, j), (congrArg Prod.snd hi).trans (congrArg Prod.fst hj).symm⟩,
        Prod.ext (congrArg (Prod.fst : A × B → A) hi) (congrArg (Prod.snd : B × C → C) hj)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨b, ⟨i, hi⟩, ⟨j, hj⟩⟩
    have hb : (e₁ i).2 = b := congrArg Prod.snd hi
    subst b
    rfl

variable [Fintype O₁] [Fintype O₂] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem mult_spanComp : mult (spanEnds e₁ e₂) = mult e₁ * mult e₂ := by
  funext a c
  rw [Matrix.mul_apply, mult_apply, Fintype.card_congr (spanFibreEquiv e₁ e₂ a c),
    Fintype.card_sigma]
  simp only [Fintype.card_prod, mult_apply]

end Span

theorem spanComp_isoOver {O₁ O₂ O₁' O₂' A B C : Type}
    (e₁ : O₁ → A × B) (e₂ : O₂ → B × C) (e₁' : O₁' → A × B) (e₂' : O₂' → B × C)
    (h₁ : IsoOver e₁ e₁') (h₂ : IsoOver e₂ e₂') :
    IsoOver (spanEnds e₁ e₂) (spanEnds e₁' e₂') := by
  obtain ⟨φ₁, h1⟩ := h₁
  obtain ⟨φ₂, h2⟩ := h₂
  refine ⟨(φ₁.prodCongr φ₂).subtypeEquiv fun p => by simp [h1, h2], fun p => ?_⟩
  change ((e₁' (φ₁ p.1.1)).1, (e₂' (φ₂ p.1.2)).2) = ((e₁ p.1.1).1, (e₂ p.1.2).2)
  rw [h1, h2]

/-! ## Examples and boundary cases -/

namespace Examples.SpanComposition

theorem two_middles_mult :
    mult (spanEnds (fun i : Bool => ((), i)) (fun i : Bool => (i, ()))) () () = 2 := by
  rw [mult_spanComp, Matrix.mul_apply]
  simp only [mult_apply]
  decide

theorem two_middles_same_img_not_iso :
    (∀ a c, img (spanEnds (fun i : Bool => ((), i)) (fun i : Bool => (i, ()))) a c ↔
        img (fun _ : Unit => ((), ())) a c) ∧
      ¬ IsoOver (spanEnds (fun i : Bool => ((), i)) (fun i : Bool => (i, ())))
          (fun _ : Unit => ((), ())) := by
  refine ⟨fun a c => ⟨fun _ => ⟨(), rfl⟩, fun _ => ?_⟩, ?_⟩
  · exact ⟨⟨(true, true), rfl⟩, rfl⟩
  · rw [isoOver_iff_mult_eq]
    intro h
    have h2 := congrFun (congrFun h ()) ()
    rw [two_middles_mult, mult_apply] at h2
    revert h2; decide

end Examples.SpanComposition

/-! ## Matchings and the permanent -/

section Permanent
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem card_perm_eq_permanent (P : A → A → Prop) [∀ a a', Decidable (P a a')] :
    Fintype.card {σ : Equiv.Perm A // ∀ a, P a (σ a)} =
      Matrix.permanent (Matrix.of fun a a' => if P a a' then (1 : ℕ) else 0) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [Fintype.card_subtype]
  simp only [Finset.prod_boole, Finset.mem_univ, true_implies]
  rw [Finset.sum_boole]
  simp

theorem card_matchings_eq_permanent (R : A → B → Prop) [∀ a b, Decidable (R a b)] (e₀ : A ≃ B) :
    Fintype.card {f : A ≃ B // ∀ a, R a (f a)} =
      Matrix.permanent (Matrix.of fun a a' => if R a (e₀ a') then (1 : ℕ) else 0) := by
  rw [← card_perm_eq_permanent]
  exact Fintype.card_congr
    { toFun := fun f => ⟨f.1.trans e₀.symm, fun a => by simpa using f.2 a⟩
      invFun := fun σ => ⟨σ.1.trans e₀, fun a => σ.2 a⟩
      left_inv := fun f => Subtype.ext (by ext a; simp)
      right_inv := fun σ => Subtype.ext (by ext a; simp) }

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem matching_univ_iff (R : A → B → Prop) :
    Organization.Lift.Matching R Set.univ Set.univ ↔ ∃ f : A ≃ B, ∀ a, R a (f a) := by
  constructor
  · rintro ⟨f, hf, hR⟩
    let g : A → B := fun a => (f ⟨a, Set.mem_univ a⟩).1
    have hg : Function.Bijective g :=
      (Equiv.Set.univ B).bijective.comp (hf.comp (Equiv.Set.univ A).symm.bijective)
    exact ⟨Equiv.ofBijective g hg, fun a => hR ⟨a, Set.mem_univ a⟩⟩
  · rintro ⟨f, hR⟩
    exact ⟨(Equiv.Set.univ A).trans (f.trans (Equiv.Set.univ B).symm), Equiv.bijective _,
      fun a => hR a.1⟩

end Permanent

end Cascade.Organization.Occurrence.SpanMultiplicity
