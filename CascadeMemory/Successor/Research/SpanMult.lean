import Organization.Occurrence
import Organization.Lift
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# Research.SpanMult — the counting theorem for span composition (Commission A001)

`Organization.Occurrence` proves that multiplicity (the cardinality of endpoint fibres) is the
complete invariant of finite occurrence structures (`iso_iff_mult`) and that the image of the span
composite is the relational composite of the images (`img_spanComp`), and says that no general
counting theorem is proved.  This file supplies it:

* `mult ends : Matrix A B ℕ` packages the fibre cardinalities that `iso_iff_mult` already uses;
* `mult_spanComp`: the multiplicity matrix of the span composite is the matrix product;
* `img_eq_supp`: the image relation is the support of the multiplicity;
* `supp_mul`: the support of a product of ℕ-matrices is the relational composite of the supports
  (support `ℕ → Prop`, `n ↦ 0 < n`, sends `+` to `∨`, `*` to `∧`, `0` to `False`, `1` to `True`;
  `decide_pos_add`, `decide_pos_mul` give the same in `Bool`);
* `img_spanComp_of_mult`: `img_spanComp` rederived as support ∘ product = composite ∘ supports;
* `spanComp_isoOver`: isomorphism classes of finite spans compose like ℕ-matrices;
* `card_matchings_eq_permanent`, `matching_univ_iff_permanent_pos`: perfect matchings are counted
  by the permanent of the 0/1 matrix, so `Organization.Lift.Matching` on full sets is positivity of
  the permanent.
-/

namespace Research.SpanMult
open Organization.Occurrence

/-! ## The multiplicity matrix -/

section Mult
variable {O A B : Type} [Fintype O] [DecidableEq A] [DecidableEq B]

/-- The multiplicity matrix: entry `(a, b)` is the number of occurrences with endpoints `(a, b)`
(the fibre cardinality used in `Organization.Occurrence.iso_iff_mult`). -/
def mult (ends : O → A × B) : Matrix A B ℕ := fun a b => Fintype.card (fibre ends (a, b))

theorem mult_apply (ends : O → A × B) (a : A) (b : B) :
    mult ends a b = Fintype.card (fibre ends (a, b)) := rfl

/-- `iso_iff_mult` restated: finite occurrence structures are isomorphic over endpoints iff their
multiplicity matrices are equal. -/
theorem isoOver_iff_mult_eq {O' : Type} [Fintype O'] (ends : O → A × B) (ends' : O' → A × B) :
    IsoOver ends ends' ↔ mult ends = mult ends' := by
  rw [iso_iff_mult]
  constructor
  · intro h; funext a b; exact h (a, b)
  · rintro h ⟨a, b⟩; exact congrFun (congrFun h a) b

/-- The image relation is the support of the multiplicity. -/
theorem img_iff_mult_pos (ends : O → A × B) (a : A) (b : B) :
    img ends a b ↔ 0 < mult ends a b := by
  rw [mult_apply, Fintype.card_pos_iff]
  constructor
  · rintro ⟨o, ho⟩; exact ⟨⟨o, ho⟩⟩
  · rintro ⟨⟨o, ho⟩⟩; exact ⟨o, ho⟩

end Mult

/-! ## Support: ℕ → Prop (and ℕ → Bool) is a semiring map -/

/-- The support of an ℕ-matrix, as a relation. -/
def supp {X Y : Type} (M : Matrix X Y ℕ) : X → Y → Prop := fun x y => 0 < M x y

theorem img_eq_supp {O A B : Type} [Fintype O] [DecidableEq A] [DecidableEq B]
    (ends : O → A × B) : img ends = supp (mult ends) := by
  funext a b; exact propext (img_iff_mult_pos ends a b)

theorem pos_zero : (0 < (0 : ℕ)) ↔ False := by simp
theorem pos_one : (0 < (1 : ℕ)) ↔ True := by simp
theorem pos_add (m n : ℕ) : 0 < m + n ↔ 0 < m ∨ 0 < n := by omega
theorem pos_mul (m n : ℕ) : 0 < m * n ↔ 0 < m ∧ 0 < n := by
  simp [Nat.pos_iff_ne_zero]

/-- The same in `Bool` with `(||, &&)`: `n ↦ decide (0 < n)` preserves `0, 1, +, *`. -/
theorem decide_pos_add (m n : ℕ) : decide (0 < m + n) = (decide (0 < m) || decide (0 < n)) := by
  rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact pos_add m n
theorem decide_pos_mul (m n : ℕ) : decide (0 < m * n) = (decide (0 < m) && decide (0 < n)) := by
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact pos_mul m n

/-- **Support commutes with the product**: the support of a product of ℕ-matrices is the
relational composite of the supports. -/
theorem supp_mul {X Y Z : Type} [Fintype Y] (M : Matrix X Y ℕ) (N : Matrix Y Z ℕ) :
    supp (M * N) = Cascade.Relational.comp (supp M) (supp N) := by
  funext x z
  apply propext
  simp only [supp, Matrix.mul_apply, Cascade.Relational.comp]
  rw [Finset.sum_pos_iff]
  simp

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

/-- **The multiplicity of the span composite is the matrix product of the multiplicities.** -/
theorem mult_spanComp : mult (spanEnds e₁ e₂) = mult e₁ * mult e₂ := by
  funext a c
  rw [Matrix.mul_apply, mult_apply, Fintype.card_congr (spanFibreEquiv e₁ e₂ a c),
    Fintype.card_sigma]
  simp only [Fintype.card_prod, mult_apply]

/-- Entrywise form: `mult (a, c) = Σ_b mult₁ (a, b) · mult₂ (b, c)`. -/
theorem mult_spanComp_apply (a : A) (c : C) :
    mult (spanEnds e₁ e₂) a c = ∑ b, mult e₁ a b * mult e₂ b c := by
  rw [mult_spanComp, Matrix.mul_apply]

/-- **`img_spanComp` rederived from the counting theorem**: the image of the span composite is the
support of `mult e₁ * mult e₂` (`img_eq_supp`, `mult_spanComp`), and support commutes with the
product (`supp_mul`); so the Boolean relational composite is the support shadow of the counting
product.  (The release's `img_spanComp` needs no finiteness; this derivation does.) -/
theorem img_spanComp_of_mult (a : A) (c : C) :
    img (spanEnds e₁ e₂) a c ↔ Cascade.Relational.comp (img e₁) (img e₂) a c := by
  rw [img_eq_supp (spanEnds e₁ e₂), mult_spanComp, supp_mul, img_eq_supp e₁, img_eq_supp e₂]

/-- **Isomorphism classes of finite spans compose like ℕ-matrices.** -/
theorem spanComp_isoOver {O₁' O₂' : Type} [Fintype O₁'] [Fintype O₂']
    (e₁' : O₁' → A × B) (e₂' : O₂' → B × C)
    (h₁ : IsoOver e₁ e₁') (h₂ : IsoOver e₂ e₂') :
    IsoOver (spanEnds e₁ e₂) (spanEnds e₁' e₂') := by
  rw [isoOver_iff_mult_eq] at h₁ h₂ ⊢
  rw [mult_spanComp, mult_spanComp, h₁, h₂]

end Span

/-- Direct construction, for comparison: the composite of isomorphisms over endpoints is an
isomorphism over endpoints, without finiteness of the middle type `B`. -/
theorem spanComp_isoOver_direct {O₁ O₂ O₁' O₂' A B C : Type} [Fintype O₁] [Fintype O₂]
    [Fintype O₁'] [Fintype O₂'] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (e₁ : O₁ → A × B) (e₂ : O₂ → B × C) (e₁' : O₁' → A × B) (e₂' : O₂' → B × C)
    (h₁ : IsoOver e₁ e₁') (h₂ : IsoOver e₂ e₂') :
    IsoOver (spanEnds e₁ e₂) (spanEnds e₁' e₂') := by
  obtain ⟨φ₁, hφ₁⟩ := h₁
  obtain ⟨φ₂, hφ₂⟩ := h₂
  refine ⟨{ toFun := fun p => ⟨(φ₁ p.1.1, φ₂ p.1.2), by
              show (e₁' (φ₁ p.1.1)).2 = (e₂' (φ₂ p.1.2)).1
              rw [hφ₁, hφ₂]; exact p.2⟩
            invFun := fun q => ⟨(φ₁.symm q.1.1, φ₂.symm q.1.2), by
              show (e₁ (φ₁.symm q.1.1)).2 = (e₂ (φ₂.symm q.1.2)).1
              rw [← hφ₁, ← hφ₂, φ₁.apply_symm_apply, φ₂.apply_symm_apply]; exact q.2⟩
            left_inv := fun p => by
              apply Subtype.ext; simp
            right_inv := fun q => by
              apply Subtype.ext; simp }, fun p => ?_⟩
  show ((e₁' (φ₁ p.1.1)).1, (e₂' (φ₂ p.1.2)).2) = ((e₁ p.1.1).1, (e₂ p.1.2).2)
  rw [hφ₁, hφ₂]

/-! ## Examples and boundary cases -/

namespace Examples

/-- Two middles (`Parallel.two_middles`): the composite has multiplicity 2 over its one pair. -/
theorem two_middles_mult :
    mult (spanEnds (fun i : Bool => ((), i)) (fun i : Bool => (i, ()))) () () = 2 := by
  rw [mult_spanComp_apply]
  simp only [mult_apply]
  decide

/-- Boundary: the composite above and a single occurrence have the same image (support) but are
not isomorphic over endpoints: the support shadow forgets the count. -/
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

end Examples

/-! ## Matchings and the permanent -/

section Permanent
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Square case: the number of permutations inside a relation is the permanent of its 0/1 matrix. -/
theorem card_perm_eq_permanent (P : A → A → Prop) [∀ a a', Decidable (P a a')] :
    Fintype.card {σ : Equiv.Perm A // ∀ a, P a (σ a)} =
      Matrix.permanent (Matrix.of fun a a' => if P a a' then (1 : ℕ) else 0) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [Fintype.card_subtype]
  simp only [Finset.prod_boole, Finset.mem_univ, true_implies]
  rw [Finset.sum_boole]
  simp

/-- **Perfect matchings are counted by the permanent**: given a reference bijection `e₀ : A ≃ B`,
the bijections `f : A ≃ B` inside `R` are counted by the permanent of the 0/1 matrix of `R` with
columns reindexed along `e₀`. -/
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
/-- `Organization.Lift.Matching` on the full sets is existence of a bijection inside `R`. -/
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

/-- **Matching existence is positivity of the permanent** (equal cardinalities). -/
theorem matching_univ_iff_permanent_pos (R : A → B → Prop) [∀ a b, Decidable (R a b)]
    (h : Fintype.card A = Fintype.card B) :
    Organization.Lift.Matching R Set.univ Set.univ ↔
      0 < Matrix.permanent
        (Matrix.of fun a a' => if R a (Fintype.equivOfCardEq h a') then (1 : ℕ) else 0) := by
  rw [matching_univ_iff, ← card_matchings_eq_permanent, Fintype.card_pos_iff]
  constructor
  · rintro ⟨f, hf⟩; exact ⟨⟨f, hf⟩⟩
  · rintro ⟨⟨f, hf⟩⟩; exact ⟨f, hf⟩

/-- Example: the full relation on `Fin 3` has `3! = 6` perfect matchings. -/
theorem full_fin3 :
    Matrix.permanent (Matrix.of fun (_ _ : Fin 3) => if True then (1 : ℕ) else 0) = 6 := by
  rw [← card_perm_eq_permanent]
  simp [Fintype.card_perm, Nat.factorial]

/-- Adverse case: a relation with an empty row has permanent `0`, hence no matching. -/
theorem empty_row_no_matching :
    ¬ Organization.Lift.Matching (fun (a _ : Fin 2) => a = 1) Set.univ Set.univ := by
  rw [matching_univ_iff]
  rintro ⟨f, hf⟩
  exact absurd (hf 0) (by decide)

end Permanent

end Research.SpanMult
