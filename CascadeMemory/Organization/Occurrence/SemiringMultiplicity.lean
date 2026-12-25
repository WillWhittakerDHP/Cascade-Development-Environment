import CascadeMemory.Organization.Occurrence.SpanMultiplicity
import Mathlib.Algebra.Ring.BooleanRing

/-!
# Occurrences weighted in a semiring

Occurrences carrying weights in a semiring compose by the matrix product, as counts do.  A map from the semiring to
truth values that takes sums to disjunctions and products to conjunctions carries composition to relational
composition, and the weighted forms of `Ex` and, for a finite selection and one of the same size, `Matching` to those
lifts.  If the map is monotone, the inequalities corresponding to `Cov` and `All` imply those lifts; they are not
implied (`lifts_without_inequalities`).  Being nonzero is such a map exactly when
the semiring is nontrivial, sums vanish only when both terms do, and there are no zero divisors
(`booleanReading_ne_zero_iff`).  The integers fail the second condition, and a sum over two middles can cancel
(`int_support_not_comp`); `ZMod 4` fails the third, since `2 * 2 = 0`.  No ring has a map to truth values that takes
sums to disjunctions and products to conjunctions, `0` to false and `1` to true (`not_booleanReading_of_ring`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occurrence.SpanMultiplicity

open _root_.Organization.Occurrence _root_.Organization.Lift

variable {A B C K : Type}

section Weight
variable [Semiring K] {O O₁ O₂ : Type} [Fintype O] [Fintype O₁] [Fintype O₂] [Fintype B] [DecidableEq A] [DecidableEq B]
  [DecidableEq C]

/-- The total weight of the occurrences with endpoints `(a, b)`.  With all weights `1` in `ℕ` this is `mult`. -/
def weight (ends : O → A × B) (w : O → K) : Matrix A B K := fun a b => ∑ o : fibre ends (a, b), w o

theorem weight_spanComp (e₁ : O₁ → A × B) (e₂ : O₂ → B × C) (w₁ : O₁ → K) (w₂ : O₂ → K) :
    weight (spanEnds e₁ e₂) (fun p => w₁ p.1.1 * w₂ p.1.2) = weight e₁ w₁ * weight e₂ w₂ := by
  funext a c
  refine (Fintype.sum_equiv (spanFibreEquiv e₁ e₂ a c) _ (fun x => w₁ x.2.1 * w₂ x.2.2) fun _ => rfl).trans ?_
  simp only [Matrix.mul_apply, weight, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_mul_sum]

end Weight

/-- A semiring homomorphism to the truth values with "or" as addition and "and" as multiplication.  Addition in
Mathlib's ring `Bool` is exclusive or (`no_ringHom_support`). -/
structure BooleanReading [Semiring K] (φ : K → Prop) : Prop where
  zero : ¬ φ 0
  one : φ 1
  add x y : φ (x + y) ↔ φ x ∨ φ y
  mul x y : φ (x * y) ↔ φ x ∧ φ y

theorem booleanReading_pos : BooleanReading fun n : ℕ => 0 < n :=
  ⟨by simp, by simp, fun _ _ => Nat.add_pos_iff_pos_or_pos, fun _ _ => CanonicallyOrderedAdd.mul_pos⟩

theorem booleanReading_ne_zero_iff [Semiring K] : BooleanReading (fun x : K => x ≠ 0) ↔
    (1 : K) ≠ 0 ∧ (∀ x y : K, x + y = 0 → x = 0 ∧ y = 0) ∧ ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0 := by
  refine ⟨fun h => ⟨h.one, fun x y e => ?_, fun x y e => ?_⟩,
    fun ⟨h₁, ha, hm⟩ => ⟨by simp, h₁, fun x y => ?_, fun x y => ?_⟩⟩
  · by_contra H; exact (h.add x y).2 (by tauto) e
  · by_contra H; exact (h.mul x y).2 (by tauto) e
  · refine ⟨fun h => ?_, fun h e => ?_⟩
    · by_contra H; push Not at H; simp [H] at h
    · have := ha x y e; tauto
  · exact ⟨fun h => ⟨fun e => h (by simp [e]), fun e => h (by simp [e])⟩, fun h e => by have := hm x y e; tauto⟩

theorem not_booleanReading_of_ring [Ring K] {φ : K → Prop} : ¬ BooleanReading φ :=
  fun h => h.zero (by simpa using (h.add 1 (-1)).2 (.inl h.one))

theorem int_support_not_comp : let M : Matrix Unit (Fin 2) ℤ := fun _ => ![1, 1]
    let N : Matrix (Fin 2) Unit ℤ := fun m _ => ![1, -1] m
    (M * N) () () = 0 ∧ comp (fun a b => M a b ≠ 0) (fun b c => N b c ≠ 0) () () := by
  unfold comp; decide

theorem no_ringHom_support : ¬ ∃ f : ℕ →+* Bool, ∀ n, f n = decide (0 < n) := by
  rintro ⟨f, h⟩
  have := map_add f 1 1
  simp only [h] at this
  revert this; decide

namespace BooleanReading

section Semiring
variable [Semiring K] {φ : K → Prop} (hφ : BooleanReading φ)
include hφ

theorem sum_iff {ι : Type} (s : Finset ι) (f : ι → K) : φ (∑ i ∈ s, f i) ↔ ∃ i ∈ s, φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hφ.zero]
  | insert i s hi ih => simp [Finset.sum_insert hi, hφ.add, ih]

theorem mul_apply_iff [Fintype B] (M : Matrix A B K) (N : Matrix B C K) (a : A) (c : C) :
    φ ((M * N) a c) ↔ comp (fun a b => φ (M a b)) (fun b c => φ (N b c)) a c := by
  simp [Matrix.mul_apply, hφ.sum_iff, hφ.mul, comp]

variable [Fintype A] [Fintype B] (R : A → B → K) (u : A → K) (v : B → K)

theorem ex_iff : φ (∑ a, ∑ b, u a * R a b * v b) ↔ Ex (fun a b => φ (R a b)) {a | φ (u a)} {b | φ (v b)} := by
  simp only [hφ.sum_iff, hφ.mul, Ex, Finset.mem_univ, true_and, Set.mem_setOf_eq]
  exact exists_congr fun a => ⟨fun ⟨b, ⟨h, h'⟩, h''⟩ => ⟨h, b, h'', h'⟩, fun ⟨h, b, h'', h'⟩ => ⟨b, ⟨h, h'⟩, h''⟩⟩

omit [Fintype A] in
theorem cov_of_le [LE K] (mono : ∀ x y, x ≤ y → φ x → φ y) (h : ∀ a, u a ≤ ∑ b, R a b * v b) :
    Cov (fun a b => φ (R a b)) {a | φ (u a)} {b | φ (v b)} := fun a ha => by
  obtain ⟨b, -, hb⟩ := (hφ.sum_iff _ _).1 (mono _ _ (h a) ha)
  exact ⟨b, ((hφ.mul _ _).1 hb).2, ((hφ.mul _ _).1 hb).1⟩

omit [Fintype A] [Fintype B] in
theorem all_of_le [LE K] (mono : ∀ x y, x ≤ y → φ x → φ y) (h : ∀ a b, u a * v b ≤ R a b) :
    All (fun a b => φ (R a b)) {a | φ (u a)} {b | φ (v b)} :=
  fun a ha b hb => mono _ _ (h a b) ((hφ.mul _ _).2 ⟨ha, hb⟩)

end Semiring

theorem prod_iff [CommSemiring K] {φ : K → Prop} (hφ : BooleanReading φ) {ι : Type} (s : Finset ι) (f : ι → K) :
    φ (∏ i ∈ s, f i) ↔ ∀ i ∈ s, φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hφ.one]
  | insert i s hi ih => simp [Finset.prod_insert hi, hφ.mul, ih]

theorem permanent_iff_matching [CommSemiring K] {φ : K → Prop} (hφ : BooleanReading φ) (R : A → B → K) {U : Set A}
    {V : Set B} [Fintype U] [DecidableEq U] (e : U ≃ V) :
    φ (Matrix.of fun a a' : U => R a (e a')).permanent ↔ Matching (fun a b => φ (R a b)) U V := by
  simp only [Matrix.permanent, hφ.sum_iff, hφ.prod_iff, Finset.mem_univ, true_and, true_implies, Matrix.of_apply]
  refine ⟨fun ⟨σ, h⟩ => ⟨σ.symm.trans e, (σ.symm.trans e).bijective, fun a => by simpa using h (σ.symm a)⟩,
    fun ⟨f, hf, h⟩ => ⟨(e.trans (Equiv.ofBijective f hf).symm), fun a => ?_⟩⟩
  have := h ((Equiv.ofBijective f hf).symm (e a))
  rwa [show f _ = e a from (Equiv.ofBijective f hf).apply_symm_apply (e a)] at this

end BooleanReading

theorem lifts_without_inequalities : let R : Unit → Unit → ℕ := fun _ _ => 1
    let S : Unit → Unit → Prop := fun a b => 0 < R a b
    Cov S {_a | 0 < 2} {_b | 0 < 1} ∧ All S {_a | 0 < 2} {_b | 0 < 1} ∧
      ¬ 2 ≤ ∑ b, R () b * 1 ∧ ¬ 2 * 1 ≤ R () () := by
  simp [Cov, All]

end Cascade.Organization.Occurrence.SpanMultiplicity
