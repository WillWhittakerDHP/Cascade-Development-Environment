import CascadeMemory.Withdrawal.Cuts.Composition
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Polynomials, violation sets and admission

A side can be annotated by polynomials, with one monomial for the violations of each witness, by its violation sets,
or by the admitting withdrawals. Addition over witnesses and multiplication across a cut are kept from polynomials to
violation sets (`violationSets_add`, `violationSets_mul`) and from violation sets to withdrawals
(`upperClosure_iUnion`, `upperClosure_sups`), where they are union and intersection. Two families of violation
sets have the same admitting withdrawals exactly when every member of either contains a member of the other
(`generated_eq_iff`); this identifies `a + ab` with `a`, which violation sets distinguish, as they identify `2a` with
`a`, which polynomials distinguish (`polynomial_violationSets_withdrawals_strict`). For finite sides and finite
violation sets, composed admission is read from the matrix product of the two sides' polynomials
(`composed_iff_mem_generated`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Cuts.Composition

open Set

section Families

variable {C : Type*}

theorem generated_eq_iff {F G : Set (Set C)} :
    Generated F = Generated G ↔ (∀ A ∈ F, ∃ B ∈ G, B ⊆ A) ∧ ∀ B ∈ G, ∃ A ∈ F, A ⊆ B := by
  constructor
  · intro h
    exact ⟨fun A hA => (h ▸ subset_upperClosure hA : A ∈ Generated G),
      fun B hB => (h ▸ subset_upperClosure hB : B ∈ Generated F)⟩
  · rintro ⟨h1, h2⟩
    ext D
    constructor
    · rintro ⟨A, hA, h⟩
      obtain ⟨B, hB, hBA⟩ := h1 A hA
      exact ⟨B, hB, hBA.trans h⟩
    · rintro ⟨B, hB, h⟩
      obtain ⟨A, hA, hAB⟩ := h2 B hB
      exact ⟨A, hA, hAB.trans h⟩

end Families

open MvPolynomial

variable {C : Type*}

/-- The sets of variables of the monomials of a polynomial, forgetting coefficients and exponents. -/
def violationSets (p : MvPolynomial C ℕ) : Set (Set C) := {A | ∃ m ∈ p.support, (m.support : Set C) = A}

theorem violationSets_add (p q : MvPolynomial C ℕ) : violationSets (p + q) = violationSets p ∪ violationSets q := by
  ext A
  simp only [violationSets, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ne_eq,
    Nat.add_eq_zero_iff, not_and_or, mem_ofPred_eq, mem_union, or_and_right, exists_or]

theorem violationSets_mul (p q : MvPolynomial C ℕ) :
    violationSets (p * q) = image2 (· ∪ ·) (violationSets p) (violationSets q) := by
  classical
  ext A
  simp only [violationSets, mem_support_iff, coeff_mul, ne_eq, Finset.sum_eq_zero_iff, not_forall, Nat.mul_eq_zero,
    not_or, Finset.HasAntidiagonal.mem_antidiagonal, mem_image2, mem_ofPred_eq]
  have hs (m n : C →₀ ℕ) : ((m + n).support : Set C) = ↑m.support ∪ ↑n.support := by
    ext c; simp [Finsupp.add_apply, ← not_and_or]
  constructor
  · rintro ⟨_, ⟨⟨m, n⟩, rfl, hm, hn⟩, rfl⟩
    exact ⟨_, ⟨m, hm, rfl⟩, _, ⟨n, hn, rfl⟩, (hs m n).symm⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, _, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨m + n, ⟨(m, n), rfl, hm, hn⟩, hs m n⟩

theorem violationSets_sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial C ℕ) :
    violationSets (∑ i ∈ s, p i) = ⋃ i ∈ s, violationSets (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [violationSets]
  | insert i s hi ih => rw [Finset.sum_insert hi, violationSets_add, ih, Finset.set_biUnion_insert]

theorem violationSets_X (c : C) : violationSets (X c) = {{c}} := by
  ext A; simp [violationSets, support_X, eq_comm]

theorem violationSets_prod_X (s : Finset C) : violationSets (∏ c ∈ s, X c) = {(s : Set C)} := by
  classical
  induction s using Finset.induction_on with
  | empty => ext A; simp [violationSets, support_one, eq_comm]
  | insert c s hc ih => rw [Finset.prod_insert hc, violationSets_mul, ih, violationSets_X]; simp

/-- The entry of a finite side at a separator value and a reading: the sum, over the witnesses there, of the product of
the requirements that the witness violates. -/
noncomputable def entry {S T U : Type*} [Fintype S] [DecidableEq T] [DecidableEq U] (σ : S → T) (q : S → U)
    (v : S → Finset C) (t : T) (u : U) : MvPolynomial C ℕ :=
  ∑ x with σ x = t ∧ q x = u, ∏ c ∈ v x, X c

theorem violationSets_entry {S T U : Type*} [Fintype S] [DecidableEq T] [DecidableEq U] (σ : S → T) (q : S → U)
    (v : S → Finset C) (t : T) (u : U) : violationSets (entry σ q v t u) = VS σ q (fun x => v x) t u := by
  ext A; simp [entry, violationSets_sum, violationSets_prod_X, VS, eq_comm, and_assoc]

theorem composed_iff_mem_generated {XL XR T U V : Type*} [Fintype XL] [Fintype XR] [Fintype T] [DecidableEq T]
    [DecidableEq U] [DecidableEq V] (σL : XL → T) (qL : XL → U) (vL : XL → Finset C) (σR : XR → T) (qR : XR → V)
    (vR : XR → Finset C) (u : U) (v : V) (D : Set C) :
    Composed σL qL (fun x => vL x) σR qR (fun y => vR y) u v D ↔
      D ∈ Generated (violationSets (∑ t, entry σL qL vL t u * entry σR qR vR t v)) := by
  have sups (F G : Set (Set C)) :
      (upperClosure (image2 (· ∪ ·) F G) : Set (Set C)) = ↑(upperClosure F) ∩ ↑(upperClosure G) :=
    (congrArg SetLike.coe (upperClosure_sups F G)).trans (UpperSet.coe_sup _ _)
  simp only [violationSets_sum, violationSets_mul, violationSets_entry, Generated, upperClosure_iUnion,
    UpperSet.coe_iInf, sups, Composed, admS_iff_VS, Finset.mem_univ, iUnion_true, mem_iUnion]
  rfl

theorem polynomial_violationSets_withdrawals_strict :
    let a : MvPolynomial Bool ℕ := X false
    let b : MvPolynomial Bool ℕ := X true
    (violationSets (a + a * b) ≠ violationSets a ∧
        Generated (violationSets (a + a * b)) = Generated (violationSets a)) ∧
      a + a ≠ a ∧ violationSets (a + a) = violationSets a := by
  intro a b
  refine ⟨?_, fun h => ?_, by rw [violationSets_add, union_self]⟩
  · rw [violationSets_add, violationSets_mul, violationSets_X, violationSets_X]
    refine ⟨fun h => ?_, generated_eq_iff.2 (by simp)⟩
    have : ({false} ∪ {true} : Set Bool) ∈ ({{false}} : Set (Set Bool)) := h ▸ .inr ⟨_, rfl, _, rfl, rfl⟩
    have : true ∈ ({false} : Set Bool) := (this : _ = _) ▸ .inr rfl
    simp at this
  · exact X_ne_zero (R := ℕ) false (left_eq_add.1 h.symm)

end Cascade.Withdrawal.Cuts.Composition
