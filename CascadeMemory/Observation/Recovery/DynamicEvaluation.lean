import Mathlib

/-!
# Testing every eigenvalue at once by dynamic evaluation

A computation that branches on zero tests of polynomials can be run at every root of a square-free `g` at once: at
each test the modulus `h` splits as `gcd p h` and `h / gcd p h`, whose roots are those where `p` vanishes and those
where it does not (`exists_branch_iff`).  Applied to elimination of `[X - A; C]` with `g` the radical of the
characteristic polynomial of `A`, the product of the moduli of the rank-deficient branches has as roots, in any
extension field, the eigenvalues with an unread eigenvector (`deficient_factor_root_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.DynamicEvaluation

open Polynomial Matrix
open scoped Classical

/-- A finite computation with answers in `α` that branches on whether elements of `R` vanish. -/
inductive ZeroTests (R α : Type*)
  | answer (a : α)
  | test (p : R) (zero nonzero : ZeroTests R α)

namespace ZeroTests

variable {R α K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The answer when each test is decided at the point `x`. -/
noncomputable def run (x : L) : ZeroTests K[X] α → α
  | answer a => a
  | test p z nz => if aeval x p = 0 then run x z else run x nz

/-- Dynamic evaluation: the moduli reached from `h` by splitting at each test, with their answers.  A modulus that
divides or is coprime to the tested polynomial also gives a branch with constant modulus, which has no roots. -/
noncomputable def branches : ZeroTests K[X] α → K[X] → List (K[X] × α)
  | answer a, h => [(h, a)]
  | test p z nz, h => branches z (EuclideanDomain.gcd p h) ++ branches nz (h / EuclideanDomain.gcd p h)

theorem prod_branches (t : ZeroTests K[X] α) (h : K[X]) : ((t.branches h).map Prod.fst).prod = h := by
  induction t generalizing h with
  | answer a => simp [branches]
  | test p z nz hz hnz =>
    rw [branches, List.map_append, List.prod_append, hz, hnz]
    rcases eq_or_ne h 0 with rfl | h0
    · simp
    · exact EuclideanDomain.mul_div_cancel' (fun e => h0 (EuclideanDomain.gcd_eq_zero_iff.1 e).2)
        (EuclideanDomain.gcd_dvd_right p h)

theorem exists_branch_iff (t : ZeroTests K[X] α) {h : K[X]} (hh : Squarefree h) (x : L) (a : α) :
    (∃ q ∈ t.branches h, aeval x q.1 = 0 ∧ q.2 = a) ↔ aeval x h = 0 ∧ t.run x = a := by
  induction t generalizing h with
  | answer b => simp [branches, run]
  | test p z nz hz hnz =>
    have hd := EuclideanDomain.gcd_dvd_right p h
    have hp := EuclideanDomain.gcd_dvd_left p h
    have hg := EuclideanDomain.gcd_eq_gcd_ab p h
    set d := EuclideanDomain.gcd p h
    have he : d * (h / d) = h := EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero hh.ne_zero hd) hd
    have hd0 : aeval x d = 0 ↔ aeval x p = 0 ∧ aeval x h = 0 :=
      ⟨fun e => ⟨aeval_eq_zero_of_dvd_aeval_eq_zero hp e, aeval_eq_zero_of_dvd_aeval_eq_zero hd e⟩,
        fun e => by rw [hg]; simp [e.1, e.2]⟩
    obtain ⟨u, v, huv⟩ : IsCoprime d (h / d) := (squarefree_mul_iff.1 (he.symm ▸ hh)).1.isCoprime
    have hc : ¬ (aeval x d = 0 ∧ aeval x (h / d) = 0) := fun e => by
      simpa [e.1, e.2] using congrArg (aeval x) huv
    have hx : aeval x h = 0 ↔ aeval x d = 0 ∨ aeval x (h / d) = 0 := by
      rw [← mul_eq_zero, ← map_mul, he]
    simp only [branches, List.mem_append, or_and_right, exists_or, run]
    rw [hz (hh.squarefree_of_dvd hd), hnz (hh.squarefree_of_dvd ⟨d, by rw [mul_comm, he]⟩)]
    split_ifs <;> tauto

end ZeroTests

open ZeroTests

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Fraction-free elimination, column by column: whether the rows have only the zero vector in their kernel.  In
each column the rows are searched for a pivot, which then clears the column. -/
noncomputable def fullColumnRank : (n : ℕ) → List (Fin n → K[X]) → ZeroTests K[X] Bool
  | 0, _ => answer true
  | n + 1, rows => rows.foldr (fun r rest => test (r 0) rest
      (fullColumnRank n (rows.map fun s j => r 0 * s j.succ - s 0 * r j.succ))) (answer false)

theorem run_fullColumnRank (x : L) (n : ℕ) (rows : List (Fin n → K[X])) :
    (fullColumnRank n rows).run x = true ↔
      ∀ v : Fin n → L, (∀ r ∈ rows, ∑ j, aeval x (r j) * v j = 0) → v = 0 := by
  induction n with
  | zero => exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => rfl⟩
  | succ n ih =>
    have hp : ∀ r ∈ rows, aeval x (r 0) ≠ 0 →
        ((fullColumnRank n (rows.map fun s j => r 0 * s j.succ - s 0 * r j.succ)).run x = true ↔
          ∀ v : Fin (n + 1) → L, (∀ r ∈ rows, ∑ j, aeval x (r j) * v j = 0) → v = 0) := by
      intro r hr h0
      rw [ih]
      -- a solution of the reduced rows extends by one value of the pivot variable
      have e : ∀ (s : Fin (n + 1) → K[X]) (v : Fin n → L),
          ∑ j, aeval x (r 0 * s j.succ - s 0 * r j.succ) * v j =
            aeval x (r 0) * (∑ j, aeval x (s j.succ) * v j) -
              aeval x (s 0) * ∑ j, aeval x (r j.succ) * v j := fun s v => by
        simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      simp only [List.forall_mem_map, e]
      constructor
      · intro h v hv
        have h1 := h (fun j => v j.succ) fun s hs => by
          have h1 := hv s hs
          have h2 := hv r hr
          rw [Fin.sum_univ_succ] at h1 h2
          linear_combination aeval x (r 0) * h1 - aeval x (s 0) * h2
        have h2 := hv r hr
        rw [Fin.sum_univ_succ] at h2
        have h3 : ∀ j : Fin n, v j.succ = 0 := congrFun h1
        have h4 : v 0 = 0 := by simpa [h3, h0] using h2
        exact funext (Fin.cases h4 h3)
      · intro h v hv
        have := h (Fin.cons (-(aeval x (r 0))⁻¹ * ∑ j, aeval x (r j.succ) * v j) v) fun s hs => by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have := hv s hs
          field_simp
          linear_combination this
        exact funext fun j => by simpa using congrFun this j.succ
    have hall : ∀ l : List (Fin (n + 1) → K[X]), (∀ r ∈ l, r ∈ rows) →
        (∀ r ∈ rows, r ∈ l ∨ aeval x (r 0) = 0) →
        ((l.foldr (fun r rest => test (r 0) rest
          (fullColumnRank n (rows.map fun s j => r 0 * s j.succ - s 0 * r j.succ))) (answer false)).run x = true ↔
          ∀ v : Fin (n + 1) → L, (∀ r ∈ rows, ∑ j, aeval x (r j) * v j = 0) → v = 0) := by
      intro l
      induction l with
      | nil =>
        intro _ h
        simp only [List.foldr_nil, run, Bool.false_eq_true, false_iff, not_forall]
        refine ⟨Pi.single 0 1, fun r hr => ?_, by simp⟩
        simpa [Pi.single_apply] using h r hr
      | cons r l hl =>
        intro h h'
        rw [List.foldr_cons, run]
        split_ifs with h0
        · refine hl (fun s hs => h s (List.mem_cons_of_mem _ hs)) fun s hs => ?_
          rcases h' s hs with hs | hs
          · rcases List.mem_cons.1 hs with rfl | hs
            exacts [.inr h0, .inl hs]
          · exact .inr hs
        · exact hp r (h r List.mem_cons_self) h0
    exact hall rows (fun _ h => h) fun _ h => .inl h

/-- The branches of the elimination of `[X - A; C]` modulo the radical of the characteristic polynomial of `A`. -/
noncomputable def pencilBranches {n p : ℕ} (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) :
    List (K[X] × Bool) :=
  (fullColumnRank n (List.ofFn A.charmatrix.row ++ List.ofFn (C.map Polynomial.C).row)).branches
    (UniqueFactorizationMonoid.radical A.charpoly)

theorem deficient_factor_root_iff {n p : ℕ} (A : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin p) (Fin n) K) (x : L) :
    aeval x (((pencilBranches A C).filter (!·.2)).map Prod.fst).prod = 0 ↔
      ∃ v ≠ 0, A.map (algebraMap K L) *ᵥ v = x • v ∧ C.map (algebraMap K L) *ᵥ v = 0 := by
  have hA : ∀ (v : Fin n → L) i, ∑ j, aeval x (A.charmatrix i j) * v j =
      x * v i - (A.map (algebraMap K L) *ᵥ v) i := fun v i => by
    simp [charmatrix_apply, sub_mul, Finset.sum_sub_distrib, mulVec, dotProduct, diagonal_apply, apply_ite]
  have hrun := run_fullColumnRank x n (List.ofFn A.charmatrix.row ++ List.ofFn (C.map Polynomial.C).row)
  have hker : ∀ v : Fin n → L, (∀ r ∈ List.ofFn A.charmatrix.row ++ List.ofFn (C.map Polynomial.C).row,
      ∑ j, aeval x (r j) * v j = 0) ↔ A.map (algebraMap K L) *ᵥ v = x • v ∧ C.map (algebraMap K L) *ᵥ v = 0 :=
    fun v => by
      simp only [List.mem_append, or_imp, forall_and]
      rw [List.forall_mem_ofFn_iff, List.forall_mem_ofFn_iff, funext_iff, funext_iff]
      refine and_congr (forall_congr' fun i => (congrArg (· = 0) (hA v i)).to_iff.trans ?_)
        (forall_congr' fun i => ?_)
      · rw [sub_eq_zero, eq_comm]; rfl
      · simp [mulVec, dotProduct]
  have hroot : aeval x (((pencilBranches A C).filter (!·.2)).map Prod.fst).prod = 0 ↔
      ∃ q ∈ pencilBranches A C, aeval x q.1 = 0 ∧ q.2 = false := by
    simp [map_list_prod, List.prod_eq_zero_iff, and_comm, and_left_comm]
  rw [hroot, pencilBranches, exists_branch_iff _ UniqueFactorizationMonoid.squarefree_radical,
    ← Bool.not_eq_true, hrun]
  simp only [hker, not_forall, exists_prop]
  constructor
  · rintro ⟨-, v, h, hv⟩
    exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨?_, v, h, hv⟩
    have hdet := exists_mulVec_eq_zero_iff.1 ⟨v, hv, show (aeval x).mapMatrix A.charmatrix *ᵥ v = 0 from
      funext fun i => (hA v i).trans (by simp [h.1])⟩
    rw [← AlgHom.map_det] at hdet
    obtain ⟨k, hk⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow A.charpoly_monic.ne_zero
    have := aeval_eq_zero_of_dvd_aeval_eq_zero hk hdet
    rw [map_pow] at this
    exact eq_zero_of_pow_eq_zero this

end Cascade.Observation.Recovery.DynamicEvaluation
