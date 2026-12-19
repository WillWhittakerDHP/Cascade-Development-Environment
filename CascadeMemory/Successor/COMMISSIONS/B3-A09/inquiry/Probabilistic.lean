import COMMISSIONS.«B3-A06».observability.Filter
import Mathlib.Tactic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Probabilistic filtering and its possibilistic shadow (B3-A09, on locked N-r2)

Nothing here is adopted.

**1. Support commutes with filtering.**  For a finite carrier, run the unnormalized Bayes filter
(predict by summing over transition weights, update by multiplying by a likelihood).  Its support
at each time is *exactly* A06's set-membership filter for the relations "positive transition
weight" and "positive likelihood" (`support_bayes_eq_filt`).  Hence, by A06's
`consistent_eq_filt`, the support is the set of conditions reachable by a compatible history
(`support_bayes_eq_consistent`).  On a finite carrier a probabilistic inquiry therefore *contains*
the possibilistic one: probability-zero conclusions are exactly the set-membership exclusions, and
every additional probabilistic conclusion (a posterior mean, a 95% region) is extra content
supplied by the weights — it is not an exact determination.  This is a discrete fact: with
densities every single condition has probability zero, and "support" becomes a topological or
almost-everywhere notion; that comparison is open.  Unnormalized weights are harmless and in fact
better here: an inconsistent record gives the zero function, matching the empty set filter, where
normalization would divide by zero.

**2. A positive likelihood preserves the prior's support — and no more** (`positive_likelihood_support`).
This is the precise content of "Gaussian noise does not exclude anything": a strictly positive
likelihood keeps every prior-possible condition possible, but a restricted prior stays restricted.

**3. Conditional mean versus best affine estimate** (`kalman_correction`).  With `Y` uniform on
`{-1, 0, 1}` and `X = Y²`, the conditional mean `Y²` has zero squared error while every affine
estimate `a + bY` has error at least `2/9`, attained at `(2/3, 0)`.  Kalman's Theorem 1-a makes the
conditional mean optimal under squared loss without Gaussianity.  His Theorem 2 (zero-mean
processes) says the orthogonal projection is the optimal estimate if the processes are Gaussian, or
is the optimal *linear* estimate under quadratic loss; in the second case it need not be the
conditional mean, as this example shows (it can coincide, e.g. whenever the conditional mean is
affine).  This is the repair the A06 review requested.  It is an example; optimality of the
conditional mean over all estimators is not formalized here.
-/

namespace B3A09.Probabilistic

open Cascade.Family B3A06.Filter
open scoped NNReal BigOperators

variable {M O : Type}

/-- Prediction: `p'(m') = Σ_m p(m) T(m, m')`. -/
def predict [Fintype M] (T : M → M → ℝ≥0) (p : M → ℝ≥0) (m' : M) : ℝ≥0 := ∑ m, p m * T m m'

/-- Update by a likelihood. -/
def update (L : M → O → ℝ≥0) (y : O) (p : M → ℝ≥0) (m : M) : ℝ≥0 := p m * L m y

/-- The unnormalized Bayes filter. -/
def bayes [Fintype M] (T : M → M → ℝ≥0) (L : M → O → ℝ≥0) (p₀ : M → ℝ≥0) (y : ℕ → O) : ℕ → M → ℝ≥0
  | 0 => update L (y 0) p₀
  | k + 1 => update L (y (k + 1)) (predict T (bayes T L p₀ y k))

/-- Support of a weight function. -/
def supp (p : M → ℝ≥0) : Set M := {m | p m ≠ 0}

theorem supp_update (L : M → O → ℝ≥0) (y : O) (p : M → ℝ≥0) :
    supp (update L y p) = restrict (supp p) (fun m => L m y ≠ 0) := by
  ext m
  simp [supp, update, restrict]

theorem supp_predict [Fintype M] (T : M → M → ℝ≥0) (p : M → ℝ≥0) :
    supp (predict T p) = post (fun m m' => T m m' ≠ 0) (supp p) := by
  ext m'
  simp only [supp, predict, Set.mem_ofPred_eq, post, ne_eq]
  rw [Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, not_forall, mul_eq_zero, not_or]

/-- **Support commutes with filtering.** -/
theorem support_bayes_eq_filt [Fintype M] (T : M → M → ℝ≥0) (L : M → O → ℝ≥0) (p₀ : M → ℝ≥0) (y : ℕ → O) :
    ∀ k, supp (bayes T L p₀ y k) =
      filt (fun m m' => T m m' ≠ 0) (fun m o => L m o ≠ 0) (supp p₀) y k := by
  intro k
  induction k with
  | zero => simp [bayes, filt, supp_update]
  | succ k ih => simp [bayes, filt, supp_update, supp_predict, ih]

/-- **The support is the set of conditions reached by a compatible history.** -/
theorem support_bayes_eq_consistent [Fintype M] (T : M → M → ℝ≥0) (L : M → O → ℝ≥0) (p₀ : M → ℝ≥0)
    (y : ℕ → O) (k : ℕ) :
    supp (bayes T L p₀ y k) =
      {m | ∃ x : ℕ → M, x 0 ∈ supp p₀ ∧ (∀ i < k, T (x i) (x (i + 1)) ≠ 0) ∧
        (∀ i ≤ k, L (x i) (y i) ≠ 0) ∧ x k = m} := by
  rw [support_bayes_eq_filt]
  exact (consistent_eq_filt _ _ _ _ k).symm

/-- **A strictly positive likelihood preserves the support exactly.** -/
theorem positive_likelihood_support (L : M → O → ℝ≥0) (hL : ∀ m o, L m o ≠ 0) (y : O)
    (p : M → ℝ≥0) : supp (update L y p) = supp p := by
  rw [supp_update]
  ext m
  simp [restrict, hL]

/-! ## Conditional mean versus best affine estimate -/

/-- Mean squared error of the affine estimate `a + b Y` of `X = Y²`, `Y` uniform on `{-1,0,1}`. -/
noncomputable def affineMSE (a b : ℝ) : ℝ :=
  ((1 - (a + b * (-1))) ^ 2 + (0 - (a + b * 0)) ^ 2 + (1 - (a + b * 1)) ^ 2) / 3

/-- Mean squared error of the conditional mean `E[X | Y] = Y²`. -/
noncomputable def condMeanMSE : ℝ :=
  (((-1 : ℝ) ^ 2 - (-1) ^ 2) ^ 2 + ((0 : ℝ) ^ 2 - 0 ^ 2) ^ 2 + ((1 : ℝ) ^ 2 - 1 ^ 2) ^ 2) / 3

/-- **The conditional mean beats every affine estimate without any Gaussian assumption.** -/
theorem kalman_correction :
    condMeanMSE = 0 ∧ (∀ a b : ℝ, 2 / 9 ≤ affineMSE a b) ∧ affineMSE (2 / 3) 0 = 2 / 9 := by
  refine ⟨by norm_num [condMeanMSE], fun a b => ?_, by norm_num [affineMSE]⟩
  unfold affineMSE
  nlinarith [sq_nonneg (a - 2 / 3), sq_nonneg b]

end B3A09.Probabilistic
