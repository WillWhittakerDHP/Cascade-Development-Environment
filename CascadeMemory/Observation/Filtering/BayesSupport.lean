import CascadeMemory.Observation.Filtering.SetMembership
import Mathlib.Tactic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Bayes filtering on a finite carrier and its support

The support of the unnormalized Bayes filter is at each time the set-membership filter `filt` for the relations
"positive transition weight" and "positive likelihood" (`support_bayes_eq_filt`), hence the set of conditions reached
by a compatible history of positive weight (`support_bayes_eq_consistent`).  A strictly positive likelihood leaves the
support of every weight function as it is (`positive_likelihood_support`).

With `Y` uniform on `{-1, 0, 1}` and `X = Y²`, the conditional mean `Y²` has squared error zero, and the least squared
error of an affine estimate `a + b Y` is `2/9`, attained at `(2/3, 0)` (`kalman_correction`).
-/

namespace Cascade.Observation.Filtering

open Cascade.Family Filtering
open Function (support)
open _root_.Organization.Incidence (exImg)
open scoped NNReal BigOperators

variable {M O : Type}

/-- Prediction: `p'(m') = Σ_m p(m) T(m, m')`. -/
def predict [Fintype M] (T : M → M → ℝ≥0) (p : M → ℝ≥0) (m' : M) : ℝ≥0 := ∑ m, p m * T m m'

/-- Update by a likelihood. -/
def update (L : M → O → ℝ≥0) (y : O) (p : M → ℝ≥0) (m : M) : ℝ≥0 := p m * L m y

/-- The unnormalized Bayes filter.  Its nonzero values, divided by their total, are a posterior when `p₀`, `T` and
`L` are normalized and the joint law factorizes into Markov steps and readings that depend only on the present state
(`bayes_eq_sum_paths`).  An inconsistent record gives the zero function. -/
def bayes [Fintype M] (T : M → M → ℝ≥0) (L : M → O → ℝ≥0) (p₀ : M → ℝ≥0) (y : ℕ → O) : ℕ → M → ℝ≥0
  | 0 => update L (y 0) p₀
  | k + 1 => update L (y (k + 1)) (predict T (bayes T L p₀ y k))

theorem supp_update (L : M → O → ℝ≥0) (y : O) (p : M → ℝ≥0) :
    support (update L y p) = restrict (support p) (fun m => L m y ≠ 0) := by
  ext m
  simp [update, restrict]

theorem supp_predict [Fintype M] (T : M → M → ℝ≥0) (p : M → ℝ≥0) :
    support (predict T p) = exImg (fun m m' => T m m' ≠ 0) (support p) := by
  ext m'
  simp only [Function.mem_support, predict, Set.mem_ofPred_eq, exImg, ne_eq]
  rw [Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, not_forall, mul_eq_zero, not_or]

theorem support_bayes_eq_filt [Fintype M] (T : M → M → ℝ≥0) (L : M → O → ℝ≥0) (p₀ : M → ℝ≥0) (y : ℕ → O) :
    ∀ k, support (bayes T L p₀ y k) =
      filt (fun m m' => T m m' ≠ 0) (fun m o => L m o ≠ 0) (support p₀) y k := by
  intro k
  induction k with
  | zero => simp [bayes, filt, supp_update]
  | succ k ih => simp [bayes, filt, supp_update, supp_predict, ih]

theorem support_bayes_eq_consistent [Fintype M] (T : M → M → ℝ≥0) (L : M → O → ℝ≥0) (p₀ : M → ℝ≥0)
    (y : ℕ → O) (k : ℕ) :
    support (bayes T L p₀ y k) =
      {m | ∃ x : ℕ → M, x 0 ∈ support p₀ ∧ (∀ i < k, T (x i) (x (i + 1)) ≠ 0) ∧
        (∀ i ≤ k, L (x i) (y i) ≠ 0) ∧ x k = m} := by
  rw [support_bayes_eq_filt]
  exact (consistent_eq_filt _ _ _ _ k).symm

theorem positive_likelihood_support (L : M → O → ℝ≥0) (hL : ∀ m o, L m o ≠ 0) (y : O)
    (p : M → ℝ≥0) : support (update L y p) = support p := by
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

theorem kalman_correction :
    condMeanMSE = 0 ∧ (∀ a b : ℝ, 2 / 9 ≤ affineMSE a b) ∧ affineMSE (2 / 3) 0 = 2 / 9 := by
  refine ⟨by norm_num [condMeanMSE], fun a b => ?_, by norm_num [affineMSE]⟩
  unfold affineMSE
  nlinarith [sq_nonneg (a - 2 / 3), sq_nonneg b]

end Cascade.Observation.Filtering
