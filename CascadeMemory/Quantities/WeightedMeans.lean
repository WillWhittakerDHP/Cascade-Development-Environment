import CascadeMemory.Observation.Recovery.OneEquation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# What one weighted mean says about another

The mean of `x` with the weights `w` is `univ.centerMass w x`, that is `(∑ i, w i)⁻¹ * ∑ i, w i * x i`, for example over
occurrences with their durations as weights, or with equal weights.

* One weighted sum settles another exactly when the weights of the other are a multiple of its own
  (`sum_settles_sum_iff`).
* Two weighted means are the same exactly when their normalized weights are equal (`mean_eq_iff`).  If neither sum of
  weights is `0`, one weighted mean settles another exactly when the two are the same mean (`mean_settles_mean_iff`).
* If the weights do not sum to `0`, then for known `x` the mean of `y` settles the mean of the product `x * y` exactly
  when `x` is constant where the weights are not `0` (`mean_settles_mean_mul_iff`).
-/

set_option autoImplicit false

namespace Cascade.Quantities

open Finset Observation.Recovery.OneEquation

variable {ι K : Type*} [Fintype ι] [Field K] {w w' x : ι → K}

theorem sum_settles_sum_iff :
    (∀ x y : ι → K, ∑ i, w i * x i = ∑ i, w i * y i → ∑ i, w' i * x i = ∑ i, w' i * y i) ↔
      ∃ k, ∀ i, w' i = k * w i := by
  constructor
  · intro H
    obtain ⟨h0, h⟩ := forall_ker_self_iff.1 fun x hx => by simpa using H x 0 (by simpa using hx)
    by_cases hw : ∀ i, w i = 0
    · exact ⟨0, fun i => by simp [h0 hw]⟩
    · push Not at hw
      obtain ⟨j, hj⟩ := hw
      exact ⟨w' j / w j, fun i => by field_simp; exact h i j⟩
  · rintro ⟨k, hk⟩ x y h
    simp only [hk, mul_assoc, ← mul_sum, h]

private theorem mean_eq (w x : ι → K) : univ.centerMass w x = (∑ i, w i * x i) / ∑ i, w i := by
  simp only [centerMass, smul_eq_mul, div_eq_inv_mul]

theorem mean_eq_iff :
    (∀ x : ι → K, univ.centerMass w' x = univ.centerMass w x) ↔ ∀ i, w' i / ∑ j, w' j = w i / ∑ j, w j := by
  classical
  constructor
  · intro H i
    simpa [mean_eq, Pi.single_apply] using H (Pi.single i 1)
  · intro H x
    simp only [mean_eq, sum_div, mul_div_right_comm, H]

theorem mean_settles_mean_iff (hw : ∑ i, w i ≠ 0) (hw' : ∑ i, w' i ≠ 0) :
    (∀ x y : ι → K, univ.centerMass w x = univ.centerMass w y → univ.centerMass w' x = univ.centerMass w' y) ↔
      ∀ x : ι → K, univ.centerMass w' x = univ.centerMass w x := by
  refine ⟨fun H => ?_, fun H x y h => by rw [H, H, h]⟩
  simp only [mean_eq, div_left_inj' hw, div_left_inj' hw'] at H
  obtain ⟨k, hk⟩ := sum_settles_sum_iff.1 H
  have hk0 : k ≠ 0 := by rintro rfl; simp [hk] at hw'
  exact mean_eq_iff.2 fun i => by simp only [hk, ← mul_sum, mul_div_mul_left _ _ hk0]

theorem mean_settles_mean_mul_iff (hw : ∑ i, w i ≠ 0) :
    (∀ y z : ι → K, univ.centerMass w y = univ.centerMass w z →
      univ.centerMass w (fun i => x i * y i) = univ.centerMass w fun i => x i * z i) ↔
      ∀ i j, w i ≠ 0 → w j ≠ 0 → x i = x j := by
  simp only [mean_eq, div_left_inj' hw, ← mul_assoc]
  rw [sum_settles_sum_iff (w := w) (w' := fun i => w i * x i)]
  constructor
  · rintro ⟨k, hk⟩ i j hi hj
    have e i (hi : w i ≠ 0) : x i = k := mul_left_cancel₀ hi ((hk i).trans (mul_comm _ _))
    rw [e i hi, e j hj]
  · intro H
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hw
    refine ⟨x j, fun i => ?_⟩
    by_cases hi : w i = 0
    · simp [hi]
    · rw [H i j hi hj, mul_comm]

end Cascade.Quantities
