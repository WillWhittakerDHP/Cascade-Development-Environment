import Mathlib

/-!
# Nontransitive closeness, and unobserved decay

* `Closeness.not_transitive`: for `ε > 0`, `0` is within `ε` of `ε` and `ε` of `2ε`, but `0` is not within `ε` of
  `2ε`.  So closeness within `ε` is not transitive.
* `Decay.*`: with `x_n = 2^(-n) x₀` and an identically zero reading, the current possible family at every stage is all
  of `ℝ` when `x₀` is unrestricted, and is `[-2^(-n) R, 2^(-n) R]` when `|x₀| ≤ R` is supplied.
  Every trajectory tends to `0`, yet without the bound the criterion `|x_n| ≤ τ`, for `τ > 0`, stays open at every
  stage; with the bound it is settled from the first stage with `2^(-n) R ≤ τ` on (`tolerance_settled`).
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cascade.Observation.Recovery.ToleranceAndDecay.Closeness

def Close (ε x y : ℝ) : Prop := |x - y| ≤ ε

theorem not_transitive {ε : ℝ} (hε : 0 < ε) :
    Close ε 0 ε ∧ Close ε ε (2 * ε) ∧ ¬ Close ε 0 (2 * ε) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Close, abs_of_pos hε]
  · unfold Close
    rw [show ε - 2 * ε = -ε by ring, abs_neg, abs_of_pos hε]
  · unfold Close
    rw [show (0 : ℝ) - 2 * ε = -(2 * ε) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith

end Cascade.Observation.Recovery.ToleranceAndDecay.Closeness

namespace Cascade.Observation.Recovery.ToleranceAndDecay.Decay

/-- The state after `n` steps of halving. -/
noncomputable def state (n : ℕ) (x₀ : ℝ) : ℝ := (2 : ℝ)⁻¹ ^ n * x₀

/-- Current possible states at stage `n` from an admitted initial family (the reading is identically
zero, so it excludes nothing). -/
noncomputable def current (P : Set ℝ) (n : ℕ) : Set ℝ := state n '' P

theorem current_univ (n : ℕ) : current Set.univ n = Set.univ := by
  ext y
  simp only [current, Set.image_univ, Set.mem_range, Set.mem_univ, iff_true]
  refine ⟨2 ^ n * y, ?_⟩
  simp only [state]
  rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]

theorem current_bounded (R : ℝ) (n : ℕ) :
    current {x | |x| ≤ R} n = Set.Icc (-((2 : ℝ)⁻¹ ^ n * R)) ((2 : ℝ)⁻¹ ^ n * R) := by
  have hc : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  ext y
  simp only [current, state, Set.mem_image, Set.mem_setOf_eq, Set.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := abs_le.1 hx
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨2 ^ n * y, ?_, ?_⟩
    · rw [abs_le]
      have h2n : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
        rw [← mul_pow]; norm_num
      have hpos : (0 : ℝ) < 2 ^ n := by positivity
      have e : (2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n * R) = R := by
        rw [← mul_assoc, h2n, one_mul]
      have e' : (2 : ℝ) ^ n * -((2 : ℝ)⁻¹ ^ n * R) = -R := by
        rw [mul_neg, e]
      constructor
      · have := mul_le_mul_of_nonneg_left h1 hpos.le
        rw [e'] at this; exact this
      · have := mul_le_mul_of_nonneg_left h2 hpos.le
        rw [e] at this; exact this
    · rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]

theorem tolerance_settled :
    (∀ x, Filter.Tendsto (fun n => state n x) Filter.atTop (nhds 0)) ∧
      (∀ τ > 0, ∀ n, (∃ y ∈ current Set.univ n, |y| ≤ τ) ∧ ∃ y ∈ current Set.univ n, τ < |y|) ∧
      ∀ R τ n, (2 : ℝ)⁻¹ ^ n * R ≤ τ → ∀ m ≥ n, ∀ y ∈ current {x | |x| ≤ R} m, |y| ≤ τ := by
  refine ⟨fun x => ?_, fun τ hτ n => ?_, fun R τ n h m hm y hy => ?_⟩
  · simpa [state] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_const x
  · simp only [current_univ, Set.mem_univ, true_and]
    exact ⟨⟨0, by simpa using hτ.le⟩, τ + 1, (lt_add_one τ).trans_le (le_abs_self _)⟩
  · obtain ⟨x, hx, rfl⟩ := hy
    have hR : 0 ≤ R := (abs_nonneg x).trans hx
    rw [state, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) hx (abs_nonneg _) (by positivity)).trans h

end Cascade.Observation.Recovery.ToleranceAndDecay.Decay
