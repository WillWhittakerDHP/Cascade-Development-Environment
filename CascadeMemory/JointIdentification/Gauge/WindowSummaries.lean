import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Averages of sinusoids over a window

The average of a sinusoid of frequency `ν ≠ 0` over a window of width `w ≠ 0` is the sinusoid at the middle of the
window, times `sin (π ν w) / (π ν w)` (`window_average_sin`).  This is zero when `ν` is a nonzero multiple of `1 / w`
(`window_average_eq_zero`).  The signal `sin 2πt + sin 2π√2t` has no period but `0`, while its averages over windows of
width `1` are a sinusoid whose periods are the multiples of `1 / √2` (`unit_window_aliases`).
-/

set_option autoImplicit false

open Real

namespace Cascade.JointIdentification.Gauge

theorem window_average_sin {w ν : ℝ} (hw : w ≠ 0) (hν : ν ≠ 0) (φ t : ℝ) :
    (1 / w) * ∫ s in t..t + w, sin (2 * π * ν * s + φ) =
      sin (π * ν * w) / (π * ν * w) * sin (2 * π * ν * (t + w / 2) + φ) := by
  have h : 2 * π * ν ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_add (fun x => sin x) h, integral_sin, cos_sub_cos, smul_eq_mul,
    show (2 * π * ν * t + φ + (2 * π * ν * (t + w) + φ)) / 2 = 2 * π * ν * (t + w / 2) + φ by ring,
    show (2 * π * ν * t + φ - (2 * π * ν * (t + w) + φ)) / 2 = -(π * ν * w) by ring, sin_neg]
  field_simp

theorem window_average_eq_zero {w : ℝ} (hw : w ≠ 0) {k : ℤ} (hk : k ≠ 0) (φ t : ℝ) :
    (1 / w) * ∫ s in t..t + w, sin (2 * π * (k / w) * s + φ) = 0 := by
  rw [window_average_sin hw (by positivity), show π * (k / w) * w = k * π by field_simp, sin_int_mul_pi]
  simp

private theorem periodic_sin_iff {A a b c : ℝ} (hA : A ≠ 0) (ha : a ≠ 0) :
    Function.Periodic (fun t => A * sin (a * t + b)) c ↔ ∃ k : ℤ, k * (2 * π) = a * c := by
  rw [← cos_eq_one_iff]
  constructor
  · intro h
    have := mul_left_cancel₀ hA (h ((π / 2 - b) / a))
    rwa [show a * ((π / 2 - b) / a + c) + b = a * c + π / 2 by field_simp; ring,
      show a * ((π / 2 - b) / a) + b = π / 2 by field_simp; ring, sin_add_pi_div_two, sin_pi_div_two] at this
  · intro h t
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 h
    simp only
    rw [show a * (t + c) + b = a * t + b + k * (2 * π) by rw [hk]; ring, sin_add_int_mul_two_pi]

theorem unit_window_aliases :
    let g : ℝ → ℝ := fun t => sin (2 * π * t) + sin (2 * π * √2 * t)
    let avg : ℝ → ℝ := fun t => ∫ s in t..t + 1, g s
    let A := sin (π * √2) / (π * √2)
    (∀ c, Function.Periodic g c → c = 0) ∧ (∀ t, avg t = A * sin (2 * π * √2 * (t + 1 / 2))) ∧
      (∀ c, Function.Periodic avg c ↔ ∃ k : ℤ, c = k * (1 / √2)) ∧ |A + 0.22| < 0.01 := by
  intro g avg A
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h1 : (1.414 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num)
  have h1' : √2 < 1.415 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have havg (t : ℝ) : avg t = A * sin (2 * π * √2 * (t + 1 / 2)) := by
    have e1 := window_average_eq_zero one_ne_zero one_ne_zero 0 t
    have e2 := window_average_sin one_ne_zero h2.ne' 0 t
    simp only [Int.cast_one, div_one, one_mul, mul_one, add_zero] at e1 e2
    rw [← e2, ← zero_add (∫ s in t..t + 1, _), ← e1]
    exact intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hA : |A + 0.22| < 0.01 := by
    have e : sin (π * √2) = -cos (π * √2 - 3 * π / 2) := by
      rw [show π * √2 - 3 * π / 2 = π * √2 + π / 2 - 2 * π by ring, cos_sub_two_pi, cos_add_pi_div_two, neg_neg]
    have l := one_sub_sq_div_two_le_cos (x := π * √2 - 3 * π / 2)
    have u := cos_le_one (π * √2 - 3 * π / 2)
    have b1 : 4.44 < π * √2 := by nlinarith
    have b2 : π * √2 < 4.446 := by nlinarith
    have hA' : A = -cos (π * √2 - 3 * π / 2) / (π * √2) := by rw [← e]
    rw [abs_lt, hA', ← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity), ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith
  have hA0 : A ≠ 0 := by
    rintro h
    norm_num [h] at hA
  have hper (c : ℝ) : Function.Periodic avg c ↔ ∃ k : ℤ, c = k * (1 / √2) := by
    rw [show avg = fun t => A * sin (2 * π * √2 * t + 2 * π * √2 * (1 / 2)) from
      funext fun t => by rw [havg, mul_add], periodic_sin_iff hA0 (by positivity)]
    refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
    · field_simp
      nlinarith [pi_pos, mul_left_cancel₀ (two_pi_pos.ne') (show 2 * π * (c * √2) = 2 * π * k by linarith)]
    · rw [h]; field_simp
  refine ⟨fun c hc => ?_, havg, hper, hA⟩
  have hc' : Function.Periodic avg c := fun t => by
    simp only [avg]
    rw [show t + c + 1 = t + 1 + c by ring, ← intervalIntegral.integral_comp_add_right]
    simp only [hc _]
  obtain ⟨k, hk⟩ := (hper c).1 hc'
  have h1c : Function.Periodic (fun t => 1 * sin (2 * π * t + 0)) c := fun t => by
    have e := hc t
    have : sin (2 * π * √2 * (t + c)) = sin (2 * π * √2 * t) := by
      rw [show 2 * π * √2 * (t + c) = 2 * π * √2 * t + k * (2 * π) by rw [hk]; field_simp, sin_add_int_mul_two_pi]
    simp only [g, this] at e
    simpa using e
  obtain ⟨m, hm⟩ := (periodic_sin_iff one_ne_zero (by positivity)).1 h1c
  have hm' : c = m := by nlinarith [mul_left_cancel₀ (two_pi_pos.ne') (show 2 * π * m = 2 * π * c by linarith)]
  by_contra h0
  have hm0 : m ≠ 0 := fun h => h0 (by simp [hm', h])
  refine irrational_sqrt_two ⟨k / m, ?_⟩
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  push_cast
  rw [div_eq_iff this, ← hm', hk]
  field_simp

end Cascade.JointIdentification.Gauge
