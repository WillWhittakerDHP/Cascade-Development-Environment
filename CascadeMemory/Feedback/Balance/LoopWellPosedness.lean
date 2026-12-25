import Cascade.Assembly
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Well-posedness of a scalar feedback loop

For a pooled member response `pool` with slope at least `m > 0` (`SlopeAgg`), a target `tgt`, a gain `h ≥ 0` and a drive
`u`, the loop equation is

    pool s = tgt (u − h s).

* **Well-posedness.**  If the target is continuous, its *downward* slope is at most `c` (`DownSlope`) and `c h < m`,
  there is exactly one real solution for every drive (`unified_exists_unique`), the one-dimensional case of the
  Zarantonello/Minty–Browder theorem on strongly monotone maps.
* **Two routes to its hypothesis.**  A monotone target has `c = 0` (`downSlope_of_monotone`) and allows any gain.  A
  `Λ`-Lipschitz target has `c = Λ` (`downSlope_of_lipschitz`) and needs the small-gain condition `Λ h < m`
  (`small_gain_nonlinear_pool`); it may be antitone, which is *positive* feedback.  Neither route contains the other:
  `tgt y = 2 y` with `m = h = 1` (`Regimes.high_gain_monotone`) and `tgt y = −y/2` (`Regimes.small_gain_positive`).
* **Sensitivity and tolerance.**  `unified_rate` bounds the change of the balance by the change of the drive, for fixed
  laws, and `unified_tolerance` turns a tolerance on the drive into one on the criterion `s ∈ [a, b]`.
* **At `c h = m` both existence and uniqueness can fail** (`zero_margin_balance_iff` in `CertificateReach`).  The
  condition is not necessary: `Scalar.Examples` has unique balances at and beyond the boundary.
* **Iteration.**  The iterates of a real map with Lipschitz constant `q` approach a fixed point at the rate `q ^ n`
  (`iterate_sub_fixed_le`).
-/

set_option autoImplicit false

namespace Cascade.Feedback.Balance

noncomputable section

theorem iterate_sub_fixed_le {f : ℝ → ℝ} {q : ℝ} (h : ∀ a b, |f a - f b| ≤ q * |a - b|) {x : ℝ} (hx : f x = x)
    (y : ℝ) (n : ℕ) : |f^[n] y - x| ≤ q ^ n * |y - x| := by
  have hq : 0 ≤ q := by simpa using (abs_nonneg _).trans (h 1 0)
  lift q to NNReal using hq
  simpa [Function.iterate_fixed hx, Real.dist_eq] using
    ((LipschitzWith.of_dist_le_mul (K := q) h).iterate n).dist_le_mul y x

/-- A pooled response with slope at least `m > 0`. -/
structure SlopeAgg (F : ℝ → ℝ) (m : ℝ) : Prop where
  pos : 0 < m
  cont : Continuous F
  slope : ∀ s t : ℝ, s ≤ t → m * (t - s) ≤ F t - F s

namespace SlopeAgg

variable {F : ℝ → ℝ} {m : ℝ}

theorem strictMono (h : SlopeAgg F m) : StrictMono F := fun s t hst => by
  have h1 := h.slope s t hst.le
  have h2 : 0 < m * (t - s) := mul_pos h.pos (by linarith)
  linarith

theorem injective (h : SlopeAgg F m) : Function.Injective F := h.strictMono.injective

theorem surjective (h : SlopeAgg F m) : Function.Surjective F := by
  intro y
  have hm := h.pos
  set lo := -(|y - F 0| / m) - 1
  set hi := |y - F 0| / m + 1
  have hlo : lo ≤ 0 := by have := div_nonneg (abs_nonneg (y - F 0)) hm.le; linarith
  have hhi : 0 ≤ hi := by have := div_nonneg (abs_nonneg (y - F 0)) hm.le; linarith
  have e1 : m * (0 - lo) = |y - F 0| + m := by
    simp only [lo]; field_simp; ring
  have e2 : m * (hi - 0) = |y - F 0| + m := by
    simp only [hi]; field_simp; ring
  have a1 := h.slope lo 0 hlo
  have a2 := h.slope 0 hi hhi
  have b1 := neg_abs_le (y - F 0)
  have b2 := le_abs_self (y - F 0)
  have hFlo : F lo ≤ y := by linarith
  have hFhi : y ≤ F hi := by linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith) h.cont.continuousOn ⟨hFlo, hFhi⟩
  exact ⟨s, hs⟩

end SlopeAgg

variable {pool tgt : ℝ → ℝ} {m Λ h : ℝ}

/-- The residual of the loop at drive `u`: its zeros are the balances. -/
def loopG (pool tgt : ℝ → ℝ) (h u : ℝ) : ℝ → ℝ := fun s => pool s - tgt (u - h * s)

/-! ## Well-posedness, sensitivity and tolerance -/

/-- The target falls at most at rate `c`. -/
def DownSlope (tgt : ℝ → ℝ) (c : ℝ) : Prop := ∀ y y', y' ≤ y → -(c * (y - y')) ≤ tgt y - tgt y'

theorem residual_slope {c : ℝ} (hS : SlopeAgg pool m) (hd : DownSlope tgt c) (hh : 0 ≤ h) (u : ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    (m - c * h) * (b - a) ≤ loopG pool tgt h u b - loopG pool tgt h u a := by
  have h1 := hS.slope a b hab
  have h2 := hd (u - h * a) (u - h * b) (by nlinarith)
  have e : c * (u - h * a - (u - h * b)) = c * h * (b - a) := by ring
  rw [e] at h2
  simp only [loopG]
  nlinarith

theorem unified_exists_unique {c : ℝ} (hS : SlopeAgg pool m) (hc : Continuous tgt) (hd : DownSlope tgt c)
    (hh : 0 ≤ h) (hgain : c * h < m) (u : ℝ) : ∃! s, pool s = tgt (u - h * s) := by
  have hG : SlopeAgg (loopG pool tgt h u) (m - c * h) :=
    ⟨by linarith, hS.cont.sub (hc.comp (continuous_const.sub (continuous_const.mul continuous_id))),
      fun a b hab => residual_slope hS hd hh u hab⟩
  obtain ⟨s, hs⟩ := hG.surjective 0
  refine ⟨s, by simp only [loopG] at hs; linarith, fun t ht => hG.injective ?_⟩
  have ht' : pool t = tgt (u - h * t) := ht
  simp only [loopG] at hs ⊢
  linarith

theorem downSlope_of_monotone (hm : Monotone tgt) : DownSlope tgt 0 := fun y y' hy => by
  have := hm hy; simp; linarith

theorem downSlope_of_lipschitz (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) : DownSlope tgt Λ :=
  fun y y' hy => by
    have := hL y y'
    rw [abs_of_nonneg (by linarith : 0 ≤ y - y')] at this
    have := neg_abs_le (tgt y - tgt y')
    linarith

theorem unified_rate {c : ℝ} (hS : SlopeAgg pool m) (hd : DownSlope tgt c)
    (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) (hh : 0 ≤ h) {u u' s s' : ℝ}
    (hs : pool s = tgt (u - h * s)) (hs' : pool s' = tgt (u' - h * s')) :
    (m - c * h) * |s - s'| ≤ Λ * |u - u'| := by
  have g0 : loopG pool tgt h u s = 0 := by simp only [loopG]; linarith
  have g1 : loopG pool tgt h u s' = tgt (u' - h * s') - tgt (u - h * s') := by
    simp only [loopG]; linarith
  have hb : |loopG pool tgt h u s'| ≤ Λ * |u - u'| := by
    rw [g1]
    have := hL (u' - h * s') (u - h * s')
    have e : u' - h * s' - (u - h * s') = u' - u := by ring
    rwa [e, abs_sub_comm u' u] at this
  rcases le_total s s' with hle | hle
  · have := residual_slope hS hd hh u hle
    rw [abs_of_nonpos (by linarith : s - s' ≤ 0)]
    have := le_abs_self (loopG pool tgt h u s')
    nlinarith
  · have := residual_slope hS hd hh u hle
    rw [abs_of_nonneg (by linarith : 0 ≤ s - s')]
    have := neg_abs_le (loopG pool tgt h u s')
    nlinarith

theorem unified_tolerance {c a b u δ s : ℝ} (hS : SlopeAgg pool m) (hd : DownSlope tgt c)
    (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) (hh : 0 ≤ h) (hgain : c * h < m) (hΛ : 0 ≤ Λ)
    (hs : pool s = tgt (u - h * s)) (hlo : a + Λ * δ / (m - c * h) ≤ s)
    (hhi : s + Λ * δ / (m - c * h) ≤ b) {u' s' : ℝ} (hu : |u - u'| ≤ δ)
    (hs' : pool s' = tgt (u' - h * s')) : a ≤ s' ∧ s' ≤ b := by
  have hr := unified_rate hS hd hL hh hs hs'
  have hpos : 0 < m - c * h := by linarith
  have h1 : (m - c * h) * |s - s'| ≤ Λ * δ := hr.trans (mul_le_mul_of_nonneg_left hu hΛ)
  have h2 : |s - s'| ≤ Λ * δ / (m - c * h) := by rw [le_div_iff₀ hpos]; linarith
  have h3 := abs_sub_le_iff.1 h2
  constructor <;> linarith [h3.1, h3.2]

/-! ## The small-gain route -/

theorem small_gain_nonlinear_pool (hS : SlopeAgg pool m)
    (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) (hh : 0 ≤ h) (hgain : Λ * h < m) (u : ℝ) :
    ∃! s, pool s = tgt (u - h * s) := by
  have hc : Continuous tgt := by
    rcases le_or_gt Λ 0 with hΛ | hΛ
    · have : ∀ x y, tgt x = tgt y := fun x y => by
        have := hL x y
        have := abs_nonneg (tgt x - tgt y)
        have := mul_nonpos_of_nonpos_of_nonneg hΛ (abs_nonneg (x - y))
        exact sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith))
      have e : tgt = fun _ => tgt 0 := funext fun x => this x 0
      rw [e]; exact continuous_const
    · refine Metric.continuous_iff.2 fun b ε hε => ⟨ε / Λ, div_pos hε hΛ, fun a ha => ?_⟩
      rw [Real.dist_eq] at ha ⊢
      calc |tgt a - tgt b| ≤ Λ * |a - b| := hL a b
        _ < Λ * (ε / Λ) := mul_lt_mul_of_pos_left ha hΛ
        _ = ε := by field_simp
  exact unified_exists_unique hS hc (downSlope_of_lipschitz hL) hh hgain u

/-! ## Regimes -/

namespace Regimes

theorem high_gain_monotone (u : ℝ) : ∃! s : ℝ, 1 * s = 2 * (u - 1 * s) := by
  refine ⟨2 * u / 3, by ring, fun s hs => by linarith⟩

theorem high_gain_not_small : ¬ ((2 : ℝ) * 1 < 1) := by norm_num

theorem small_gain_positive (u : ℝ) : ∃! s : ℝ, 1 * s = -(1 / 2) * (u - 1 * s) := by
  refine ⟨-u, by ring, fun s hs => by linarith⟩

theorem small_gain_positive_antitone : ¬ Monotone (fun y : ℝ => -(1 / 2) * y) := by
  intro hm
  have := hm (show (0 : ℝ) ≤ 1 by norm_num)
  norm_num at this

end Regimes

end

end Cascade.Feedback.Balance
