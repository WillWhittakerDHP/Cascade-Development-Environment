import Cascade.Assembly
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Feedback: which hypotheses earn a well-posed loop, and what fails without them (B3-A08, on N-r2)

Nothing here is adopted.  Books I–II are imported, not changed.

## Transfer and extension of the historical `ASIMath.Feedback` core

The replay's `Feedback.lean` (Second Assembly basis) proves, for a pooled member response `pool` with
slope at least `m > 0`, a monotone `Λ`-Lipschitz target `tgt`, gain `h > 0` and a drive `u`, that the
loop equation

    pool s = tgt (u − h s)

has a solution under bracket hypotheses, that it is unique, and that `m |s − s'| ≤ Λ |u − u'|`.  Those
proofs use only Mathlib real analysis.  This file **re-proves the core directly on N-r2's Mathlib pin**
(`SlopeAgg`, `loop_slope`, `loop_unique`, `loop_rate`), so the transfer is by fresh elaboration rather
than by citation; the organized-whole wrappers (`ConnFits`, `connDyn`) are not transferred.

It then develops what the historical file left as scope notes:

* `loop_exists_global`: on the whole line the bracket hypotheses are unnecessary — the slope bound
  alone forces a solution for every drive.  The replay's brackets come from its domain restrictions
  (`s ≥ s₀`, nonnegative reference), not from the loop.
* **Two routes, then one theorem.**
  - *Monotone route* (the historical class): monotone target, any gain (`loop_exists_unique`).
  - *Small-gain route* (Banach): any `Λ`-Lipschitz target, linear pool `k s`, `Λ h < k`
    (`small_gain_exists_unique`).  The target may be antitone: this is *positive* feedback.
  - Neither contains the other (`Regimes.high_gain_monotone`, `Regimes.small_gain_positive`) — but the
    independent critic showed both are corollaries of one incremental-slope condition: downward target
    slope at most `c` and `c h < m` (`unified_exists_unique`, re-proved here).  The monotone part of a
    target is free; only its antitone part is charged against the pooled slope.  This is the
    one-dimensional strong-monotonicity (Zarantonello/Minty–Browder) theorem, the honest content of
    "incremental passivity" for this loop.  The sign of the loop matters only through `c`.
  - New here: `unified_rate` and `unified_tolerance` extend sensitivity and tolerance transfer to the
    whole unified class, positive feedback included.
* **Failures sit on the boundary `c h = m`.**  `Regimes.continuum`: at unit positive loop gain every
  value solves the loop; `Regimes.none`: with an offset there is no solution.  Non-unique and
  unavailable responses are exactly what a static "balance" vocabulary cannot see.
* **From sensitivity to tolerance.**  `tolerance_margin` (monotone class): if the whole criterion is `s ∈ [a, b]` and the
  current loop solution sits at distance at least `Λ δ / m` inside the band, every drive within `δ`
  keeps the criterion.  A tolerance on the environment becomes a tolerance on the whole condition
  through a *derived* sensitivity, not by stipulation.

Static balance, dynamic feedback and technical passivity remain distinct: nothing here concerns time,
stability of a trajectory, or energy.  The loop equation is an instantaneous joint constraint whose
solution set is studied as a function of the drive.
-/

set_option autoImplicit false

namespace B3A08.Feedback

noncomputable section

/-- A pooled response with slope at least `m > 0` (the replay's `SlopeAgg`, re-stated). -/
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

/-- **Global surjectivity**: a slope bound on the whole line reaches every value. -/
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

/-- The loop balance at drive `u`. -/
def loopG (pool tgt : ℝ → ℝ) (h u : ℝ) : ℝ → ℝ := fun s => pool s - tgt (u - h * s)

/-- **The loop keeps the pooled slope** under a monotone, continuous target and positive gain. -/
theorem loop_slope (hS : SlopeAgg pool m) (hm : Monotone tgt) (hc : Continuous tgt) (hh : 0 < h) (u : ℝ) :
    SlopeAgg (loopG pool tgt h u) m where
  pos := hS.pos
  cont := hS.cont.sub (hc.comp (continuous_const.sub (continuous_const.mul continuous_id)))
  slope := fun s t hst => by
    have h1 := hS.slope s t hst
    have h3 : h * s ≤ h * t := mul_le_mul_of_nonneg_left hst hh.le
    have h2 : tgt (u - h * t) ≤ tgt (u - h * s) := hm (by linarith)
    simp only [loopG]
    linarith

/-- **Existence and uniqueness on the whole line** (monotone route): no bracket is needed. -/
theorem loop_exists_unique (hS : SlopeAgg pool m) (hm : Monotone tgt) (hc : Continuous tgt) (hh : 0 < h)
    (u : ℝ) : ∃! s, pool s = tgt (u - h * s) := by
  have hG := loop_slope hS hm hc hh u
  obtain ⟨s, hs⟩ := hG.surjective 0
  refine ⟨s, by simp only [loopG] at hs; linarith, fun t ht => hG.injective ?_⟩
  have ht' : pool t = tgt (u - h * t) := ht
  simp only [loopG] at hs ⊢
  linarith

theorem loop_exists_global (hS : SlopeAgg pool m) (hm : Monotone tgt) (hc : Continuous tgt) (hh : 0 < h)
    (u : ℝ) : ∃ s, pool s = tgt (u - h * s) :=
  (loop_exists_unique hS hm hc hh u).exists

/-- **Sensitivity** (the replay's `feed_rate`, re-proved): `m |s − s'| ≤ Λ |u − u'|`. -/
theorem loop_rate (hS : SlopeAgg pool m) (hm : Monotone tgt)
    (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) (hh : 0 < h) {u u' s s' : ℝ}
    (hs : pool s = tgt (u - h * s)) (hs' : pool s' = tgt (u' - h * s')) :
    m * |s - s'| ≤ Λ * |u - u'| := by
  rcases le_total s s' with hle | hle
  · have h1 := hS.slope s s' hle
    have h3 : h * s ≤ h * s' := mul_le_mul_of_nonneg_left hle hh.le
    have h2 : tgt (u' - h * s') ≤ tgt (u' - h * s) := hm (by linarith)
    have h5 := hL (u' - h * s) (u - h * s)
    have h4 : (u' - h * s) - (u - h * s) = u' - u := by ring
    rw [h4, abs_sub_comm u' u] at h5
    have h6 := le_abs_self (tgt (u' - h * s) - tgt (u - h * s))
    rw [abs_of_nonpos (by linarith : s - s' ≤ 0)]
    nlinarith
  · have h1 := hS.slope s' s hle
    have h3 : h * s' ≤ h * s := mul_le_mul_of_nonneg_left hle hh.le
    have h2 : tgt (u - h * s) ≤ tgt (u - h * s') := hm (by linarith)
    have h5 := hL (u - h * s') (u' - h * s')
    have h4 : (u - h * s') - (u' - h * s') = u - u' := by ring
    rw [h4] at h5
    have h6 := le_abs_self (tgt (u - h * s') - tgt (u' - h * s'))
    rw [abs_of_nonneg (by linarith : 0 ≤ s - s')]
    nlinarith

/-- **From an environmental tolerance to a whole-condition tolerance.** -/
theorem tolerance_margin (hS : SlopeAgg pool m) (hm : Monotone tgt)
    (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) (hh : 0 < h) {a b u δ s : ℝ}
    (hs : pool s = tgt (u - h * s)) (hlo : a + Λ * δ / m ≤ s) (hhi : s + Λ * δ / m ≤ b)
    {u' s' : ℝ} (hu : |u - u'| ≤ δ) (hΛ : 0 ≤ Λ) (hs' : pool s' = tgt (u' - h * s')) :
    a ≤ s' ∧ s' ≤ b := by
  have hr := loop_rate hS hm hL hh hs hs'
  have hmpos := hS.pos
  have h1 : m * |s - s'| ≤ Λ * δ := hr.trans (mul_le_mul_of_nonneg_left hu hΛ)
  have h2 : |s - s'| ≤ Λ * δ / m := by rw [le_div_iff₀ hmpos]; linarith
  have h3 := abs_sub_le_iff.1 h2
  constructor <;> linarith [h3.1, h3.2]

/-! ## One theorem behind both routes (after the critic's `unified_exists_unique`)

The independent critic (`CRITIC.md`, finding 5; `CriticProbe.unified_exists_unique`) showed that the
monotone and small-gain routes are corollaries of a single incremental-slope condition: if the target's
*downward* slope is at most `c` and `c h < m`, the residual keeps slope `m − c h > 0`.  This section
re-proves that theorem here and adds the sensitivity and tolerance results it supports. -/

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

/-- **Unified well-posedness** (critic's theorem, re-proved): `c h < m` suffices for every drive. -/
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

/-- A monotone target has downward slope `0`. -/
theorem downSlope_of_monotone (hm : Monotone tgt) : DownSlope tgt 0 := fun y y' hy => by
  have := hm hy; simp; linarith

/-- A `Λ`-Lipschitz target has downward slope `Λ`. -/
theorem downSlope_of_lipschitz (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) : DownSlope tgt Λ :=
  fun y y' hy => by
    have := hL y y'
    rw [abs_of_nonneg (by linarith : 0 ≤ y - y')] at this
    have := neg_abs_le (tgt y - tgt y')
    linarith

/-- **Unified sensitivity** (new): `(m − c h) |s − s'| ≤ Λ |u − u'|`, for any `Λ`-Lipschitz target with
downward slope at most `c` — the monotone `loop_rate` is the case `c = 0`. -/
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

/-- **Unified tolerance transfer**: a drive tolerance `δ` keeps the whole criterion `s ∈ [a, b]` when
the current solution sits `Λ δ / (m − c h)` inside the band — positive feedback included. -/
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

/-- **Small gain (Banach)**: with a linear pool `k s`, any `Λ`-Lipschitz target and `Λ h < k`, the loop
has exactly one solution for every drive.  The target need not be monotone. -/
theorem small_gain_exists_unique {k : ℝ} {Λ' : NNReal} (hk : 0 < k) (hh : 0 ≤ h)
    (hL : LipschitzWith Λ' tgt) (hgain : (Λ' : ℝ) * h < k) (u : ℝ) :
    ∃! s, k * s = tgt (u - h * s) := by
  set c : NNReal := ⟨(Λ' : ℝ) * h / k, div_nonneg (mul_nonneg Λ'.2 hh) hk.le⟩
  have hc : c < 1 := by
    show (Λ' : ℝ) * h / k < 1
    rw [div_lt_one hk]; exact hgain
  let φ : ℝ → ℝ := fun s => tgt (u - h * s) / k
  have hφ : ContractingWith c φ := by
    refine ⟨hc, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [φ, Real.dist_eq]
    have := hL.dist_le_mul (u - h * x) (u - h * y)
    rw [Real.dist_eq, Real.dist_eq] at this
    have e : u - h * x - (u - h * y) = h * (y - x) := by ring
    rw [e, abs_mul, abs_of_nonneg hh, abs_sub_comm y x] at this
    rw [← sub_div, abs_div, abs_of_pos hk, div_le_iff₀ hk]
    show |tgt (u - h * x) - tgt (u - h * y)| ≤ (Λ' : ℝ) * h / k * |x - y| * k
    have ek : (Λ' : ℝ) * h / k * |x - y| * k = (Λ' : ℝ) * (h * |x - y|) := by
      field_simp
    rw [ek]; exact this
  have fix_iff : ∀ s, φ s = s ↔ k * s = tgt (u - h * s) := fun s => by
    simp only [φ]
    constructor
    · intro e
      have e' := e
      field_simp at e'
      linarith
    · intro e; rw [← e]; field_simp
  refine ⟨ContractingWith.fixedPoint φ hφ, (fix_iff _).1 (ContractingWith.fixedPoint_isFixedPt hφ), ?_⟩
  intro s hs
  exact ContractingWith.fixedPoint_unique hφ ((fix_iff s).2 hs)

/-! ## Regimes: neither route contains the other; failures without either -/

namespace Regimes

/-- **High-gain negative feedback** (`tgt y = 2 y`, `k = h = 1`): loop gain `2`, outside the
small-gain route, yet the monotone route gives one solution for every drive. -/
theorem high_gain_monotone (u : ℝ) : ∃! s : ℝ, 1 * s = 2 * (u - 1 * s) := by
  refine ⟨2 * u / 3, by ring, fun s hs => by linarith⟩

theorem high_gain_not_small : ¬ ((2 : ℝ) * 1 < 1) := by norm_num

/-- **Small-gain positive feedback** (`tgt y = −y/2`, antitone): unique solution `s = −u`. -/
theorem small_gain_positive (u : ℝ) : ∃! s : ℝ, 1 * s = -(1 / 2) * (u - 1 * s) := by
  refine ⟨-u, by ring, fun s hs => by linarith⟩

theorem small_gain_positive_antitone : ¬ Monotone (fun y : ℝ => -(1 / 2) * y) := by
  intro hm
  have := hm (show (0 : ℝ) ≤ 1 by norm_num)
  norm_num at this

/-- **Unit positive loop gain** (`tgt y = −y`, `k = h = 1`, `u = 0`): every value solves the loop. -/
theorem continuum (s : ℝ) : 1 * s = -(0 - 1 * s) := by ring

/-- **With an offset there is no solution** (`tgt y = 1 − y`). -/
theorem none (s : ℝ) : 1 * s ≠ 1 - (0 - 1 * s) := by intro e; linarith

end Regimes

end

end B3A08.Feedback
