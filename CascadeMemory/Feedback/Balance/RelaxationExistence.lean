import Mathlib
import CascadeMemory.Feedback.Balance.LowerSlope

/-!
# Relaxation along a strictly increasing residual has a solution from every start

For `G` continuous and strictly increasing with a zero `r`, the law `ds/dτ = -G s` has a solution on `[0, ∞)` with any
initial value (`exists_relaxation`).  From a start `s₀` above `r` it reaches `r` in finite time and stays there
exactly when `1 / G` is integrable between `r` and `s₀` (`relaxation_eventually_eq_iff`).  Under the certificate
`c h < m` with a continuous target, the relaxation of the loop exists from every start and approaches the balance at
rate `m - c h` (`exists_loop_relaxation`).
-/

set_option autoImplicit false

open Set Filter Topology

namespace Cascade.Feedback.Balance

variable {G : ℝ → ℝ} {r s₀ : ℝ}

private theorem exists_relaxation_of_lt (hc : Continuous G) (hm : StrictMono G) (hr : G r = 0) (h₀ : r < s₀) :
    ∃ s : ℝ → ℝ, s 0 = s₀ ∧ ∀ τ, 0 ≤ τ → HasDerivAt s (-G (s τ)) τ := by
  -- above `s₀` the residual is replaced by a constant, so that the solution extends to negative times
  let g y := G (min y s₀)
  have hgc : Continuous g := hc.comp (continuous_id.min continuous_const)
  have hg {y} (hy : r < y) : 0 < g y := hr ▸ hm (lt_min hy h₀)
  let T y := -∫ x in s₀..y, (g x)⁻¹
  have hT₀ : T s₀ = 0 := by simp [T]
  have hT {y} (hy : r < y) : HasDerivAt T (-(g y)⁻¹) y := by
    have hi : ContinuousOn (fun x => (g x)⁻¹) (Ioi r) := hgc.continuousOn.inv₀ fun x hx => (hg hx).ne'
    exact (intervalIntegral.integral_hasDerivAt_right
      (hi.mono (ordConnected_Ioi.uIcc_subset h₀ hy)).intervalIntegrable
      (hi.stronglyMeasurableAtFilter isOpen_Ioi _ hy) (hi.continuousAt (Ioi_mem_nhds hy))).neg
  have hM : 0 < G s₀ := hr ▸ hm h₀
  have hL {y z} (hy : r < y) (hyz : y ≤ z) : z - y ≤ G s₀ * (T y - T z) := by
    have := (convex_Ici y).image_sub_le_mul_sub_of_deriv_le (f := T) (C := -(G s₀)⁻¹)
      (fun x hx => (hT (hy.trans_le hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hT (hy.trans_le (interior_subset hx))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hT (hy.trans_le (interior_subset hx))).deriv, neg_le_neg_iff]
        exact inv_anti₀ (hg (hy.trans_le (interior_subset hx))) (hm.monotone (min_le_right _ _)))
      y self_mem_Ici z hyz hyz
    have := mul_le_mul_of_nonneg_left this hM.le
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hM.ne'] at this
    linarith
  let S x := {y | r < y ∧ T y ≤ x}
  have hb x : BddBelow (S x) := ⟨r, fun y hy => hy.1.le⟩
  have hstep {a b y} (hy : y ∈ S b) : y + G s₀ * |a - b| ∈ S a := by
    have h := mul_nonneg hM.le (abs_nonneg (a - b))
    have := le_of_mul_le_mul_left ((by linarith [hL hy.1 (le_add_of_nonneg_right h)] :
      G s₀ * |a - b| ≤ G s₀ * (T y - T (y + G s₀ * |a - b|)))) hM
    exact ⟨by linarith [hy.1], by linarith [hy.2, neg_abs_le (a - b)]⟩
  have hne x : (S x).Nonempty := ⟨_, hstep (b := 0) ⟨h₀, hT₀.le⟩⟩
  let s x := sInf (S x)
  have hs x : r ≤ s x := le_csInf (hne x) fun y hy => hy.1.le
  have hsa : Antitone s := fun a b hab => csInf_le_csInf (hb b) (hne a) fun y hy => ⟨hy.1, hy.2.trans hab⟩
  have hsc : Continuous s := (LipschitzWith.of_le_add_mul ⟨G s₀, hM.le⟩ fun a b => by
    rw [← sub_le_iff_le_add]
    exact le_csInf (hne b) fun y hy => sub_le_iff_le_add.2 (csInf_le (hb a) (hstep hy))).continuous
  have hsT {y} (hy : r < y) : s (T y) = y := by
    refine le_antisymm (csInf_le (hb _) ⟨hy, le_rfl⟩) (le_csInf (hne _) fun z hz => ?_)
    by_contra! h
    nlinarith [hL hz.1 h.le, hz.2]
  have hTs {x} (hx : r < s x) : T (s x) = x := by
    by_contra hne'
    obtain ⟨y, hy⟩ := hne x
    have hlt z (hz : r < z) : T z < x := by
      by_contra! h
      obtain ⟨w, hw, rfl⟩ := isPreconnected_Ioi.intermediate_value hy.1 hz
        (fun w hw => (hT hw).continuousAt.continuousWithinAt) ⟨hy.2, h⟩
      exact hne' (by rw [hsT hw])
    obtain ⟨z, hz, hz'⟩ := exists_between hx
    exact hz'.not_ge (csInf_le (hb x) ⟨hz, (hlt z hz).le⟩)
  have hd {x} (hx : r < s x ∨ ∃ x' < x, s x' = r) : HasDerivAt s (-g (s x)) x := by
    rcases hx with hx | ⟨x', hx', e⟩
    · have := (hT hx).of_local_left_inverse hsc.continuousAt (neg_ne_zero.2 (inv_ne_zero (hg hx).ne'))
        ((hsc.continuousAt.eventually (lt_mem_nhds hx)).mono fun y hy => hTs hy)
      rwa [inv_neg, inv_inv] at this
    · have e' {y} (hy : x' < y) : s y = r := le_antisymm (e ▸ hsa hy.le) (hs y)
      rw [e' hx', show g r = 0 by simp only [g, min_eq_left h₀.le, hr], neg_zero]
      exact (hasDerivAt_const x r).congr_of_eventuallyEq ((lt_mem_nhds hx').mono fun y hy => e' hy)
  refine ⟨s, by rw [← hT₀, hsT h₀], fun τ hτ => ?_⟩
  have hle : s τ ≤ s₀ := csInf_le (hb τ) ⟨h₀, hT₀.trans_le hτ⟩
  suffices HasDerivAt s (-g (s τ)) τ by simpa [g, hle] using this
  by_cases h : r < s τ ∨ ∃ x' < τ, s x' = r
  · exact hd h
  push Not at h
  refine hasDerivAt_of_hasDerivAt_of_ne (g := fun y => -g (s y)) (fun y hy => hd ?_) hsc.continuousAt
    (hgc.comp hsc).neg.continuousAt
  rcases hy.lt_or_gt with hy | hy
  · exact .inl ((hs y).lt_of_ne' (h.2 y hy))
  · exact .inr ⟨τ, hy, h.1.antisymm (hs τ)⟩

theorem exists_relaxation (hc : Continuous G) (hm : StrictMono G) (hr : G r = 0) (s₀ : ℝ) :
    ∃ s : ℝ → ℝ, s 0 = s₀ ∧ ∀ τ, 0 ≤ τ → HasDerivAt s (-G (s τ)) τ := by
  rcases lt_trichotomy r s₀ with h | rfl | h
  · exact exists_relaxation_of_lt hc hm hr h
  · exact ⟨fun _ => r, rfl, fun τ _ => by simpa [hr] using hasDerivAt_const τ r⟩
  · obtain ⟨s, h0, hs⟩ := exists_relaxation_of_lt (G := fun y => -G (-y)) (hc.comp continuous_neg).neg
      (fun a b hab => neg_lt_neg (hm (neg_lt_neg hab))) (by simpa using hr) (neg_lt_neg h)
    exact ⟨fun τ => -s τ, by simp [h0], fun τ hτ => by simpa using! (hs τ hτ).fun_neg⟩

theorem relaxation_eventually_eq_iff (hc : Continuous G) (hm : StrictMono G) (hr : G r = 0) (h₀ : r < s₀)
    {s : ℝ → ℝ} (hs₀ : s 0 = s₀) (hs : ∀ τ, 0 ≤ τ → HasDerivAt s (-G (s τ)) τ) :
    (∃ T, 0 ≤ T ∧ ∀ τ, T ≤ τ → s τ = r) ↔ IntervalIntegrable (fun y => (G y)⁻¹) MeasureTheory.volume r s₀ := by
  have hsc : ContinuousOn s (Ici 0) := fun τ hτ => (hs τ hτ).continuousAt.continuousWithinAt
  have hpos {y} (hy : r < y) : 0 < G y := hr ▸ hm hy
  have hGi : ContinuousOn (fun y => (G y)⁻¹) (Ioi r) := hc.continuousOn.inv₀ fun y hy => (hpos hy).ne'
  have hint {y} (hy : r < y) : IntervalIntegrable (fun y => (G y)⁻¹) MeasureTheory.volume y s₀ :=
    (hGi.mono (ordConnected_Ioi.uIcc_subset hy h₀)).intervalIntegrable
  -- the distance to `r` does not increase, so a solution that reaches `r` stays there
  have hanti : AntitoneOn (fun τ => (s τ - r) ^ 2) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ((hsc.sub continuousOn_const).pow 2)
      (fun τ hτ => (((hs τ (interior_subset hτ)).sub_const r).pow 2).differentiableAt.differentiableWithinAt)
      fun τ hτ => ?_
    have hd := ((hs τ (interior_subset hτ)).sub_const r).fun_pow 2
    rw [hd.deriv]
    have : 0 ≤ (s τ - r) * G (s τ) := by
      rcases le_total r (s τ) with h | h
      · exact mul_nonneg (sub_nonneg.2 h) (hr ▸ hm.monotone h)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (hr ▸ hm.monotone h)
    norm_num
    linarith
  have hstay {a b} (ha : 0 ≤ a) (hab : a ≤ b) (h : s a = r) : s b = r := by
    have := hanti ha (ha.trans hab) hab
    simp only [h, sub_self] at this
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using this) (sq_nonneg _)))
  have hhit {x τ} (hx : 0 ≤ x) (hxτ : x ≤ τ) (h : s x ≤ r) : s τ = r := by
    obtain ⟨a, ha, e⟩ := intermediate_value_Icc' hx (hsc.mono Icc_subset_Ici_self) ⟨h, hs₀ ▸ h₀.le⟩
    exact hstay ha.1 (ha.2.trans hxτ) e
  -- until then the time taken to come down to `s τ` is the integral of `1 / G`
  have htime {τ} (hτ : 0 ≤ τ) (h : r < s τ) : ∫ y in s τ..s₀, (G y)⁻¹ = τ := by
    have hgt {x} (hx : x ∈ uIcc 0 τ) : r < s x := by
      rw [uIcc_of_le hτ] at hx
      by_contra! hle
      exact h.ne' (hhit hx.1 hx.2 hle)
    have hsub : uIcc 0 τ ⊆ Ici 0 := by rw [uIcc_of_le hτ]; exact Icc_subset_Ici_self
    have := intervalIntegral.integral_comp_mul_deriv' (g := fun y => (G y)⁻¹) (fun x hx => hs x (hsub hx))
      (hc.comp_continuousOn (hsc.mono hsub)).neg (hGi.mono (image_subset_iff.2 fun x hx => hgt hx))
    rw [intervalIntegral.integral_congr (g := fun _ => (-1 : ℝ)) fun x hx => by
      simp [(hpos (hgt hx)).ne'], hs₀] at this
    rw [intervalIntegral.integral_symm, ← this]
    simp
  constructor
  · rintro ⟨T, hT, h⟩
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictAnti_tendsto' h₀
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h₀.le]
    refine MeasureTheory.integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := T)
      (fun n => (intervalIntegrable_iff_integrableOn_Ioc_of_le (hu n).2.le).1 (hint (hu n).1)) hlim
      (.of_forall fun n => ?_)
    obtain ⟨τ, hτ, e⟩ := intermediate_value_Icc' hT (hsc.mono Icc_subset_Ici_self)
      ⟨(h T le_rfl).trans_le (hu n).1.le, hs₀ ▸ (hu n).2.le⟩
    have ht := htime hτ.1 (e ▸ (hu n).1)
    rw [e, intervalIntegral.integral_of_le (hu n).2.le] at ht
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y hy =>
      Real.norm_of_nonneg (inv_pos.2 (hpos ((hu n).1.trans hy.1))).le, ht]
    exact hτ.2
  · intro hi
    have hnn {y} (hy : r ≤ y) : 0 ≤ (G y)⁻¹ := inv_nonneg.2 (hr ▸ hm.monotone hy)
    have h0 : 0 ≤ ∫ y in r..s₀, (G y)⁻¹ := intervalIntegral.integral_nonneg h₀.le fun y hy => hnn hy.1
    refine ⟨(∫ y in r..s₀, (G y)⁻¹) + 1, by linarith, fun τ hτ => ?_⟩
    have hτ0 : 0 ≤ τ := by linarith
    rcases le_or_gt (s τ) r with h | h
    · exact hhit hτ0 le_rfl h
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hi.trans (hint h).symm) (hint h)
    have hn := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) h.le fun y hy => hnn hy.1
    linarith [htime hτ0 h]

theorem exists_loop_relaxation {pool tgt : ℝ → ℝ} {m c h : ℝ} (hS : SlopeAgg pool m) (hc : Continuous tgt)
    (hd : DownSlope tgt c) (hh : 0 ≤ h) (hgain : c * h < m) (u s₀ : ℝ) :
    ∃ r, pool r = tgt (u - h * r) ∧ ∃ s : ℝ → ℝ, s 0 = s₀ ∧
      ∀ τ, 0 ≤ τ → HasDerivAt s (-(pool (s τ) - tgt (u - h * s τ))) τ ∧
        |s τ - r| ≤ Real.exp (-(m - c * h) * τ) * |s₀ - r| := by
  obtain ⟨r, hr, -⟩ := unified_exists_unique hS hc hd hh hgain u
  have hm : StrictMono (loopG pool tgt h u) := fun a b hab => by
    nlinarith [residual_slope hS hd hh u hab.le, mul_pos (sub_pos.2 hgain) (sub_pos.2 hab)]
  obtain ⟨s, h0, hs⟩ := exists_relaxation (hS.cont.sub (hc.comp (by fun_prop))) hm (sub_eq_zero.2 hr) s₀
  exact ⟨r, hr, s, h0, fun τ hτ => ⟨hs τ hτ,
    h0 ▸ loop_relaxation_rate hS hd hh hr (fun x hx => (hs x hx).hasDerivWithinAt) hτ⟩⟩

end Cascade.Feedback.Balance
