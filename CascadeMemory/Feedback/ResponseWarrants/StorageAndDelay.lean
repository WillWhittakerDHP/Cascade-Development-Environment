import CascadeMemory.Feedback.Balance.LowerSlope
import CascadeMemory.Feedback.ResponseWarrants.Loops

/-!
# Relaxation of a loop with storage and delayed reading

A store of capacity `a > 0` obeys `a s' = -G s + f`, with `G` the residual and `f` collecting disturbances and the error
made by reading the store late.  If `G` has lower slope `μ` and the late reading costs at most `g < μ` per unit of
distance, then for delays up to a fixed `θ` and disturbances up to `δ` the distance to the balance is at most
`δ / (μ - g)` plus an exponentially decaying term (`stored_relaxation`, `exists_storage_rate`).

For the loop `p s = t (u - h s)` read with bounded delay, where `p` has lower slope `m` and `t` is `Λ`-Lipschitz,
`Λ h < m` gives convergence to the balance from a continuous initial history (`delayed_loop_tendsto`).  The certificate
`c h < m` does not: with pool `s`, target `√2 y`, gain and capacity `1` and a delay of `3π/4`, `cos` is a solution
(`certified_delayed_oscillation`).

`loopG_upper_slope` bounds the upper slope of the residual, which `Loops.relax_contraction` assumes.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Cascade.Feedback.ResponseWarrants

open Feedback.Balance

theorem loopG_upper_slope {pool tgt : ℝ → ℝ} {M Λ h : ℝ} (hp : ∀ a b, a ≤ b → pool b - pool a ≤ M * (b - a))
    (ht : ∀ y y', y' ≤ y → tgt y - tgt y' ≤ Λ * (y - y')) (hh : 0 ≤ h) (u : ℝ) {a b : ℝ} (hab : a ≤ b) :
    loopG pool tgt h u b - loopG pool tgt h u a ≤ (M + Λ * h) * (b - a) := by
  have := ht (u - h * a) (u - h * b) (by nlinarith)
  simp only [loopG]
  linarith [hp a b hab]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem stored_relaxation {G : E → E} {r : E} {s f : ℝ → E} {a μ g δ θ lam K : ℝ} (ha : 0 < a)
    (hG : LowerSlopeOn univ μ G) (hr : G r = 0) (hg : 0 ≤ g) (hgμ : g < μ) (hδ : 0 ≤ δ) (hlam : 0 ≤ lam)
    (hθ : 0 ≤ θ) (hrate : a * lam + g * Real.exp (lam * θ) < μ)
    (hs : ∀ τ, 0 ≤ τ → HasDerivWithinAt s (a⁻¹ • (-G (s τ) + f τ)) (Ici 0) τ)
    (hf : ∀ τ, 0 ≤ τ → ∃ σ ∈ Icc (τ - θ) τ, ‖f τ‖ ≤ g * ‖s σ - r‖ + δ)
    (h₀ : ∀ σ ∈ Icc (-θ) 0, ‖s σ - r‖ < K) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖s τ - r‖ < K * Real.exp (-lam * τ) + δ / (μ - g) := by
  set ρ := δ / (μ - g)
  have hρ : 0 ≤ ρ := div_nonneg hδ (sub_pos.2 hgμ).le
  have hρ' : (μ - g) * ρ = δ := mul_div_cancel₀ _ (sub_pos.2 hgμ).ne'
  have h₀' := h₀ 0 ⟨neg_nonpos.2 hθ, le_rfl⟩
  have hK : 0 < K := (norm_nonneg _).trans_lt h₀'
  let b x := K * Real.exp (-lam * x) + ρ
  have hb x : 0 < b x := by positivity
  let φ x := ‖s x - r‖ ^ 2 - b x ^ 2
  have hφ x : φ x < 0 ↔ ‖s x - r‖ < b x := by
    rw [sub_neg, sq_lt_sq₀ (norm_nonneg _) (hb x).le]
  have hd x (hx : 0 ≤ x) : HasDerivWithinAt φ
      (2 * ⟪s x - r, a⁻¹ • (-G (s x) + f x)⟫ - 2 * b x * (K * (Real.exp (-lam * x) * -lam))) (Ici 0) x := by
    have h1 : HasDerivAt b (K * (Real.exp (-lam * x) * -lam)) x := by
      simpa only [id, mul_one] using ((((hasDerivAt_id x).const_mul (-lam)).exp).const_mul K).add_const ρ
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using!
      ((hs x hx).sub_const r).norm_sq.sub (h1.hasDerivWithinAt.pow 2)
  -- otherwise there is a first time `T` at which the bound fails; there the distance is falling faster than the bound
  by_contra hcon
  let Z := Ici (0 : ℝ) ∩ φ ⁻¹' Ici 0
  have hZ : IsClosed Z := ContinuousOn.preimage_isClosed_of_isClosed
    (fun x hx => (hd x hx).continuousWithinAt) isClosed_Ici isClosed_Ici
  have hZb : BddBelow Z := ⟨0, fun x hx => hx.1⟩
  obtain ⟨hT0, hTφ⟩ : sInf Z ∈ Z := hZ.csInf_mem ⟨τ, hτ, not_lt.1 fun h => hcon ((hφ τ).1 h)⟩ hZb
  set T := sInf Z
  have hlt x (hx : 0 ≤ x) (hxT : x < T) : ‖s x - r‖ < b x :=
    (hφ x).1 (not_le.1 fun h => hxT.not_ge (csInf_le hZb ⟨hx, h⟩))
  have hT : 0 < T := (show (0 : ℝ) ≤ T from hT0).lt_of_ne fun h => by
    have : ‖s 0 - r‖ < b 0 := by simp only [b]; simpa using h₀'.trans_le (le_add_of_nonneg_right hρ)
    exact ((hφ 0).2 this).not_ge (h ▸ hTφ)
  have hdT := (hd T hT.le).hasDerivAt (Ici_mem_nhds hT)
  have hev : ∀ᶠ x in 𝓝[<] T, φ x < 0 := by
    filter_upwards [Ioo_mem_nhdsLT hT] with x hx using (hφ x).2 (hlt x hx.1.le hx.2)
  have hT' : φ T = 0 := le_antisymm (le_of_tendsto (hdT.continuousAt.mono_left nhdsWithin_le_nhds)
    (hev.mono fun _ h => h.le)) hTφ
  have hbT : ‖s T - r‖ = b T := by
    rwa [sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) (hb T).le] at hT'
  have hpos := ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hdT).mono_left
    (nhdsWithin_mono T (show Iio T ⊆ {T}ᶜ from fun _ hx => ne_of_lt hx)))
    (hev.and self_mem_nhdsWithin |>.mono fun x hx => by
      rw [slope_def_field, hT']
      exact div_nonneg_of_nonpos (by linarith [hx.1]) (sub_neg.2 hx.2).le)
  obtain ⟨σ, hσ, hfσ⟩ := hf T hT.le
  have hσb : ‖s σ - r‖ ≤ K * (Real.exp (lam * θ) * Real.exp (-lam * T)) + ρ := by
    have he : Real.exp (-lam * σ) ≤ Real.exp (lam * θ) * Real.exp (-lam * T) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [hσ.1])
    rcases le_or_gt 0 σ with h | h
    · refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left he hK.le) ρ)
      rcases hσ.2.eq_or_lt with rfl | h'
      exacts [hbT.le, (hlt σ h h').le]
    · have h1 := h₀ σ ⟨by linarith [hσ.1], h.le⟩
      have : 1 ≤ Real.exp (-lam * σ) := Real.one_le_exp (by nlinarith)
      nlinarith
  have h1 := hG (s T) trivial r trivial
  rw [hr, sub_zero, hbT, real_inner_comm] at h1
  have h2 := (real_inner_le_norm (s T - r) (f T)).trans (mul_le_mul_of_nonneg_left hfσ (norm_nonneg _))
  rw [hbT] at h2
  rw [inner_smul_right, inner_add_right, inner_neg_right] at hpos
  set e := Real.exp (-lam * T)
  set X := Real.exp (lam * θ)
  have h3 : ⟪s T - r, f T⟫ ≤ b T * (g * (K * (X * e) + ρ) + δ) :=
    h2.trans (mul_le_mul_of_nonneg_left (by gcongr) (hb T).le)
  have h4 := mul_nonneg ha.le hpos
  have h5 : a * (2 * (a⁻¹ * (-⟪s T - r, G (s T)⟫ + ⟪s T - r, f T⟫)) - 2 * b T * (K * (e * -lam))) =
      2 * (-⟪s T - r, G (s T)⟫ + ⟪s T - r, f T⟫) + 2 * b T * (K * e) * (a * lam) := by
    field_simp; ring
  rw [h5] at h4
  have h6 : 0 < b T * (K * e) * (μ - (a * lam + g * X)) :=
    mul_pos (mul_pos (hb T) (mul_pos hK (Real.exp_pos _))) (sub_pos.2 hrate)
  have h7 : b T = K * e + ρ := rfl
  have h8 : μ * b T ^ 2 = b T * (μ * (K * e) + g * ρ + δ) := by rw [← hρ', h7]; ring
  linarith

theorem exists_storage_rate {a μ g : ℝ} (hgμ : g < μ) (θ : ℝ) : ∃ lam > 0, a * lam + g * Real.exp (lam * θ) < μ := by
  have h : Tendsto (fun lam : ℝ => a * lam + g * Real.exp (lam * θ)) (𝓝[>] 0) (𝓝 g) :=
    (Continuous.tendsto' (by fun_prop) 0 g (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨lam, h1, h2⟩ := ((h.eventually_lt_const hgμ).and self_mem_nhdsWithin).exists
  exact ⟨lam, h2, h1⟩

theorem delayed_loop_tendsto {pool tgt : ℝ → ℝ} {a m Λ h θ u r : ℝ} (ha : 0 < a) (hS : SlopeAgg pool m)
    (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) (hh : 0 ≤ h) (hgain : Λ * h < m) (hθ : 0 ≤ θ)
    (hr : pool r = tgt (u - h * r)) {s d : ℝ → ℝ} (hd : ∀ τ, 0 ≤ τ → d τ ∈ Icc (τ - θ) τ)
    (hc : ContinuousOn s (Icc (-θ) 0))
    (hs : ∀ τ, 0 ≤ τ → HasDerivWithinAt s (a⁻¹ * (tgt (u - h * s (d τ)) - pool (s τ))) (Ici 0) τ) :
    Tendsto s atTop (𝓝 r) := by
  have hΛ : 0 ≤ Λ := by simpa using (abs_nonneg _).trans (hL 1 0)
  obtain ⟨lam, hlam, hrate⟩ := exists_storage_rate (a := a) hgain θ
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.sub (continuousOn_const (c := r)))
  have key τ (hτ : 0 ≤ τ) := stored_relaxation (K := K + 1) (δ := 0) (r := r) (G := fun x => pool x - pool r)
    (f := fun τ => tgt (u - h * s (d τ)) - pool r) ha
    (lowerSlopeOn_real.2 fun x _ y _ hxy => by simpa using hS.slope x y hxy) (sub_self _) (mul_nonneg hΛ hh) hgain
    le_rfl hlam.le hθ hrate (fun τ hτ => by simpa using hs τ hτ)
    (fun τ hτ => ⟨d τ, hd τ hτ, by
      have := hL (u - h * s (d τ)) (u - h * r)
      rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_nonneg hh, abs_sub_comm r, ← mul_assoc, ← hr] at this
      rwa [add_zero]⟩)
    (fun σ hσ => (hK σ hσ).trans_lt (lt_add_one K)) hτ
  have h0 : Tendsto (fun τ => (K + 1) * Real.exp (-lam * τ)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hlam))).const_mul (K + 1)
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 0).mono fun τ hτ => by simpa using (key τ hτ).le) h0)

theorem certified_delayed_oscillation :
    SlopeAgg id 1 ∧ DownSlope (√2 * ·) 0 ∧ (0 : ℝ) * 1 < 1 ∧
      ∀ τ, HasDerivAt Real.cos (-(id (Real.cos τ) - √2 * (0 - 1 * Real.cos (τ - 3 * Real.pi / 4)))) τ := by
  refine ⟨⟨one_pos, continuous_id, by simp⟩, downSlope_of_monotone fun _ _ h =>
    mul_le_mul_of_nonneg_left h (by positivity),
    by norm_num, fun τ => ?_⟩
  convert Real.hasDerivAt_cos τ using 1
  have e : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  have := Real.mul_self_sqrt (zero_le_two (α := ℝ))
  rw [Real.cos_sub, e, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, id]
  linear_combination (Real.cos τ / 2 - Real.sin τ / 2) * this

end Cascade.Feedback.ResponseWarrants
