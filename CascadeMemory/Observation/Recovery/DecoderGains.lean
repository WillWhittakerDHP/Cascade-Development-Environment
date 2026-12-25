import Mathlib
import CascadeMemory.Observation.Recovery.LinearRecovery

/-!
# Decoders whose guard is exact, and least decoder gains

For a real target `f` and a reading `w` with error at most `ε`, a linear decoder `R` guarantees `f x ≤ R w + ‖R‖ ε`.
If some state reads strictly within `ε` of `w`, every upper bound of `f` on the compatible states is met by the
guarantee of some decoder (`exists_guard_le`).  If every compatible state reads at distance exactly `ε`, there may be no
such decoder (`not_exists_guard_le_of_boundary`).  Every linear decoder of the identity on the plane `∑ i, x i = 0` in
`ℝ³`, with the sup norm, has norm at least `4 / 3` (`four_thirds_le_decoder_norm`).

The guarded test with gain `κ` decides every true margin of `2 κ ε` (`guard_fires`).  For the reading `(x, t y)` with
`t ≠ 0` the sign of `y` is decided at every reading once `|y| ≥ 2 ε / |t|`, and the estimate of `y` can be off by
`ε / |t|` (`scaled_reading_decided_poorly_estimated`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery

theorem exists_guard_le {V W : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (O : V →ₗ[ℝ] W) (f : V →ₗ[ℝ] ℝ) {w : W} {ε c : ℝ} (hw : ∃ x, ‖O x - w‖ < ε)
    (h : ∀ x, ‖O x - w‖ ≤ ε → f x ≤ c) :
    ∃ R : W →L[ℝ] ℝ, R.toLinearMap ∘ₗ O = f ∧ R w + ‖R‖ * ε ≤ c := by
  obtain ⟨x₀, hx₀⟩ := hw
  have hε : 0 < ε := (norm_nonneg _).trans_lt hx₀
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨0, by ext; simp, by simpa using h x₀ hx₀.le⟩
  -- separate the readings near `w` from those of states whose value exceeds `c`
  obtain ⟨g, u, hg, hu⟩ := geometric_hahn_banach_open (convex_ball w ε) Metric.isOpen_ball
    (((convex_Ioi c).linear_preimage f).linear_image O) (Set.disjoint_left.2 (by
      rintro _ hz ⟨x, hx, rfl⟩
      exact (h x (mem_ball_iff_norm.1 hz).le).not_gt hx))
  have hu' : ∀ x, c < f x → u ≤ g (O x) := fun x hx => hu _ ⟨x, hx, rfl⟩
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, f x₁ = 1 := f.surjective hf 1
  set a := g (O x₁)
  -- on the readings of states, `g` is a positive multiple of `f`
  have hker : ∀ k, f k = 0 → g (O k) = 0 := fun k hk => by
    by_contra hne
    have := hu' ((c + 1) • x₁ + ((u - 1 - (c + 1) * a) / g (O k)) • k) (by simp [hk, hx₁])
    simp only [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  have hgf : ∀ x, g (O x) = f x * a := fun x => by
    have := hker (x - f x • x₁) (by simp [hx₁])
    simpa [sub_eq_zero] using this
  have hx₀' := hg (O x₀) (mem_ball_iff_norm.2 hx₀)
  have hs : ∀ s, c < s → u ≤ s * a := fun s hs => by
    simpa [hx₁] using hu' (s • x₁) (by simpa [hx₁] using hs)
  have ha : 0 < a := by
    have := hs (c + 1) (by linarith)
    rw [hgf] at hx₀'
    nlinarith [h x₀ hx₀.le]
  have hc : u ≤ c * a := le_of_forall_pos_le_add fun δ hδ => by
    have := hs (c + δ / a) (by simp [ha, hδ])
    rwa [add_mul, div_mul_cancel₀ _ ha.ne'] at this
  refine ⟨a⁻¹ • g, LinearMap.ext fun x => by simp [hgf, ha.ne', mul_comm], ?_⟩
  have hball : ∀ z ∈ Metric.ball (0 : W) 1, ‖(a⁻¹ • g) z‖ ≤ (c - (a⁻¹ • g) w) / ε := fun z hz => by
    have key : ∀ z ∈ Metric.ball (0 : W) 1, (a⁻¹ • g) z ≤ (c - (a⁻¹ • g) w) / ε := fun z hz => by
      have := (hg (w + ε • z) (by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
        exact mul_lt_of_lt_one_right hε (by simpa using hz))).le.trans hc
      rw [le_div_iff₀ hε, le_sub_iff_add_le]
      simp only [map_add, map_smul, smul_eq_mul, ContinuousLinearMap.smul_apply] at this ⊢
      rw [← div_le_iff₀ ha] at this
      calc _ = (g w + ε * g z) / a := by field_simp; ring
        _ ≤ c := this
    rw [Real.norm_eq_abs, abs_le']
    exact ⟨key z hz, by simpa using key (-z) (by simpa using hz)⟩
  have hn : ‖a⁻¹ • g‖ ≤ (c - (a⁻¹ • g) w) / ε := by
    rw [← ContinuousLinearMap.sSup_unit_ball_eq_norm]
    exact csSup_le ⟨_, 0, by simp, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hball z hz)
  linarith [(le_div_iff₀ hε).1 hn]

theorem exists_decoder_norm_eq {V W : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (O : V →ₗ[ℝ] W) (f : V →ₗ[ℝ] ℝ) {κ : ℝ} (h : IsLeast {κ | 0 ≤ κ ∧ ∀ x, |f x| ≤ κ * ‖O x‖} κ) :
    ∃ R : W →L[ℝ] ℝ, R.toLinearMap ∘ₗ O = f ∧ ‖R‖ = κ := by
  obtain ⟨R, hR, hle⟩ := exists_guard_le O f (w := 0) (ε := 1) (c := κ) ⟨0, by simp⟩ fun x hx =>
    (le_abs_self _).trans ((h.1.2 x).trans (mul_le_of_le_one_right h.1.1 (by simpa using hx)))
  refine ⟨R, hR, le_antisymm (by simpa using hle) (h.2 ⟨norm_nonneg R, fun x => ?_⟩)⟩
  rw [← hR]
  exact R.le_opNorm (O x)

theorem not_exists_guard_le_of_boundary :
    (∀ x : ℝ, ‖Complex.ofRealCLM x - Complex.I‖ ≤ 1 ↔ x = 0) ∧
      ¬ ∃ R : ℂ →L[ℝ] ℝ, R ∘L Complex.ofRealCLM = .id ℝ ℝ ∧ R Complex.I + ‖R‖ * 1 ≤ 0 := by
  have hn : ∀ x y : ℝ, ‖(x : ℂ) + y * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    rw [Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
  refine ⟨fun x => ?_, fun ⟨R, hR, h⟩ => ?_⟩
  · have := hn x (-1)
    rw [← abs_norm, ← sq_le_one_iff_abs_le_one, Complex.ofRealCLM_apply, sub_eq_add_neg]
    push_cast at this
    rw [neg_one_mul] at this
    rw [this]
    constructor
    · intro h; nlinarith
    · rintro rfl; norm_num
  · have h1 : R 1 = 1 := by simpa using DFunLike.congr_fun hR 1
    set b := R Complex.I
    have hz := hn 1 b
    have hR' : R ((1 : ℝ) + b * Complex.I) = 1 + b ^ 2 := by
      rw [show ((1 : ℝ) + b * Complex.I : ℂ) = 1 + b • Complex.I by simp, map_add, map_smul, h1, smul_eq_mul, sq]
    have := (le_abs_self _).trans (R.le_opNorm ((1 : ℝ) + b * Complex.I))
    rw [hR'] at this
    generalize ‖((1 : ℝ) + b * Complex.I : ℂ)‖ = s at hz this
    nlinarith [sq_nonneg (‖R‖ - s), norm_nonneg R]

theorem four_thirds_le_decoder_norm
    (R : (Fin 3 → ℝ) →L[ℝ] LinearMap.ker (∑ i, LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ))
    (hR : ∀ v : LinearMap.ker (∑ i, LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ), R v = v) : 4 / 3 ≤ ‖R‖ := by
  have hu : ∑ i, (R 1).1 i = 0 := by
    have := LinearMap.mem_ker.1 (R 1).2
    rwa [LinearMap.sum_apply] at this
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨0, Finset.mem_univ _⟩
    (hu.trans Finset.sum_const_zero.symm).le
  -- the sign vector with `-1` at `i`, where `R 1` is not positive
  have hv : (2 / 3 : ℝ) • 1 - Pi.single i 2 ∈ LinearMap.ker (∑ i, LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) := by
    simp [Finset.sum_sub_distrib]; norm_num
  have e : R (1 - Pi.single i 2) = (1 / 3 : ℝ) • R 1 + ⟨_, hv⟩ := by
    rw [← hR ⟨_, hv⟩, ← map_smul, ← map_add]
    congr 1; module
  have hs : ‖(1 - Pi.single i 2 : Fin 3 → ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    by_cases h : j = i
    · subst h; norm_num
    · simp [h]
  have h1 := (norm_le_pi_norm (R (1 - Pi.single i 2)).1 i).trans (R.le_of_opNorm_le_of_le le_rfl hs)
  rw [e] at h1
  simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
    Pi.one_apply, smul_eq_mul, Real.norm_eq_abs] at h1
  linarith [neg_abs_le (1 / 3 * (R 1).1 i + (2 / 3 * 1 - 2))]

theorem guard_fires {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O : V →ₗ[ℝ] W} {f : V →ₗ[ℝ] ℝ} {R : W →ₗ[ℝ] ℝ} (hR : R.comp O = f) {κ : ℝ} (hκ : ∀ z, ‖R z‖ ≤ κ * ‖z‖)
    (hκ0 : 0 ≤ κ) {w : W} {ε c : ℝ} {x : V} (hx : ‖O x - w‖ ≤ ε) :
    (f x ≤ c - 2 * κ * ε → R w + κ * ε ≤ c) ∧ (c + 2 * κ * ε ≤ f x → c ≤ R w - κ * ε) := by
  have := abs_le.1 (linear_recovery_bound hR hκ hκ0 hx)
  exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem scaled_reading_decided_poorly_estimated {t ε : ℝ} (ht : t ≠ 0) (hε : 0 ≤ ε) (v : ℝ × ℝ) :
    (∀ w : ℝ × ℝ, ‖(v.1, t * v.2) - w‖ ≤ ε →
      (v.2 ≤ -(2 * ε / |t|) → w.2 / t + ε / |t| ≤ 0) ∧ (2 * ε / |t| ≤ v.2 → 0 ≤ w.2 / t - ε / |t|)) ∧
    ∃ w : ℝ × ℝ, ‖(v.1, t * v.2) - w‖ ≤ ε ∧ |w.2 / t - v.2| = ε / |t| := by
  refine ⟨fun w hw => ?_, (v.1, t * v.2 + ε), by simp [Prod.norm_def, abs_of_nonneg hε, hε], ?_⟩
  · have := guard_fires (O := LinearMap.prodMap .id (t • .id)) (f := LinearMap.snd ℝ ℝ ℝ)
      (R := t⁻¹ • LinearMap.snd ℝ ℝ ℝ) (κ := |t|⁻¹) (c := 0) (x := v) (w := w) (ε := ε)
      (by ext <;> simp [ht]) (fun z => by
        simpa [abs_mul] using mul_le_mul_of_nonneg_left (norm_snd_le z) (inv_nonneg.2 (abs_nonneg t)))
      (by positivity) (by simpa using hw)
    have e : 2 * |t|⁻¹ * ε = 2 * ε / |t| := by ring
    simpa [e, div_eq_inv_mul] using this
  · rw [add_div, mul_div_cancel_left₀ _ ht, add_sub_cancel_left, abs_div, abs_of_nonneg hε]

end Cascade.Observation.Recovery
