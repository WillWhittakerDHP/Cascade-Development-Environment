import CascadeMemory.Feedback.Balance.LoopWellPosedness
import CascadeMemory.Histories.Time.IntervalLaws
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# A store's level and its net inflow, as a law on intervals without an integral

Bounds on the net inflow over each interval bound the change of the content over it (`slopeLaw`): an interval law,
which reads the history on the interval alone, passes to subintervals and glues at a shared instant. With constant
bounds it is a corridor of slopes, which is Lipschitz regularity after the mean slope is subtracted
(`corridor_iff_lipschitzOnWith`); opposite bounds `-ρ` and `ρ` bound the rate of change. A corridor extends from any
set of times (`corridor_extends`). With a continuous inflow the law holds exactly when the inflow is the derivative of
the content (`slopeLaw_iff_hasDerivWithinAt`); the inflow may be the flow `s` of a loop at its one balance, less a flow
`out` leaving the store, where `out` and the drive `u` of the loop are functions of the present (`slopeLaw_loop_iff`). A
bound on the oscillation restricts and does not glue (`oscillation_not_interval_law`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

section Field
variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `c` is the content of the store in a present, and `lo` and `hi` bound the net inflow in that
present.  Between any two instants of the interval the content grows at least as fast as every constant that `lo`
stays above between them, and at most as fast as every constant that `hi` stays below. -/
def slopeLaw (c lo hi : V → K) : IntervalLaw K V where
  Adm a b p := ∀ s t, a ≤ s → s ≤ t → t ≤ b →
    (∀ m, (∀ r ∈ Icc s t, m ≤ lo (p r)) → m * (t - s) ≤ c (p t) - c (p s)) ∧
    ∀ M, (∀ r ∈ Icc s t, hi (p r) ≤ M) → c (p t) - c (p s) ≤ M * (t - s)
  ext {a b p q} h H s t hs hst ht := by
    have e : ∀ r ∈ Icc s t, p r = q r := fun r hr => h r (hs.trans hr.1) (hr.2.trans ht)
    rw [← e s ⟨le_rfl, hst⟩, ← e t ⟨hst, le_rfl⟩]
    exact ⟨fun m hm => (H s t hs hst ht).1 m fun r hr => e r hr ▸ hm r hr,
      fun M hM => (H s t hs hst ht).2 M fun r hr => e r hr ▸ hM r hr⟩
  glue {a b d p} hab hbd H₁ H₂ s t hs hst ht := by
    rcases le_total t b with htb | hbt
    · exact H₁ s t hs hst htb
    rcases le_total b s with hbs | hsb
    · exact H₂ s t hbs hst ht
    have h₁ := H₁ s b hs hsb le_rfl
    have h₂ := H₂ b t le_rfl hbt ht
    exact ⟨fun m hm => by
        linarith [h₁.1 m fun r hr => hm r ⟨hr.1, hr.2.trans hbt⟩, h₂.1 m fun r hr => hm r ⟨hsb.trans hr.1, hr.2⟩],
      fun M hM => by
        linarith [h₁.2 M fun r hr => hM r ⟨hr.1, hr.2.trans hbt⟩, h₂.2 M fun r hr => hM r ⟨hsb.trans hr.1, hr.2⟩]⟩
  mono h₁ _ h₃ H s t hs hst ht := H s t (h₁.trans hs) hst (ht.trans h₃)

theorem slopeLaw_const_iff {c : V → K} {m M a b : K} {p : K → V} :
    (slopeLaw c (fun _ => m) fun _ => M).Adm a b p ↔ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      m * (t - s) ≤ c (p t) - c (p s) ∧ c (p t) - c (p s) ≤ M * (t - s) := by
  refine ⟨fun H s hs t ht hst => ⟨(H s t hs.1 hst ht.2).1 m fun _ _ => le_rfl,
    (H s t hs.1 hst ht.2).2 M fun _ _ => le_rfl⟩, fun H s t hs hst ht => ?_⟩
  have h := H s ⟨hs, hst.trans ht⟩ t ⟨hs.trans hst, ht⟩ hst
  have h0 := sub_nonneg.2 hst
  have hs' : s ∈ Icc s t := ⟨le_rfl, hst⟩
  exact ⟨fun k hk => (mul_le_mul_of_nonneg_right (hk s hs') h0).trans h.1,
    fun k hk => h.2.trans (mul_le_mul_of_nonneg_right (hk s hs') h0)⟩

end Field

variable {V : Type*} {c q : V → ℝ} {p : ℝ → V} {a b : ℝ}

theorem slopeLaw_iff_sInf_sSup (hb : BddBelow ((fun r => q (p r)) '' Icc a b))
    (hB : BddAbove ((fun r => q (p r)) '' Icc a b)) :
    (slopeLaw c q q).Adm a b p ↔ ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      (t - s) * sInf ((fun r => q (p r)) '' Icc s t) ≤ c (p t) - c (p s) ∧
        c (p t) - c (p s) ≤ (t - s) * sSup ((fun r => q (p r)) '' Icc s t) := by
  refine forall₂_congr fun s t => forall₃_congr fun hs hst ht => ?_
  have hsub := image_mono (f := fun r => q (p r)) (Icc_subset_Icc hs ht)
  have hne : ((fun r => q (p r)) '' Icc s t).Nonempty := ⟨_, s, ⟨le_rfl, hst⟩, rfl⟩
  have h0 := sub_nonneg.2 hst
  simp only [mul_comm (t - s)]
  exact ⟨fun H => ⟨H.1 _ fun r hr => csInf_le (hb.mono hsub) ⟨r, hr, rfl⟩,
      H.2 _ fun r hr => le_csSup (hB.mono hsub) ⟨r, hr, rfl⟩⟩,
    fun H => ⟨fun m hm => (mul_le_mul_of_nonneg_right (le_csInf hne (forall_mem_image.2 hm)) h0).trans H.1,
      fun M hM => H.2.trans (mul_le_mul_of_nonneg_right (csSup_le hne (forall_mem_image.2 hM)) h0)⟩⟩

theorem slopeLaw_of_hasDerivWithinAt
    (h : ∀ t ∈ Icc a b, HasDerivWithinAt (fun r => c (p r)) (q (p t)) (Icc a b) t) :
    (slopeLaw c q q).Adm a b p := by
  intro s t hs hst ht
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have hsub := Icc_subset_Icc hs ht
  obtain ⟨r, hr, e⟩ := exists_hasDerivAt_eq_slope (fun r => c (p r)) (fun r => q (p r)) hlt
    (fun r hr => (h r (hsub hr)).continuousWithinAt.mono hsub)
    (fun r hr => (h r (hsub (Ioo_subset_Icc_self hr))).hasDerivAt
      (Icc_mem_nhds (hs.trans_lt hr.1) (hr.2.trans_le ht)))
  rw [eq_div_iff (sub_pos.2 hlt).ne'] at e
  rw [← e]
  have h0 := sub_nonneg.2 hst
  exact ⟨fun m hm => mul_le_mul_of_nonneg_right (hm r (Ioo_subset_Icc_self hr)) h0,
    fun M hM => mul_le_mul_of_nonneg_right (hM r (Ioo_subset_Icc_self hr)) h0⟩

theorem slopeLaw_iff_hasDerivWithinAt (hq : ContinuousOn (fun r => q (p r)) (Icc a b)) :
    (slopeLaw c q q).Adm a b p ↔
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun r => c (p r)) (q (p t)) (Icc a b) t := by
  refine ⟨fun H t ht => ?_, slopeLaw_of_hasDerivWithinAt⟩
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.1 hq t ht ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)] with r hr hrδ
  have near : ∀ u ∈ uIcc t r, q (p t) - ε ≤ q (p u) ∧ q (p u) ≤ q (p t) + ε := fun u hu => by
    have := h u (uIcc_subset_Icc ht hr hu) (dist_comm t u ▸ (Real.dist_left_le_of_mem_uIcc hu).trans_lt (by
      simpa [Real.dist_eq, abs_sub_comm] using hrδ))
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  rcases le_total t r with htr | hrt
  · rw [uIcc_of_le htr] at near
    have h := H t r ht.1 htr hr.2
    have h1 := h.1 _ fun u hu => (near u hu).1
    have h2 := h.2 _ fun u hu => (near u hu).2
    rw [abs_of_nonneg (sub_nonneg.2 htr), abs_le]
    constructor <;> linarith
  · rw [uIcc_of_ge hrt] at near
    have h := H r t hr.1 hrt ht.2
    have h1 := h.1 _ fun u hu => (near u hu).1
    have h2 := h.2 _ fun u hu => (near u hu).2
    rw [abs_of_nonpos (sub_nonpos.2 hrt), abs_le]
    constructor <;> linarith

open Feedback.Balance in
theorem slopeLaw_loop_iff {pool tgt : ℝ → ℝ} {m Λ δ g : ℝ} (hS : SlopeAgg pool m) (hd : DownSlope tgt δ)
    (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) (hg : 0 ≤ g) (hgain : δ * g < m) (u out : V → ℝ) :
    ∃ s : V → ℝ, (∀ v y, pool y = tgt (u v - g * y) ↔ y = s v) ∧
      ∀ (c : V → ℝ) (p : ℝ → V) (a b : ℝ), ContinuousOn (fun r => u (p r)) (Icc a b) →
        ContinuousOn (fun r => out (p r)) (Icc a b) →
        ((slopeLaw c (fun v => s v - out v) fun v => s v - out v).Adm a b p ↔
          ∀ t ∈ Icc a b, HasDerivWithinAt (fun r => c (p r)) (s (p t) - out (p t)) (Icc a b) t) := by
  have lip : LipschitzWith Λ.toNNReal tgt := LipschitzWith.of_dist_le_mul fun x y =>
    (hL x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal Λ) (abs_nonneg _))
  choose s hs one using fun w => unified_exists_unique hS lip.continuous hd hg hgain w
  have cont : Continuous s := by
    refine (LipschitzWith.of_dist_le_mul (K := (Λ / (m - δ * g)).toNNReal) fun w w' => ?_).continuous
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
    rw [Real.dist_eq, Real.dist_eq, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hgain), mul_comm]
    exact unified_rate hS hd hL hg (hs w) (hs w')
  exact ⟨fun v => s (u v), fun v y => ⟨one (u v) y, fun e => e ▸ hs (u v)⟩, fun c p a b hu ho =>
    slopeLaw_iff_hasDerivWithinAt (q := fun v => s (u v) - out v) ((cont.comp_continuousOn hu).sub ho)⟩

theorem corridor_iff_lipschitzOnWith {m M : ℝ} (hmM : m ≤ M) {f : ℝ → ℝ} {S : Set ℝ} :
    (∀ s ∈ S, ∀ t ∈ S, s ≤ t → m * (t - s) ≤ f t - f s ∧ f t - f s ≤ M * (t - s)) ↔
      LipschitzOnWith ((M - m) / 2).toNNReal (fun t => f t - (m + M) / 2 * t) S := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  simp only [Real.dist_eq, Real.coe_toNNReal _ (by linarith : 0 ≤ (M - m) / 2)]
  constructor
  · intro H s hs t ht
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h), abs_le]
      constructor <;> linarith [(H s hs t ht h).1, (H s hs t ht h).2]
    · rw [abs_of_nonneg (sub_nonneg.2 h), abs_le]
      constructor <;> linarith [(H t ht s hs h).1, (H t ht s hs h).2]
  · intro H s hs t ht h
    have := H t ht s hs
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_le] at this
    constructor <;> linarith [this.1, this.2]

theorem corridor_extends {m M : ℝ} (hmM : m ≤ M) {f : ℝ → ℝ} {S : Set ℝ}
    (H : ∀ s ∈ S, ∀ t ∈ S, s ≤ t → m * (t - s) ≤ f t - f s ∧ f t - f s ≤ M * (t - s)) :
    ∃ g : ℝ → ℝ, EqOn f g S ∧ ∀ s t, s ≤ t → m * (t - s) ≤ g t - g s ∧ g t - g s ≤ M * (t - s) := by
  obtain ⟨g, hg, e⟩ := ((corridor_iff_lipschitzOnWith hmM).1 H).extend_real
  have h := (corridor_iff_lipschitzOnWith hmM (f := fun t => g t + (m + M) / 2 * t) (S := univ)).2
    (by simpa using hg)
  exact ⟨_, fun t ht => by linarith [e ht], fun s t => h s trivial t trivial⟩

theorem oscillation_not_interval_law :
    ¬ ∃ L : IntervalLaw ℝ ℝ, ∀ a b p, L.Adm a b p ↔ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |p t - p s| ≤ 1 := by
  rintro ⟨L, h⟩
  have h₁ : L.Adm 0 1 id := (h _ _ _).2 fun s hs t ht => by
    rw [abs_le]; constructor <;> simp only [id] <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have h₂ : L.Adm 1 2 id := (h _ _ _).2 fun s hs t ht => by
    rw [abs_le]; constructor <;> simp only [id] <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have := (h _ _ _).1 (L.glue zero_le_one one_le_two h₁ h₂) 0 (by norm_num) 2 (by norm_num)
  norm_num at this

end Cascade.Histories.Time
