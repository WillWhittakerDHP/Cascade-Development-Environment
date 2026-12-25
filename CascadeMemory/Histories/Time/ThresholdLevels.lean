import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Durations above a level: from other levels, and from one value

`LevelsFix` says of a family of profiles that the times above some finitely many levels fix the time above every level.
On a window of nonzero finite length:
* for all profiles with values in `V`, this holds exactly when `V` is finite (`finite_levels_iff`);
* for a family whose level-durations, as functions of the level, form a convex set, exactly when these functions span a
  finite-dimensional space (`levelsFix_iff_of_convex`);
* without convexity finite dimension still suffices (`levelsFix_of_finiteDimensional`);
* without convexity finite dimension is not necessary: `LevelsFix` holds of the profiles `t + a` on `[0, 1]` with
  `0 ≤ a ≤ 1` (`levelsFix_shifts`), and their level-durations span a space of infinite dimension
  (`shifts_not_finiteDimensional`).

A value above a level at one date shows that a positive time is spent above it right after that date if the profile is
continuous from the right there (`duration_pos_of_value`), and otherwise need not (`value_without_duration`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.Durations

open MeasureTheory Set

/-- Some finite set of levels fixes, for the profiles in `F`, the time above every level.  `μ` is the length of time on
the window. -/
def LevelsFix {T R : Type*} [MeasurableSpace T] [LinearOrder R] (μ : Measure T) (F : Set (T → R)) : Prop :=
  ∃ C : Finset R, ∀ x ∈ F, ∀ y ∈ F, (∀ c ∈ C, μ {t | c < x t} = μ {t | c < y t}) →
    ∀ c, μ {t | c < x t} = μ {t | c < y t}

section Families
variable {T R : Type*} [MeasurableSpace T] [LinearOrder R] {μ : Measure T}

theorem finite_levels_iff (hμ : μ univ ≠ 0) (V : Set R) : LevelsFix μ {x : T → R | ∀ t, x t ∈ V} ↔ V.Finite := by
  constructor
  · rintro ⟨C, hC⟩
    have key : ∀ v ∈ V, ∀ w ∈ V, {c ∈ C | c < v} = {c ∈ C | c < w} → ¬ v < w := fun v hv w hw e h => hμ <| by
      have := hC (fun _ => v) (fun _ => hv) (fun _ => w) (fun _ => hw) (fun c hc => ?_) v
      · simpa [h] using this.symm
      · have := Finset.ext_iff.1 e c
        simp only [Finset.mem_filter, hc, true_and] at this
        simp only [this]
    refine Finite.of_finite_image (C.powerset.finite_toSet.subset ?_) (f := fun v => {c ∈ C | c < v})
      fun v hv w hw e => le_antisymm (not_lt.1 (key w hw v hv e.symm)) (not_lt.1 (key v hv w hw e))
    rintro _ ⟨v, -, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _))
  · intro hV
    refine ⟨hV.toFinset, fun x hx y hy h c => ?_⟩
    rcases (V ∩ Iic c).eq_empty_or_nonempty with he | hne
    · have : ∀ z : T → R, (∀ t, z t ∈ V) → {t | c < z t} = univ := fun z hz => eq_univ_of_forall fun t =>
        not_le.1 fun hc => (he ▸ (⟨hz t, hc⟩ : z t ∈ V ∩ Iic c) : z t ∈ (∅ : Set R))
      rw [this x hx, this y hy]
    · obtain ⟨v, ⟨hv, hvc⟩, hm⟩ := (hV.inter_of_left _).exists_maximal hne
      have : ∀ z : T → R, (∀ t, z t ∈ V) → {t | c < z t} = {t | v < z t} := fun z hz => Set.ext fun t =>
        ⟨fun h => lt_of_le_of_lt hvc h, fun h => not_le.1 fun hc => (hm ⟨hz t, hc⟩ h.le).not_gt h⟩
      rw [this x hx, this y hy]
      exact h v (by simpa using hv)

theorem levelsFix_of_finiteDimensional [IsFiniteMeasure μ] {F : Set (T → R)}
    (h : FiniteDimensional ℝ (vectorSpan ℝ ((fun x c => μ.real {t | c < x t}) '' F))) : LevelsFix μ F := by
  classical
  set W := vectorSpan ℝ ((fun (x : T → R) c => μ.real {t | c < x t}) '' F) with hW
  let K : Finset R → Submodule ℝ W := fun C => ⨅ c ∈ C, LinearMap.ker (LinearMap.proj c ∘ₗ W.subtype)
  obtain ⟨_, ⟨C, rfl⟩, hC⟩ := wellFounded_lt.has_min (range K) (range_nonempty K)
  refine ⟨C, fun x hx y hy e c => ?_⟩
  let d : W := ⟨_, vsub_mem_vectorSpan ℝ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)⟩
  have hd : d ∈ K C := by
    simp only [K, Submodule.mem_iInf]
    intro c hc
    simp [d, measureReal_def, e c hc]
  have hle : K (insert c C) ≤ K C := biInf_mono fun _ => Finset.mem_insert_of_mem
  have := (hle.eq_of_not_lt (hC _ ⟨_, rfl⟩)).ge hd
  simp only [K, Submodule.mem_iInf] at this
  have := this c (Finset.mem_insert_self _ _)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    (by simpa [d, sub_eq_zero, measureReal_def] using this)

theorem levelsFix_iff_of_convex [IsFiniteMeasure μ] {F : Set (T → R)}
    (hF : Convex ℝ ((fun x c => μ.real {t | c < x t}) '' F)) :
    LevelsFix μ F ↔ FiniteDimensional ℝ (vectorSpan ℝ ((fun x c => μ.real {t | c < x t}) '' F)) := by
  refine ⟨?_, levelsFix_of_finiteDimensional⟩
  rintro ⟨C, hC⟩
  set G := (fun (x : T → R) c => μ.real {t | c < x t}) '' F with hG
  -- Every vector of the span is a multiple of one difference.
  have key : ∀ v ∈ vectorSpan ℝ G, v = 0 ∨ ∃ r : ℝ, 0 < r ∧ ∃ g ∈ G, ∃ h ∈ G, v = r • (g - h) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨g, hg, h, hh, rfl⟩ := hv; exact .inr ⟨1, one_pos, g, hg, h, hh, by simp⟩
    | zero => exact .inl rfl
    | add v w _ _ hv hw =>
      rcases hv with rfl | ⟨r, hr, g, hg, h, hh, rfl⟩
      · simpa using hw
      rcases hw with rfl | ⟨s, hs, g', hg', h', hh', rfl⟩
      · exact .inr ⟨r, hr, g, hg, h, hh, by simp⟩
      have hrs : r / (r + s) + s / (r + s) = 1 := by field_simp
      refine .inr ⟨r + s, by positivity, _, hF hg hg' (by positivity) (by positivity) hrs, _,
        hF hh hh' (by positivity) (by positivity) hrs, ?_⟩
      ext c
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    | smul a v _ hv =>
      rcases hv with rfl | ⟨r, hr, g, hg, h, hh, rfl⟩
      · simp
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · exact .inr ⟨-a * r, mul_pos (neg_pos.2 ha) hr, h, hh, g, hg, by
          rw [smul_smul, neg_mul, neg_smul, ← smul_neg, neg_sub]⟩
      · simp
      · exact .inr ⟨a * r, mul_pos ha hr, g, hg, h, hh, smul_smul _ _ _⟩
  let E : vectorSpan ℝ G →ₗ[ℝ] (C → ℝ) := LinearMap.funLeft ℝ ℝ (Subtype.val : C → R) ∘ₗ (vectorSpan ℝ G).subtype
  refine FiniteDimensional.of_injective E ((injective_iff_map_eq_zero E).2 ?_)
  rintro ⟨v, hv⟩ h0
  rcases key v hv with rfl | ⟨r, hr, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  · rfl
  have := hC x hx y hy fun c hc => by
    have := congrFun h0 ⟨c, hc⟩
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (by simpa [E, LinearMap.funLeft_apply, hr.ne', sub_eq_zero, measureReal_def] using this)
  ext c
  simp [measureReal_def, this c]

end Families

theorem levelsFix_shifts :
    LevelsFix (volume.restrict (Icc (0 : ℝ) 1)) {x | ∃ a ∈ Icc (0 : ℝ) 1, x = fun t => t + a} := by
  have key : ∀ a ∈ Icc (0 : ℝ) 1, volume.restrict (Icc (0 : ℝ) 1) {t | 1 < t + a} = ENNReal.ofReal a := by
    intro a ha
    rw [Measure.restrict_apply (measurableSet_lt (by fun_prop) (by fun_prop)),
      show {t | 1 < t + a} ∩ Icc 0 1 = Ioc (1 - a) 1 from Set.ext fun t =>
        ⟨fun h => ⟨by linarith [show 1 < t + a from h.1], h.2.2⟩, fun h =>
          ⟨show 1 < t + a by linarith [h.1], by linarith [h.1, ha.2], h.2⟩⟩]
    simp
  refine ⟨{1}, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h c
  have := h 1 (Finset.mem_singleton_self 1)
  rw [key a ha, key b hb, ENNReal.ofReal_eq_ofReal_iff ha.1 hb.1] at this
  rw [this]

theorem shifts_not_finiteDimensional :
    ¬ FiniteDimensional ℝ (vectorSpan ℝ ((fun (x : ℝ → ℝ) c => (volume.restrict (Icc (0 : ℝ) 1)).real {t | c < x t}) ''
      {x | ∃ a ∈ Icc (0 : ℝ) 1, x = fun t => t + a})) := by
  intro hfin
  set G := (fun (x : ℝ → ℝ) c => (volume.restrict (Icc (0 : ℝ) 1)).real {t | c < x t}) ''
    {x | ∃ a ∈ Icc (0 : ℝ) 1, x = fun t => t + a} with hG
  have key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ c, 1 ≤ c →
      (volume.restrict (Icc (0 : ℝ) 1)).real {t | c < t + a} = max (1 - (c - a)) 0 := by
    intro a ha c hc
    rw [measureReal_def, Measure.restrict_apply (measurableSet_lt (by fun_prop) (by fun_prop)),
      show {t | c < t + a} ∩ Icc 0 1 = Ioc (c - a) 1 from Set.ext fun t =>
        ⟨fun h => ⟨by linarith [show c < t + a from h.1], h.2.2⟩, fun h =>
          ⟨show c < t + a by linarith [h.1], by linarith [h.1, ha.2], h.2⟩⟩, Real.volume_Ioc, ENNReal.toReal_ofReal']
  -- The members of the span that vanish from `1 + a` on: these subspaces shrink strictly as `a` decreases to `0`.
  let K : ℝ → Submodule ℝ (vectorSpan ℝ G) := fun a =>
    ⨅ c ∈ Ici (1 + a), LinearMap.ker (LinearMap.proj c ∘ₗ (vectorSpan ℝ G).subtype)
  have hK : ∀ a (w : vectorSpan ℝ G), w ∈ K a ↔ ∀ c, 1 + a ≤ c → w.1 c = 0 := fun a w => by
    simp [K, Submodule.mem_iInf]
  obtain ⟨_, ⟨a, ha, rfl⟩, hmin⟩ := wellFounded_lt.has_min (K '' Ioc 0 1) ⟨_, 1, ⟨one_pos, le_rfl⟩, rfl⟩
  have ha0 := ha.1
  refine hmin _ ⟨a / 2, ⟨by linarith, by linarith [ha.2]⟩, rfl⟩ (lt_of_le_not_ge (fun w hw => ?_) fun hle => ?_)
  · exact (hK _ _).2 fun c hc => (hK _ _).1 hw c (by linarith)
  · let w : vectorSpan ℝ G := ⟨_, vsub_mem_vectorSpan ℝ
      (mem_image_of_mem _ ⟨a, ⟨ha.1.le, ha.2⟩, rfl⟩) (mem_image_of_mem _ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)⟩
    have hw : ∀ c, 1 ≤ c → w.1 c = max (1 - (c - a)) 0 - max (1 - (c - 0)) 0 := fun c hc => by
      rw [← key a ⟨ha.1.le, ha.2⟩ c hc, ← key 0 ⟨le_rfl, zero_le_one⟩ c hc]; rfl
    have h1 : w ∈ K a := (hK _ _).2 fun c hc => by
      rw [hw c (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]
    have h2 := (hK _ _).1 (hle h1) (1 + a / 2) le_rfl
    rw [hw _ (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)] at h2
    linarith

theorem duration_pos_of_value {x : ℝ → ℝ} {t b c : ℝ} (hx : ContinuousWithinAt x (Ici t) t) (h : c < x t)
    (hb : t < b) :
    0 < volume ({s | c < x s} ∩ Ico t b) := by
  obtain ⟨u, hu, hs⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hb).1 (hx.eventually (lt_mem_nhds h))
  exact lt_of_lt_of_le (by simpa using ⟨hu, hb⟩) (measure_mono (s := Ico t (min u b)) fun s h =>
    ⟨hs ⟨h.1, h.2.trans_le (min_le_left _ _)⟩, h.1, h.2.trans_le (min_le_right _ _)⟩)

theorem value_without_duration : ∃ x : ℝ → ℝ, 0 < x 0 ∧ volume {s | 0 < x s} = 0 :=
  ⟨fun s => if s = 0 then 1 else 0, by simp, measure_mono_null (t := {0}) (fun s hs => by
    by_contra h; simp [show s ≠ 0 from h] at hs) (by simp)⟩

end Cascade.Histories.Time.Durations
