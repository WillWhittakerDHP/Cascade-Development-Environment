import CascadeMemory.Histories.Time.Durations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# What records of durations determine

The least record that answers every duration question is the occupation profile: on a window of occasions
(`timeIn_eq_iff_profile_eq`), and for a measurable reading of a measured time with countably many values
(`durations_eq_iff_profile_eq`); in general it is the image measure (`durations_eq_iff_map_eq`).

Let a history spend the time `p v ≥ 0` at each of finitely many values `v`, in a window of positive length `T`, so that
it spends `f ⬝ᵥ p` in the condition with indicator `f`.  A finite menu of durations settles a further one exactly when
the further condition's indicator is an affine combination of the menu's (`menu_settles_iff`).  If the values are
tuples, one coordinate per channel, and the menu is every duration of a single channel, these are the sums of functions
of single channels (`channel_durations_settle_iff`).

For any finite set of levels there is a one-parameter family of strictly increasing continuous profiles `t + r * b t`,
not all equal on `[0, 1]`, that spend the same times above each of the levels (`thresholds_leave_parameter_open`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.Durations

open MeasureTheory

theorem timeIn_eq_iff_profile_eq {V : Type} {n : ℕ} [DecidableEq V] {x y : Fin n → V} :
    (∀ (P : V → Prop) [DecidablePred P], timeIn x P = timeIn y P) ↔ profile x = profile y := by
  refine ⟨fun h => funext fun v => h (· = v), fun h P _ => ?_⟩
  obtain ⟨σ, rfl⟩ := exists_perm_of_profile_eq h
  exact timeIn_perm y P σ

section Measured
variable {T V : Type*} [MeasurableSpace T] [MeasurableSpace V] {μ : Measure T} {x y : T → V}

theorem durations_eq_iff_map_eq (hx : Measurable x) (hy : Measurable y) :
    (∀ P, MeasurableSet P → μ (x ⁻¹' P) = μ (y ⁻¹' P)) ↔ μ.map x = μ.map y := by
  rw [Measure.ext_iff]
  exact forall₂_congr fun P hP => by rw [Measure.map_apply hx hP, Measure.map_apply hy hP]

theorem durations_eq_iff_profile_eq [Countable V] [MeasurableSingletonClass V] (hx : Measurable x) (hy : Measurable y) :
    (∀ P : Set V, μ (x ⁻¹' P) = μ (y ⁻¹' P)) ↔ ∀ v, μ (x ⁻¹' {v}) = μ (y ⁻¹' {v}) := by
  refine ⟨fun h v => h _, fun h P => (durations_eq_iff_map_eq hx hy).2 ?_ P P.to_countable.measurableSet⟩
  refine Measure.ext_of_singleton fun v => ?_
  rw [Measure.map_apply hx (measurableSet_singleton v), Measure.map_apply hy (measurableSet_singleton v), h]

end Measured

theorem menu_settles_iff {V J : Type*} [Fintype V] [Fintype J] {T : ℝ} (hT : 0 < T) (f : J → V → ℝ) (g : V → ℝ) :
    (∀ p q : V → ℝ, 0 ≤ p → 0 ≤ q → ∑ v, p v = T → ∑ v, q v = T → (∀ j, f j ⬝ᵥ p = f j ⬝ᵥ q) → g ⬝ᵥ p = g ⬝ᵥ q) ↔
      ∃ (a : J → ℝ) (b : ℝ), ∀ v, g v = b + ∑ j, a j * f j v := by
  classical
  constructor
  · intro H
    let D : (V → ℝ) → Module.Dual ℝ (V → ℝ) := dotProductBilin ℝ ℝ
    let L : Option J → Module.Dual ℝ (V → ℝ) := fun o => D (o.elim 1 f)
    have hker : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker (D g) := fun d hd => by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, Option.forall] at hd ⊢
      obtain ⟨h0, h1⟩ := hd
      replace h0 : ∑ v, d v = 0 := by simpa [L, D, dotProduct] using h0
      replace h1 : ∀ j, f j ⬝ᵥ d = 0 := h1
      change g ⬝ᵥ d = 0
      rcases isEmpty_or_nonempty V with hV | hV
      · simp [dotProduct]
      have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
      set m : ℝ := T / Fintype.card V with hm
      have hmp : 0 < m := div_pos hT hN
      set s : ℝ := ∑ v, |d v|
      have hs : 0 ≤ s := Finset.sum_nonneg fun v _ => abs_nonneg _
      have hsum : ∑ _v : V, m = T := by simp [hm]; field_simp
      have key := H ((fun _ => m) + (m / (1 + s)) • d) (fun _ => m) (fun v => ?_) (fun v => hmp.le) ?_ hsum fun j => ?_
      · rw [dotProduct_add, dotProduct_smul, add_eq_left, smul_eq_mul] at key
        exact (mul_eq_zero.1 key).resolve_left (by positivity)
      · have h2 : |d v| ≤ s := Finset.single_le_sum (fun v _ => abs_nonneg (d v)) (Finset.mem_univ v)
        have h3 : m / (1 + s) * -d v ≤ m := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (d v)]) hmp.le
        simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h0, hsum]
        ring
      · rw [dotProduct_add, dotProduct_smul, h1, smul_zero, add_zero]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (mem_span_of_iInf_ker_le_ker hker)
    refine ⟨fun j => c (some j), c none, fun v => ?_⟩
    have := LinearMap.congr_fun hc (Pi.single v 1)
    simpa [L, D, Fintype.sum_option] using this.symm
  · rintro ⟨a, b, hg⟩ p q - - hp hq h
    have e : ∀ r : V → ℝ, g ⬝ᵥ r = b * ∑ v, r v + ∑ j, a j * (f j ⬝ᵥ r) := fun r => by
      simp only [dotProduct, hg, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [e, e, hp, hq]
    simp only [h]

theorem channel_durations_settle_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] {T : ℝ} (hT : 0 < T) (g : (∀ i, V i) → ℝ) :
    (∀ p q : (∀ i, V i) → ℝ, 0 ≤ p → 0 ≤ q → ∑ v, p v = T → ∑ v, q v = T →
      (∀ i a, ∑ v with v i = a, p v = ∑ v with v i = a, q v) → g ⬝ᵥ p = g ⬝ᵥ q) ↔
      ∃ (b : ℝ) (f : ∀ i, V i → ℝ), ∀ v, g v = b + ∑ i, f i (v i) := by
  have h := menu_settles_iff hT (J := Σ i, V i) (fun j v => if v j.1 = j.2 then 1 else 0) g
  simp only [dotProduct, ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Sigma.forall] at h
  simp only [dotProduct]
  rw [h]
  simp only [mul_ite, mul_one, mul_zero, Fintype.sum_sigma, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact ⟨fun ⟨a, b, h⟩ => ⟨b, fun i x => a ⟨i, x⟩, h⟩, fun ⟨b, f, h⟩ => ⟨fun j => f j.1 j.2, b, h⟩⟩

theorem thresholds_leave_parameter_open (C : Finset ℝ) : ∃ b : ℝ → ℝ, (∃ t ∈ Set.Icc (0 : ℝ) 1, b t ≠ 0) ∧
    ∀ r ∈ Set.Ico (0 : ℝ) 1, Continuous (fun t => t + r * b t) ∧ StrictMono (fun t => t + r * b t) ∧
      ∀ c ∈ C, {t | c < t + r * b t} = {t | c < t} := by
  obtain ⟨m, hm, hmC⟩ := ((Set.Ioo_infinite (zero_lt_one' ℝ)).sdiff C.finite_toSet).nonempty
  obtain ⟨ε, hε, hd⟩ := Metric.isOpen_iff.1 C.finite_toSet.isClosed.isOpen_compl m hmC
  have hL : ∀ s t : ℝ, |max 0 (ε - |t - m|) - max 0 (ε - |s - m|)| ≤ |t - s| := fun s t => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    rw [sub_sub_sub_cancel_left, abs_sub_comm t s]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by simp)
  refine ⟨fun t => max 0 (ε - |t - m|), ⟨m, ⟨hm.1.le, hm.2.le⟩, by simp [hε.ne', hε.le]⟩, fun r hr => ?_⟩
  have hmono : StrictMono fun t => t + r * max 0 (ε - |t - m|) := fun s t hst => by
    have h1 := hL s t
    rw [abs_of_pos (sub_pos.2 hst)] at h1
    have := (abs_le.1 h1).1
    have : r * (max 0 (ε - |s - m|) - max 0 (ε - |t - m|)) ≤ r * (t - s) :=
      mul_le_mul_of_nonneg_left (by linarith) hr.1
    have : r * (t - s) < t - s := by nlinarith [hr.2]
    dsimp only
    linarith
  refine ⟨by fun_prop, hmono, fun c hc => Set.ext fun t => ?_⟩
  have h0 : max 0 (ε - |c - m|) = 0 := max_eq_left <| sub_nonpos.2 <| not_lt.1 fun h =>
    hd (by simpa [Real.dist_eq] using h) hc
  simpa [h0] using hmono.lt_iff_lt (a := c) (b := t)

end Cascade.Histories.Time.Durations
