import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Offsets of finite exponential sums read through a window

Let a signal be a finite sum of exponentials `a ν * exp (2πiνt)` with nonzero coefficients, read through a weight `μ`:
a finite measure on the displacements in the window, which is `dirac 0` for the raw signal and uniform for an average.
If the times at which readings are compared accumulate somewhere, as in any interval of positive length, the readings
fix the offset exactly when `0` is the only common period of the frequencies that `μ` does not annihilate
(`offset_determined_on_iff`).
-/

set_option autoImplicit false

open Complex Filter Topology MeasureTheory

namespace Cascade.JointIdentification.Gauge

/-- The exponential of frequency `ν`. -/
private noncomputable def wave (ν t : ℝ) : ℂ := exp (2 * Real.pi * I * ν * t)

private theorem wave_add (ν s t : ℝ) : wave ν (s + t) = wave ν s * wave ν t := by
  simp only [wave, ← exp_add]; push_cast; ring_nf

private theorem wave_eq_one_iff {ν c : ℝ} : wave ν c = 1 ↔ ∃ k : ℤ, ν * c = k := by
  rw [wave, exp_eq_one_iff]
  refine exists_congr fun k => ?_
  have := two_pi_I_ne_zero
  rw [show 2 * Real.pi * I * ν * c = (ν * c : ℂ) * (2 * Real.pi * I) by ring, mul_left_inj' this]
  exact_mod_cast Iff.rfl

private theorem linearIndependent_wave : LinearIndependent ℂ wave := by
  let χ : ℝ → Multiplicative ℝ →* ℂ := fun ν =>
    { toFun := fun t => wave ν t.toAdd, map_one' := by simp [wave], map_mul' := fun s t => wave_add ν _ _ }
  refine (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp χ fun ν ν' h => ?_
  by_contra hne
  have h1 (t : ℝ) : wave (ν - ν') t = 1 := by
    refine mul_right_cancel₀ (show wave ν' t ≠ 0 from exp_ne_zero _) ?_
    rw [one_mul]
    refine Eq.trans ?_ (show wave ν t = wave ν' t from DFunLike.congr_fun h (Multiplicative.ofAdd t))
    simp only [wave, ← exp_add]; push_cast; ring_nf
  obtain ⟨k, hk⟩ := wave_eq_one_iff.1 (h1 (1 / (2 * (ν - ν'))))
  have : (2 * k : ℝ) = 1 := by rw [← hk]; field_simp [sub_ne_zero.2 hne]
  have : 2 * k = 1 := by exact_mod_cast this
  omega

theorem offset_determined_on_iff {Λ : Finset ℝ} {a : ℝ → ℂ} (ha : ∀ ν ∈ Λ, a ν ≠ 0) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {J : Set ℝ} {x₀ : ℝ} (hJ : AccPt x₀ (𝓟 J)) (d₀ : ℝ) :
    let e : ℝ → ℝ → ℂ := fun ν t => exp (2 * Real.pi * I * ν * t)
    let read : ℝ → ℂ := fun t => ∫ s, ∑ ν ∈ Λ, a ν * e ν (t + s) ∂μ
    (∀ d, (∀ t ∈ J, read (t + d) = read (t + d₀)) → d = d₀) ↔
      ∀ c, (∀ ν ∈ Λ, ∫ s, e ν s ∂μ ≠ 0 → ∃ k : ℤ, ν * c = k) → c = 0 := by
  intro e read
  change (∀ d, (∀ t ∈ J, read (t + d) = read (t + d₀)) → d = d₀) ↔
      ∀ c, (∀ ν ∈ Λ, ∫ s, wave ν s ∂μ ≠ 0 → ∃ k : ℤ, ν * c = k) → c = 0
  have hread (t : ℝ) : read t = ∑ ν ∈ Λ, a ν * (∫ s, wave ν s ∂μ) * wave ν t := by
    have hi (ν : ℝ) : Integrable (fun s => a ν * wave ν (t + s)) μ :=
      Integrable.of_bound (by unfold wave; fun_prop) ‖a ν‖ (.of_forall fun s => by
        rw [norm_mul, wave, show 2 * Real.pi * I * ν * ((t + s : ℝ) : ℂ) = ((2 * Real.pi * ν * (t + s) : ℝ) : ℂ) * I by
          push_cast; ring, norm_exp_ofReal_mul_I, mul_one])
    change ∫ s, ∑ ν ∈ Λ, a ν * wave ν (t + s) ∂μ = _
    rw [integral_finsetSum _ fun ν _ => hi ν]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [wave_add, integral_const_mul]
    ring
  have key (d : ℝ) : (∀ t ∈ J, read (t + d) = read (t + d₀)) ↔
      ∀ ν ∈ Λ, ∫ s, wave ν s ∂μ ≠ 0 → ∃ k : ℤ, ν * (d - d₀) = k := by
    have han (d : ℝ) : AnalyticOnNhd ℝ (fun t => read (t + d)) Set.univ := by
      simp only [hread, wave]
      intro t _
      have ht : AnalyticAt ℝ (fun t : ℝ => ((t + d : ℝ) : ℂ)) t :=
        (ofRealCLM.analyticAt _).comp (f := fun t => t + d) (by fun_prop)
      exact Finset.analyticAt_fun_sum _ fun ν _ => analyticAt_const.mul
        (analyticAt_cexp.restrictScalars.comp (analyticAt_const.mul ht))
    have hall : (∀ t ∈ J, read (t + d) = read (t + d₀)) ↔ ∀ t, read (t + d) = read (t + d₀) :=
      ⟨fun h => congrFun ((han d).eq_of_frequently_eq (han d₀) ((accPt_iff_frequently_nhdsNE.1 hJ).mono h)),
        fun h t _ => h t⟩
    have hsub (t : ℝ) : read (t + d) - read (t + d₀) =
        ∑ ν ∈ Λ, (a ν * (∫ s, wave ν s ∂μ) * wave ν d₀ * (wave ν (d - d₀) - 1)) • wave ν t := by
      rw [hread, hread, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [wave_add, wave_add, show wave ν d = wave ν d₀ * wave ν (d - d₀) by rw [← wave_add]; congr 1; ring,
        smul_eq_mul]
      ring
    rw [hall]
    simp only [← sub_eq_zero (b := read _), hsub]
    constructor
    · intro h ν hν hμ
      have := linearIndependent_iff'.1 linearIndependent_wave Λ _ (funext fun t => by simpa using h t) ν hν
      rw [mul_eq_zero, sub_eq_zero] at this
      exact wave_eq_one_iff.1 (this.resolve_left (mul_ne_zero (mul_ne_zero (ha ν hν) hμ) (exp_ne_zero _)))
    · intro h t
      refine Finset.sum_eq_zero fun ν hν => ?_
      by_cases hμ : ∫ s, wave ν s ∂μ = 0
      · simp [hμ]
      · simp [wave_eq_one_iff.2 (h ν hν hμ)]
  simp only [key]
  exact ⟨fun h c hc => by simpa using h (c + d₀) (by simpa using hc), fun h d hd => sub_eq_zero.1 (h _ hd)⟩

end Cascade.JointIdentification.Gauge
