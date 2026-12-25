import CascadeMemory.Observation.Recovery.NeverSeenHorizon
import CascadeMemory.Observation.Recovery.StableGains
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Stable observer gains in continuous time

For `x' = A x` on a finite-dimensional real space read through `C`, the error of the observer with gain `L` is
`exp (t (A - L C))` applied to its initial value.  Some gain makes the error of a target tend to `0` from every
start iff it does so on the never-seen subspace (`exists_gain_exp_tendsto_iff`); `exists_gain_tendsto_iff` is the case
of discrete time.
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery

open Filter Topology NormedSpace

variable {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [FiniteDimensional ℝ V] in
private lemma hasSum_exp_apply [CompleteSpace V] (T : V →L[ℝ] V) (x : V) :
    HasSum (fun n : ℕ => (n.factorial⁻¹ : ℝ) • (T ^ n) x) (exp T x) := by
  exact (exp_series_hasSum_exp' (𝕂 := ℝ) T).mapL (ContinuousLinearMap.apply ℝ V x)

omit [FiniteDimensional ℝ V] in
private lemma pow_apply_eq (T : V →L[ℝ] V) (n : ℕ) (x : V) : (T ^ n) x = (T.toLinearMap ^ n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, ContinuousLinearMap.mul_apply, Module.End.mul_apply, ih]; rfl

theorem exists_gain_exp_tendsto_iff (A : V →L[ℝ] V) (C : V →ₗ[ℝ] W) (F : V →ₗ[ℝ] Z) :
    (∃ L : W →ₗ[ℝ] V, ∀ x, Tendsto (fun t : ℝ =>
        F (exp (t • (A - LinearMap.toContinuousLinearMap (L ∘ₗ C))) x)) atTop (𝓝 0)) ↔
      ∀ x ∈ neverSeen A.toLinearMap C, Tendsto (fun t : ℝ => F (exp (t • A) x)) atTop (𝓝 0) := by
  have := FiniteDimensional.complete ℝ V
  have hU : ∀ (L : W →ₗ[ℝ] V) (t : ℝ), ∀ x ∈ neverSeen A.toLinearMap C,
      exp (t • (A - LinearMap.toContinuousLinearMap (L ∘ₗ C))) x = exp (t • A) x := fun L t x hx => by
    refine (hasSum_exp_apply _ x).unique ((hasSum_exp_apply (t • A) x).congr_fun fun n => ?_)
    rw [smul_pow, smul_pow, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, pow_apply_eq,
      pow_apply_eq]
    exact congrArg (fun y => _ • _ • y) (Exactness.gain_invisible_on_neverSeen A.toLinearMap C L n x hx)
  constructor
  · rintro ⟨L, hL⟩ x hx
    exact (hL x).congr fun t => by rw [hU L t x hx]
  · intro h
    -- a gain that makes `A + c - L C` nilpotent modulo the never-seen subspace, on which `A + c` is invertible
    let c := ‖A‖ + 1
    let U := neverSeen A.toLinearMap C
    let M : Module.End ℝ V := A.toLinearMap + c • 1
    obtain ⟨L, hL⟩ := exists_gain_pow_finrank_mem M C
    set d := Module.finrank ℝ V
    let N := A - LinearMap.toContinuousLinearMap (L ∘ₗ C)
    have hMU : ∀ x ∈ U, M x ∈ U := fun x hx => U.add_mem (neverSeen_invariant _ C x hx) (U.smul_mem c hx)
    have hle : neverSeen M C ≤ U := (isGreatest_neverSeen _ C).2 ⟨fun x hx => by
      simpa [M] using (neverSeen M C).sub_mem (neverSeen_invariant M C x hx) ((neverSeen M C).smul_mem c hx),
      (isGreatest_neverSeen M C).1.2⟩
    have hge : U ≤ neverSeen M C :=
      (isGreatest_neverSeen M C).2 ⟨hMU, (isGreatest_neverSeen A.toLinearMap C).1.2⟩
    have hinj : Function.Injective (M.restrict hMU) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x, hx⟩ h0
      have h0 : A x + c • x = 0 := congrArg Subtype.val h0
      have := A.le_opNorm x
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at this
      exact Subtype.ext (norm_le_zero_iff.1 (by linarith [show c * ‖x‖ = ‖A‖ * ‖x‖ + ‖x‖ by ring]))
    have hN : (N + c • 1 : V →L[ℝ] V).toLinearMap = M - L ∘ₗ C := by ext; simp [N, M]; abel
    refine ⟨L, fun x => ?_⟩
    obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.1 hinj).iterate d ⟨_, hle (hL x)⟩
    have hu : (M ^ d) u = ((M - L ∘ₗ C) ^ d) x := by
      rw [← Module.End.pow_apply, Module.End.pow_restrict] at hu
      exact congrArg Subtype.val hu
    have hk : ((N + c • 1 : V →L[ℝ] V) ^ d) (x - u) = 0 := by
      rw [pow_apply_eq, hN, map_sub, Exactness.gain_invisible_on_neverSeen M C L d u (hge u.2), hu, sub_self]
    have hexp : ∀ t : ℝ, exp (t • N) (x - u) =
        ∑ i ∈ Finset.range d, (Real.exp (-(c * t)) * t ^ i / i.factorial) • ((N + c • 1 : V →L[ℝ] V) ^ i) (x - u) := by
      intro t
      have e : t • N = algebraMap ℝ (V →L[ℝ] V) (-(c * t)) + t • (N + c • 1) := by
        ext; simp [Algebra.algebraMap_eq_smul_one, mul_smul, smul_comm t c]
      have := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℝ] V)
      rw [e, exp_add_of_commute (Algebra.commutes _ _), ← algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ,
        Algebra.algebraMap_eq_smul_one, smul_one_mul, ContinuousLinearMap.smul_apply,
        ← (hasSum_exp_apply (t • (N + c • 1)) (x - u)).tsum_eq, tsum_eq_sum (s := Finset.range d), Finset.smul_sum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_pow, ContinuousLinearMap.smul_apply, smul_smul, smul_smul]
        congr 1; ring
      · intro i hi
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 (Finset.mem_range.not.1 hi))
        rw [smul_pow, ContinuousLinearMap.smul_apply, pow_add (N + _), ContinuousLinearMap.mul_apply, hk, map_zero,
          smul_zero, smul_zero]
    have hsplit : ∀ t : ℝ, F (exp (t • N) x) = F (exp (t • A) u) + F (exp (t • N) (x - u)) := fun t => by
      rw [← hU L t u u.2, ← map_add, ← map_add, add_sub_cancel]
    simp only [N] at hsplit
    simp only [hsplit]
    rw [← add_zero (0 : Z)]
    refine (h u u.2).add ?_
    simp only [hexp, map_sum, map_smul, N]
    rw [← Finset.sum_const_zero (s := Finset.range d)]
    refine tendsto_finsetSum _ fun i _ => ?_
    have := (((isLittleO_pow_exp_pos_mul_atTop i (show 0 < c by positivity)).tendsto_div_nhds_zero).div_const
      (i.factorial : ℝ)).smul_const (F (((N + c • 1 : V →L[ℝ] V) ^ i) (x - u)))
    rw [zero_div, zero_smul] at this
    exact this.congr fun t => by rw [Real.exp_neg, div_eq_inv_mul (t ^ i)]

end Cascade.Observation.Recovery
