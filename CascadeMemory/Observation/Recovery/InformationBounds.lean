import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Fisher information and the best allocation of readings

For laws on finitely many outcomes that depend differentiably on a parameter, the spread of any estimate is bounded
below through the Fisher information (`cramer_rao`); where the information is `0`, the mean of every estimate has
derivative `0`.

With independent readings `o a x` plus noise of unit variance and a share `w a` of the readings given to `a`, the
estimate with coefficients `c` of a target `f = ∑ a, c a • o a` has variance `∑ a, c a ^ 2 / w a` per reading.  Some
allocation and coefficients bring this to at most `s ^ 2` iff some coefficients have `∑ a, |c a| ≤ s`
(`exists_allocation_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery

open Finset Topology

theorem cramer_rao {Ω : Type*} [Fintype Ω] {p : ℝ → Ω → ℝ} {p' : Ω → ℝ} {θ τ : ℝ}
    (h0 : ∀ᶠ θ' in 𝓝 θ, ∀ ω, 0 ≤ p θ' ω) (h1 : ∀ᶠ θ' in 𝓝 θ, ∑ ω, p θ' ω = 1)
    (hp : ∀ ω, HasDerivAt (fun θ => p θ ω) (p' ω) θ) (T : Ω → ℝ)
    (hT : HasDerivAt (fun θ => ∑ ω, p θ ω * T ω) τ θ) (m : ℝ) :
    τ ^ 2 ≤ (∑ ω, p θ ω * (T ω - m) ^ 2) * ∑ ω, p' ω ^ 2 / p θ ω := by
  have hz : ∀ ω, p θ ω = 0 → p' ω = 0 := fun ω h =>
    IsLocalMin.hasDerivAt_eq_zero (h0.mono fun θ' h' => h.trans_le (h' ω)) (hp ω)
  have hs : ∑ ω, p' ω = 0 :=
    (HasDerivAt.fun_sum (u := univ) fun ω _ => hp ω).unique ((hasDerivAt_const θ 1).congr_of_eventuallyEq h1)
  have hτ : τ = ∑ ω, p' ω * (T ω - m) := by
    rw [hT.unique (HasDerivAt.fun_sum fun ω _ => (hp ω).mul_const (T ω))]
    simp [mul_sub, sum_sub_distrib, ← sum_mul, hs]
  rw [hτ]
  refine sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun ω _ => mul_nonneg (h0.self_of_nhds ω) (sq_nonneg _))
    (fun ω _ => div_nonneg (sq_nonneg _) (h0.self_of_nhds ω)) fun ω _ => ?_
  by_cases h : p θ ω = 0
  · simp [h, hz ω h]
  · field_simp

theorem exists_allocation_iff {ι V : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup V] [Module ℝ V]
    (o : ι → V →ₗ[ℝ] ℝ) (f : V →ₗ[ℝ] ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∃ w c : ι → ℝ, (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧ (∀ a, w a = 0 → c a = 0) ∧ ∑ a, c a • o a = f ∧
        ∑ a, c a ^ 2 / w a ≤ s ^ 2) ↔
      ∃ c : ι → ℝ, ∑ a, c a • o a = f ∧ ∑ a, |c a| ≤ s := by
  constructor
  · rintro ⟨w, c, hw, hw1, hc, hf, h⟩
    refine ⟨c, hf, abs_le_of_sq_le_sq' ?_ hs |>.2⟩
    refine (sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (fun a _ => div_nonneg (sq_nonneg (c a)) (hw a))
      (fun a _ => hw a) fun a _ => ?_).trans (by rwa [hw1, mul_one])
    by_cases h : w a = 0
    · simp [h, hc a h]
    · rw [sq_abs, div_mul_cancel₀ _ h]
  · rintro ⟨c, hf, h⟩
    rcases (sum_nonneg fun a _ => abs_nonneg (c a) : 0 ≤ ∑ a, |c a|).eq_or_lt with h0 | h0
    · have hc : ∀ a, c a = 0 := fun a =>
        abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun a _ => abs_nonneg (c a)).1 h0.symm a (mem_univ a))
      classical
      obtain ⟨a⟩ := ‹Nonempty ι›
      exact ⟨Pi.single a 1, c, fun b => (Pi.single_nonneg.2 zero_le_one : (0 : ι → ℝ) ≤ _) b, by simp, fun b _ => hc b,
        hf, by simp [hc, sq_nonneg]⟩
    · refine ⟨fun a => |c a| / ∑ b, |c b|, c, fun a => by positivity, by rw [← Finset.sum_div, div_self h0.ne'],
        fun a ha => by simpa [h0.ne'] using ha, hf, ?_⟩
      have : ∀ a, c a ^ 2 / (|c a| / ∑ b, |c b|) = |c a| * ∑ b, |c b| := fun a => by
        by_cases ha : c a = 0
        · simp [ha]
        · have := abs_pos.2 ha
          rw [← sq_abs]; field_simp
      simp only [this, ← sum_mul, ← sq]
      exact pow_le_pow_left₀ h0.le h 2

end Cascade.Observation.Recovery
