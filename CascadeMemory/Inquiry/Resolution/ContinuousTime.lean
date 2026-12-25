import CascadeMemory.Inquiry.Resolution.LinearTargets

/-!
# In continuous time a full history resolves the target at one date iff at every date

For `x' = A x` on a finite-dimensional real space, read through `C` at every time `s ≥ 0`, the states whose record is
`0` are those of `neverSeen A C`, as for the discrete dynamics (`exp_record_eq_zero_iff`).  The target at a date
`t ≥ 0` is resolved by the full record iff its original value is (`resolved_iff_resolved_zero`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Resolution.ContinuousTime

open NormedSpace Filter Topology LinearTargets
open Cascade.Observation.Recovery (neverSeen mem_neverSeen)

theorem exp_record_eq_zero_iff {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] (A : V →L[ℝ] V) (C : V →ₗ[ℝ] W) (x : V) :
    (∀ s : ℝ, 0 ≤ s → C (exp (s • A) x) = 0) ↔ x ∈ neverSeen A.toLinearMap C := by
  have := FiniteDimensional.complete ℝ V
  have := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℝ] V)
  constructor
  · let H : Submodule ℝ V :=
      ⨅ s : Set.Ici (0 : ℝ), LinearMap.ker (C ∘ₗ (exp (s.1 • A) : V →L[ℝ] V).toLinearMap)
    have hH : ∀ {x}, x ∈ H ↔ ∀ s : ℝ, 0 ≤ s → C (exp (s • A) x) = 0 := by simp [H, Submodule.mem_iInf]
    -- `A x` is the derivative of the flow at `0`, a limit of difference quotients in `H`
    have hA : ∀ x ∈ H, A x ∈ H := fun x hx => by
      have hd : HasDerivAt (fun s : ℝ => exp (s • A) x) (A x) 0 := by
        simpa using (hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)).clm_apply (hasDerivAt_const (0 : ℝ) x)
      refine H.closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      refine H.smul_mem _ (H.sub_mem (hH.2 fun s hs => ?_) (by simpa using hx))
      have := hH.1 hx (s + t) (add_nonneg hs (le_of_lt ht))
      rw [add_smul, exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)] at this
      simpa using this
    intro hx
    have hk : ∀ k : ℕ, (A.toLinearMap ^ k) x ∈ H := fun k => by
      induction k with
      | zero => exact hH.2 hx
      | succ k ih => rw [pow_succ']; exact hA _ ih
    exact mem_neverSeen.2 fun k => by simpa using hH.1 (hk k) 0 le_rfl
  · intro hx s _
    have hs : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • (s • A) ^ n) x) (exp (s • A) x) :=
      (exp_series_hasSum_exp' (𝕂 := ℝ) (s • A)).mapL (ContinuousLinearMap.apply ℝ V x)
    have hmem : exp (s • A) x ∈ neverSeen A.toLinearMap C :=
      (neverSeen A.toLinearMap C).closed_of_finiteDimensional.mem_of_tendsto hs
        (Eventually.of_forall fun n => Submodule.sum_mem _ fun k _ => by
          have := pow_mem_unseen hx k
          rw [smul_pow]
          refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
          rwa [← ContinuousLinearMap.coe_pow] at this)
    exact mem_neverSeen.1 hmem 0

theorem resolved_iff_resolved_zero {V W Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Y] [Module ℝ Y] (A : V →L[ℝ] V) (C : V →ₗ[ℝ] W) (F : V →ₗ[ℝ] Y)
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ x x', (∀ s : ℝ, 0 ≤ s → C (exp (s • A) x) = C (exp (s • A) x')) → F (exp (t • A) x) = F (exp (t • A) x')) ↔
      ∀ x x', (∀ s : ℝ, 0 ≤ s → C (exp (s • A) x) = C (exp (s • A) x')) → F x = F x' := by
  have := FiniteDimensional.complete ℝ V
  have hadd : ∀ (s r : ℝ) (x : V), exp ((s + r) • A) x = exp (s • A) (exp (r • A) x) := fun s r x => by
    have := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℝ] V)
    rw [add_smul, exp_add_of_commute (((Commute.refl A).smul_left s).smul_right r)]; rfl
  let H := neverSeen A.toLinearMap C
  have hH : ∀ {x}, x ∈ H ↔ ∀ s : ℝ, 0 ≤ s → C (exp (s • A) x) = 0 := (exp_record_eq_zero_iff A C _).symm
  have hsub : ∀ {x x'}, (∀ s : ℝ, 0 ≤ s → C (exp (s • A) x) = C (exp (s • A) x')) ↔ x - x' ∈ H := by
    simp [hH, sub_eq_zero]
  have hmap : ∀ x ∈ H, exp (t • A) x ∈ H := fun x hx => hH.2 fun s hs => by
    rw [← hadd]; exact hH.1 hx _ (add_nonneg hs ht)
  have hinj : Function.Injective ((exp (t • A) : V →L[ℝ] V).toLinearMap.restrict hmap) := by
    intro x y h
    have hc : ∀ z, exp ((-t) • A) (exp (t • A) z) = z := fun z => by rw [← hadd]; simp
    exact Subtype.ext ((hc x).symm.trans ((congrArg _ (congrArg Subtype.val h)).trans (hc y)))
  constructor
  · intro h x x' hx
    obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective hinj ⟨_, hsub.1 hx⟩
    have := h z 0 (hsub.2 (by simp))
    rw [← sub_eq_zero, ← map_sub]
    exact (congrArg F (congrArg Subtype.val hz)).symm.trans (by simpa using this)
  · intro h x x' hx
    exact h _ _ (hsub.2 (by rw [← map_sub]; exact hmap _ (hsub.1 hx)))

end Cascade.Inquiry.Resolution.ContinuousTime
