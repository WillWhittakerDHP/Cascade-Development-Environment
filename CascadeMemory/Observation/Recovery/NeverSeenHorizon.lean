import CascadeMemory.Inquiry.Resolution.LinearTargets
import CascadeMemory.Observation.Plateau.LinearBridge
import CascadeMemory.Observation.Recovery.LinearCriterion
import CascadeMemory.Observation.Recovery.LinearRecovery

/-!
# The never-seen subspace and the finite horizon

The states that no reading ever sees form the largest invariant subspace that the reading maps to `0`.  In finite
dimension they are those missed by the first `dim V` readings, so a target at any date is decided by that
history if the whole record decides it.  For the shift on sequences the never-seen subspace is `0`, yet no finite
history recovers the state.

The zero sets of two consecutive histories can agree about a target without having become constant: for the shift on
`k + 1` coordinates every history of length at most `k` leaves the last coordinate arbitrary, and the history of length
`k + 1` resolves it (`shift_target_agrees_then_resolved`; `k = 2` gives lengths 1 and 2, then 3).  So the hypothesis
of `unobSub_stable` cannot be weakened to agreement on a target.
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

theorem isGreatest_neverSeen (A : Module.End K V) (C : V →ₗ[K] W) :
    IsGreatest {P : Submodule K V | P ≤ P.comap A ∧ P ≤ LinearMap.ker C} (neverSeen A C) := by
  refine ⟨⟨neverSeen_invariant A C, fun x hx => by simpa using mem_neverSeen.1 hx 0⟩, ?_⟩
  rintro P ⟨hA, hC⟩ x hx
  have : ∀ k, (A ^ k) x ∈ P := fun k => by
    induction k with
    | zero => exact hx
    | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hA ih
  exact mem_neverSeen.2 fun k => hC (this k)

theorem neverSeen_eq_unobSub_finrank [FiniteDimensional K V] (A : Module.End K V) (C : V →ₗ[K] W) :
    neverSeen A C = unobSub A C (Module.finrank K V) :=
  le_antisymm (iInf_le _ _) (le_iInf fun N => (le_total N (Module.finrank K V)).elim (unobSub_anti A C)
    fun h => (unobSub_eq_of_ge A C h).ge)

theorem datedResolved_iff_finrank [FiniteDimensional K V] (A : Module.End K V) (C : V →ₗ[K] W)
    (F : V →ₗ[K] Z) (t : ℕ) :
    Inquiry.Resolution.LinearTargets.DatedResolved A C F t ↔
      Resolves Set.univ (histMap A C (Module.finrank K V)) (F ∘ₗ A ^ t) := by
  rw [Inquiry.Resolution.LinearTargets.datedResolved_iff, LinearCriterion.resolves_univ_iff_ker_le, ker_histMap,
    ← neverSeen_eq_unobSub_finrank]
  simp only [SetLike.le_def, LinearMap.mem_ker, LinearMap.comp_apply]

theorem shift_neverSeen_eq_bot_not_resolved (K : Type) [Field K] :
    neverSeen (LinearMap.funLeft K K Nat.succ) (LinearMap.proj 0) = ⊥ ∧
      ∀ N, ¬ Resolves Set.univ (histMap (LinearMap.funLeft K K Nat.succ) (LinearMap.proj 0) N)
        (LinearMap.id : (ℕ → K) →ₗ[K] ℕ → K) := by
  have key : ∀ k (x : ℕ → K), ((LinearMap.funLeft K K Nat.succ) ^ k) x 0 = x k := fun k => by
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ, Module.End.mul_apply, ih]; rfl
  refine ⟨(Submodule.eq_bot_iff _).2 fun x hx => funext fun k => ?_, fun N h => ?_⟩
  · simpa [key] using mem_neverSeen.1 hx k
  · rw [LinearCriterion.resolves_univ_iff_ker_le, ker_histMap] at h
    have : Pi.single N 1 ∈ unobSub (LinearMap.funLeft K K Nat.succ) (LinearMap.proj 0) N := fun k hk => by
      simp [key, hk.ne]
    simpa using congrFun (h this) N

open Plateau Plateau.LinearBridge in
theorem shift_target_agrees_then_resolved (k : ℕ) :
    (∀ N ≤ k, (unobSub (shiftEnd k) (obsMap k) N).map
        (LinearMap.proj (Fin.last k) : State k →ₗ[ℚ] ℚ) = ⊤ ∧
      ¬ Resolves Set.univ (histMap (shiftEnd k) (obsMap k) N)
        (LinearMap.proj (Fin.last k) : State k →ₗ[ℚ] ℚ)) ∧
    (unobSub (shiftEnd k) (obsMap k) (k + 1)).map (LinearMap.proj (Fin.last k) : State k →ₗ[ℚ] ℚ) = ⊥ ∧
      Resolves Set.univ (histMap (shiftEnd k) (obsMap k) (k + 1))
        (LinearMap.proj (Fin.last k) : State k →ₗ[ℚ] ℚ) := by
  simp only [LinearCriterion.resolves_univ_iff_ker_le, ker_histMap]
  have hlast : ∀ N ≤ k, lastBasis k ∈ unobSub (shiftEnd k) (obsMap k) N := fun N hN n hn =>
    (lastBasis_unob k).1 n (hn.trans_le hN)
  have h1 : lastBasis k (Fin.last k) = 1 := by simp [lastBasis]
  have hzero : unobSub (shiftEnd k) (obsMap k) (k + 1) ≤
      LinearMap.ker (LinearMap.proj (Fin.last k) : State k →ₗ[ℚ] ℚ) := fun x hx => by
    have := hx k (Nat.lt_succ_self k)
    rw [obs_pow_eq_reading, reading_eq] at this
    simpa [Fin.last] using this
  refine ⟨fun N hN => ⟨eq_top_iff.2 fun q _ => ⟨q • lastBasis k, Submodule.smul_mem _ q (hlast N hN), ?_⟩,
    fun h => ?_⟩, LinearMap.le_ker_iff_map.1 hzero, hzero⟩
  · simp [h1]
  · exact one_ne_zero (h1.symm.trans (h (hlast N hN)))

end Cascade.Observation.Recovery
