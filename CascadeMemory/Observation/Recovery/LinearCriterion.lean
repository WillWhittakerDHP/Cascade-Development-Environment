import CascadeMemory.Observation.Recovery.LinearRecovery

/-!
# The kernel criterion for linear recovery, and the generalized PBH test

A linear observation of an unrestricted vector space resolves a linear target iff the kernel of the observation lies in
the kernel of the target (`resolves_univ_iff_ker_le`), and then a linear recovery map exists
(`exists_linear_recovery_iff`, in `Observation.Recovery.LinearRecovery`).  Applied to a history of readings,
`Cascade.Observation.Recovery.LinearCriterion.resolves_univ_iff_ker_le` is the kernel form of the criterion for
functional observability of Montanari, Duan, Aguirre and Motter (2022), PNAS 119 e2113750119, Eq. 3 (read in SRC-0331,
arXiv 2201.07256v1, p. 2).  Both are the case `P = ⊤` of the criteria on a subspace (`resolves_submodule_iff`,
`exists_linear_recovery_on_iff`).

* Two readings can recover a target (`history_resolves`) while no history recovers the full state
  (`state_never_resolved`).
* The generalized PBH test can hold while no history recovers the target
  (`Cascade.Observation.Recovery.LinearCriterion.jordan_pbh_holds`,
  `Cascade.Observation.Recovery.LinearCriterion.jordan_not_recoverable`): Example 2 of SRC-0196 (Montanari, Duan and
  Motter 2025, arXiv 2402.03245v2, p. 5), whole and over any field.
* On a family that is not a subspace, exact recovery can hold with no affine recovery map
  (`AffineSecants.Examples.TriangleSecants`).
-/

namespace Cascade.Observation.Recovery.LinearCriterion

open Cascade.Observation

/-! ## 1. The kernel criterion is exact resolution on the unrestricted space -/

section General

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

theorem resolves_univ_iff_ker_le (O : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    Resolves Set.univ O F ↔ LinearMap.ker O ≤ LinearMap.ker F := by
  simpa using resolves_submodule_iff ⊤ O F

end General

/-! ## 2. A target recoverable from a history, while the state is not

Discrete time `x_{k+1} = A x_k`, reading `y_k = C x_k`, with `histMap A C N` the first `N` readings.  Here
`x = (x₁, x₂, x₃)`, `A(x₁, x₂, x₃) = (x₂, 0, x₃)`, `C x = x₁`, target `F x = x₂`. -/

section SnapshotHistory

/-- The dynamics. -/
def A1 : Module.End ℚ (ℚ × ℚ × ℚ) where
  toFun x := (x.2.1, 0, x.2.2)
  map_add' x y := by simp
  map_smul' c x := by simp

def C1 : ℚ × ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ (ℚ × ℚ)
def F1 : ℚ × ℚ × ℚ →ₗ[ℚ] ℚ := (LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))

theorem history_resolves : Resolves Set.univ (histMap A1 C1 2) F1 := by
  intro x _ x' _ h
  have := congrFun h ⟨1, by norm_num⟩
  simpa [histMap, C1, F1, A1] using this

theorem A1_pow_third (k : ℕ) (c : ℚ) : (A1 ^ k) (0, 0, c) = (0, 0, c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Module.End.mul_apply]; simp [A1]; exact ih

theorem state_never_resolved (N : ℕ) :
    ¬ ∃ f : (Fin N → ℚ) → Bool,
      f (histMap A1 C1 N (0, 0, 0)) = decide (((0, 0, 0) : ℚ × ℚ × ℚ).2.2 = 0) ∧
      f (histMap A1 C1 N (0, 0, 1)) = decide (((0, 0, 1) : ℚ × ℚ × ℚ).2.2 = 0) :=
  Cascade.Abstraction.nonidentifiable (histMap A1 C1 N) (fun x => decide (x.2.2 = 0))
    (by funext k; simp [histMap, C1, A1_pow_third]) (by decide)

end SnapshotHistory

/-! ## 3. The generalized PBH test without recovery

Montanari–Duan–Motter (2025), Example 2: `A` the nilpotent Jordan block
`(x₁, x₂, x₃) ↦ (x₂, x₃, 0)`, `C x = x₃`, `F x = x₂`, over any field. -/

section Jordan

variable {K : Type} [Field K]

def AJ : Module.End K (K × K × K) where
  toFun x := (x.2.1, x.2.2, 0)
  map_add' x y := by simp
  map_smul' c x := by simp

def CJ : K × K × K →ₗ[K] K := (LinearMap.snd K K K).comp (LinearMap.snd K K (K × K))
def FJ : K × K × K →ₗ[K] K := (LinearMap.fst K K K).comp (LinearMap.snd K K (K × K))

/-- `(λ I - A) x`. -/
def pencil (l : K) (x : K × K × K) : K × K × K := l • x - AJ x

theorem jordan_pbh_holds (l : K) :
    ∃ (u : K × K × K) (v : K), ∀ x : K × K × K,
      FJ x = u.1 * (pencil l x).1 + u.2.1 * (pencil l x).2.1 + u.2.2 * (pencil l x).2.2 +
        v * CJ x := by
  by_cases hl : l = 0
  · refine ⟨(-1, 0, 0), 0, fun x => ?_⟩
    subst hl; simp [pencil, AJ, FJ, CJ]
  · refine ⟨(0, l⁻¹, l⁻¹ * l⁻¹), 0, fun x => ?_⟩
    simp [pencil, AJ, FJ, CJ]
    field_simp
    ring

theorem AJ_pow_e2 (k : ℕ) : CJ ((AJ ^ k) ((0, 1, 0) : K × K × K)) = 0 := by
  rcases k with _ | _ | k
  · simp [CJ]
  · simp [CJ, AJ]
  · have h2 : (AJ ^ 2) ((0, 1, 0) : K × K × K) = 0 := by
      rw [pow_two, Module.End.mul_apply]; simp [AJ]
    rw [show k + 1 + 1 = k + 2 by ring, pow_add, Module.End.mul_apply, h2, map_zero, map_zero]

theorem jordan_not_recoverable (N : ℕ) : ¬ Resolves Set.univ (histMap (AJ (K := K)) CJ N) FJ := by
  rw [resolves_univ_iff_ker_le, ker_histMap]
  intro h
  have := h (show ((0, 1, 0) : K × K × K) ∈ unobSub AJ CJ N from fun k _ => AJ_pow_e2 k)
  simp [FJ] at this

end Jordan

end Cascade.Observation.Recovery.LinearCriterion
