import CascadeMemory.Observation.Recovery.UnknownInputs
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Observability of a target and control of the transposed system

Over `ℝ` in finite dimension, transpose `x' = A x`, `y = C x` to `x' = Aᵀ x + Cᵀ u`.  From rest the transposed
system reaches exactly the orthogonal complement of the states whose readings all vanish (`exists_traj_adjoint_eq_iff`).
So if the readings determine the target `F x`, the transposed system can drive `F x` to every value `F` takes
(`exists_input_of_functional_observability`); the converse fails (`output_control_without_observability`).
Over the field with two elements the implication fails (`transpose_no_control_zmod_two`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.Observers

open Inquiry.DisturbingTests
open scoped InnerProductSpace

variable {V W Z : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [AddCommGroup Z] [Module ℝ Z]

theorem inner_traj_adjoint (A : Module.End ℝ V) (C : V →ₗ[ℝ] W) (u : ℕ → W) (x : V) (n : ℕ) :
    ⟪x, traj A.adjoint C.adjoint u 0 n⟫_ℝ = ∑ k ∈ Finset.range n, ⟪C ((A ^ k) x), u (n - 1 - k)⟫_ℝ := by
  induction n generalizing x with
  | zero => simp [traj]
  | succ n ih =>
    rw [traj, inner_add_right, LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right, ih,
      Finset.sum_range_succ']
    simp only [pow_succ, Module.End.mul_apply, pow_zero, Module.End.one_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; omega

theorem exists_traj_adjoint_eq_iff (A : Module.End ℝ V) (C : V →ₗ[ℝ] W) (n : ℕ) (x : V) :
    (∃ u, traj A.adjoint C.adjoint u 0 n = x) ↔ x ∈ (unobSub A C n)ᗮ := by
  let S := LinearMap.range (UnknownInputs.trajMap A.adjoint C.adjoint n ∘ₗ LinearMap.inr ℝ V (ℕ → W))
  have hS : Sᗮ = unobSub A C n := by
    ext y
    simp only [S, Submodule.mem_orthogonal', LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      LinearMap.comp_apply, LinearMap.inr_apply, UnknownInputs.trajMap_apply, inner_traj_adjoint]
    refine ⟨fun h k hk => ?_, fun h u => Finset.sum_eq_zero fun k hk => by
      rw [h k (Finset.mem_range.1 hk), inner_zero_left]⟩
    have := h fun j => C ((A ^ (n - 1 - j)) y)
    rw [Finset.sum_congr rfl fun k hk => by rw [show n - 1 - (n - 1 - k) = k by have := Finset.mem_range.1 hk; omega],
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg] at this
    exact inner_self_eq_zero.1 (this k (Finset.mem_range.2 hk))
  rw [← hS, Submodule.orthogonal_orthogonal]
  simp [S, UnknownInputs.trajMap_apply]

theorem exists_input_of_functional_observability {A : Module.End ℝ V} {C : V →ₗ[ℝ] W} {F : V →ₗ[ℝ] Z} {n : ℕ}
    (h : Resolves Set.univ (histMap A C n) F) (x : V) :
    ∃ u, F (traj A.adjoint C.adjoint u 0 n) = F x := by
  have h : unobSub A C n ≤ LinearMap.ker F := by
    simpa [ker_histMap] using (resolves_submodule_iff ⊤ (histMap A C n) F).1 (by simpa using h)
  obtain ⟨y, hy, z, hz, rfl⟩ := (unobSub A C n).exists_add_mem_mem_orthogonal x
  obtain ⟨u, rfl⟩ := (exists_traj_adjoint_eq_iff A C n z).2 hz
  exact ⟨u, by rw [map_add, h hy, zero_add]⟩

theorem output_control_without_observability :
    ∃ (C F : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ),
      (∀ n, ¬ Resolves Set.univ (histMap 0 C n) F) ∧
        ∀ n > 0, ∀ z, ∃ u, F (traj (LinearMap.adjoint 0) C.adjoint u 0 n) = z := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1
  have he : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := fun i j => by simp [e, EuclideanSpace.inner_single_left]
  refine ⟨innerₛₗ ℝ (e 0), innerₛₗ ℝ (e 0 + e 1), fun n h => ?_, fun n hn z => ⟨fun _ => z, ?_⟩⟩
  · have := h (e 1) trivial 0 trivial (funext fun k => by rcases k with ⟨_ | k, _⟩ <;> simp [histMap, he])
    rw [innerₛₗ_apply_apply, innerₛₗ_apply_apply, inner_add_left, he, he, inner_zero_right] at this
    simp at this
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [traj, map_zero, LinearMap.zero_apply, zero_add, innerₛₗ_apply_apply, LinearMap.adjoint_inner_right]
    rw [innerₛₗ_apply_apply, inner_add_right, he, he]
    simp

theorem transpose_no_control_zmod_two :
    let C : Matrix (Fin 1) (Fin 2) (ZMod 2) := !![1, 1]
    (∀ n > 0, Resolves Set.univ (histMap 0 C.mulVecLin n) C.mulVecLin) ∧ (∃ x, C.mulVecLin x ≠ 0) ∧
      ∀ u n, C.mulVecLin (traj 0 C.transpose.mulVecLin u 0 n) = 0 := by
  intro C
  refine ⟨fun n hn x _ y _ h => ?_, ⟨![1, 0], by decide⟩, fun u n => ?_⟩
  · simpa [histMap] using congrFun h ⟨0, hn⟩
  · have hC : ∀ v, C.mulVecLin (C.transpose.mulVecLin v) = 0 := by decide
    cases n with
    | zero => exact map_zero _
    | succ n => rw [traj, LinearMap.zero_apply, zero_add, hC]

end Cascade.Observation.Recovery.Observers
