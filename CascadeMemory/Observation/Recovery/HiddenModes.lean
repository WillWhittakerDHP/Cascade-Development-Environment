import CascadeMemory.Observation.Recovery.NeverSeenHorizon

/-!
# Hidden modes over extension fields

In finite dimension the eigenvalues with an unread eigenvector over an extension `L` are the roots in `L` of the
characteristic polynomial of the never-seen dynamics (`exists_unread_eigenvector_iff_root`).  So over an algebraically
closed extension the eigenvector test decides whether the state is recovered (`neverSeen_eq_bot_iff_eigenvectors`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery

open scoped TensorProduct
open Module

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W]
  [Module K W] (L : Type) [Field L] [Algebra K L]

theorem exists_unread_eigenvector_iff_root (A : End K V) (C : V →ₗ[K] W) (μ : L) :
    (∃ v : L ⊗[K] V, v ≠ 0 ∧ A.baseChange L v = μ • v ∧ C.baseChange L v = 0) ↔
      Polynomial.aeval μ (A.restrict (neverSeen_invariant A C)).charpoly = 0 := by
  let B := A.restrict (neverSeen_invariant A C)
  let i := (neverSeen A C).subtype
  have hi : Function.Injective (i.baseChange L) :=
    Flat.lTensor_preserves_injective_linearMap i (neverSeen A C).injective_subtype
  have hAi : ∀ u, A.baseChange L (i.baseChange L u) = i.baseChange L (B.baseChange L u) := fun u => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    rfl
  have hCi : ∀ u, C.baseChange L (i.baseChange L u) = 0 := fun u => by
    have : C ∘ₗ i = 0 := LinearMap.ext fun x => mem_neverSeen.1 x.2 0
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, this, LinearMap.baseChange_zero,
      LinearMap.zero_apply]
  rw [← Polynomial.eval_map_algebraMap, ← LinearMap.charpoly_baseChange, ← Polynomial.IsRoot.def,
    ← End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · rintro ⟨v, hv, hA, hC⟩
    have hpow : ∀ k, C.baseChange L ((A.baseChange L ^ k) v) = 0 := fun k => by
      have : (A.baseChange L ^ k) v = μ ^ k • v := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', End.mul_apply, ih, map_smul, hA, smul_smul, ← pow_succ]
      rw [this, map_smul, hC, smul_zero]
    -- the kernel of the finite history extends to the kernel of the extended history
    have hpi : ∀ (x : L ⊗[K] (Fin (finrank K V) → W)) k, TensorProduct.piRight K L L (fun _ => W) x k =
        (LinearMap.proj (R := K) (φ := fun _ => W) k).baseChange L x := fun x k => by
      induction x with
      | tmul a w => simp
      | add x y hx hy => rw [map_add, Pi.add_apply, hx, hy, map_add]
    have h0 : (histMap A C (finrank K V)).baseChange L v = 0 := by
      refine (TensorProduct.piRight K L L fun _ => W).injective (funext fun k => ?_)
      rw [hpi, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, map_zero, Pi.zero_apply]
      have : LinearMap.proj k ∘ₗ histMap A C (finrank K V) = C ∘ₗ A ^ (k : ℕ) := rfl
      rw [this, LinearMap.baseChange_comp, LinearMap.baseChange_pow]
      exact hpow k
    obtain ⟨u, rfl⟩ := (Flat.lTensor_exact (M := L) (f := i) (g := histMap A C (finrank K V))
      (LinearMap.exact_iff.2 (by rw [ker_histMap, ← neverSeen_eq_unobSub_finrank, Submodule.range_subtype]))
      v).1 h0
    change i.baseChange L u ≠ 0 at hv
    change A.baseChange L (i.baseChange L u) = μ • i.baseChange L u at hA
    refine End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 (hi ?_),
      (map_ne_zero_iff _ hi).1 hv⟩
    rw [← hAi, hA, map_smul]
  · intro h
    obtain ⟨u, hu⟩ := h.exists_hasEigenvector
    exact ⟨i.baseChange L u, (map_ne_zero_iff _ hi).2 hu.2,
      by rw [hAi, End.mem_eigenspace_iff.1 hu.1, map_smul], hCi u⟩

theorem neverSeen_eq_bot_iff_eigenvectors [IsAlgClosed L] (A : End K V) (C : V →ₗ[K] W) :
    neverSeen A C = ⊥ ↔
      ∀ (μ : L) (v : L ⊗[K] V), A.baseChange L v = μ • v → C.baseChange L v = 0 → v = 0 := by
  have h := fun μ => exists_unread_eigenvector_iff_root L A C μ
  constructor
  · intro h0 μ v hA hC
    by_contra hv
    have : (A.restrict (neverSeen_invariant A C)).charpoly = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
        (by rw [LinearMap.charpoly_natDegree, h0, finrank_bot])
    simpa [this] using (h μ).1 ⟨v, hv, hA, hC⟩
  · intro h'
    by_contra h0
    have : (A.restrict (neverSeen_invariant A C)).charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (LinearMap.charpoly_monic _).ne_zero, LinearMap.charpoly_natDegree]
      exact_mod_cast mt Submodule.finrank_eq_zero.1 h0
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_aeval_eq_zero L _ this
    obtain ⟨v, hv, hA, hC⟩ := (h μ).2 hμ
    exact hv (h' μ v hA hC)

end Cascade.Observation.Recovery
