import CascadeMemory.Inquiry.Resolution.UnseenDynamics
import CascadeMemory.Observation.Recovery.Observers
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Observer and state feedback can be designed separately

Feed `u = -G xh` back from the observer's estimate `xh` of the state of `x' = A x + B u`, `y = C x`.  In finite
dimension the closed loop of state and estimate has characteristic polynomial that of `A - B G` times that of `A - L C`
(`charpoly_closedLoop`).  So over `ℝ` it tends to `0` from every start iff the state feedback `G` does with the
state read directly and the observer gain `L` makes every estimation error vanish (`tendsto_closedLoop_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.Observers

open Filter Topology Polynomial Inquiry.DisturbingTests

section Algebra

variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]

/-- One step of the pair (state, estimate) when the input is `-G` of the estimate. -/
def closedLoop (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W) (G : V →ₗ[K] U) (L : W →ₗ[K] V) :
    Module.End K (V × V) :=
  LinearMap.prod (A.coprod (-(B ∘ₗ G))) ((L ∘ₗ C).coprod (A - B ∘ₗ G - L ∘ₗ C))

theorem closedLoop_pow_apply (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W) (G : V →ₗ[K] U)
    (L : W →ₗ[K] V) {u : ℕ → U} {x₀ xh₀ : V} (hu : ∀ n, u n = -G (est A B C L u x₀ xh₀ n)) (n : ℕ) :
    (closedLoop A B C G L ^ n) (x₀, xh₀) = (traj A B u x₀ n, est A B C L u x₀ xh₀ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, traj, est, hu]
    ext <;> simp [closedLoop]
    abel

theorem charpoly_closedLoop [FiniteDimensional K V] (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W)
    (G : V →ₗ[K] U) (L : W →ₗ[K] V) :
    (closedLoop A B C G L).charpoly = (A - B ∘ₗ G).charpoly * (A - L ∘ₗ C).charpoly := by
  -- in the coordinates state and error the loop is block triangular
  let e : (V × V) ≃ₗ[K] V × V := LinearEquiv.ofInvolutive (LinearMap.prod (.fst K V V) (.fst K V V - .snd K V V))
    fun p => by simp
  let b := Module.Free.chooseBasis K V
  have h : LinearMap.toMatrix (b.prod b) (b.prod b) (e.conj (closedLoop A B C G L)) =
      Matrix.fromBlocks (LinearMap.toMatrix b b (A - B ∘ₗ G)) (LinearMap.toMatrix b b (B ∘ₗ G)) 0
        (LinearMap.toMatrix b b (A - L ∘ₗ C)) := by
    have he : ∀ p, e p = (p.1, p.1 - p.2) := fun _ => rfl
    have he' : ∀ p, e.symm p = (p.1, p.1 - p.2) := fun _ => rfl
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix_apply, he, he', closedLoop, LinearEquiv.conj_apply, sub_eq_add_neg]
    abel
  rw [← LinearEquiv.charpoly_conj e, ← LinearMap.charpoly_toMatrix _ (b.prod b), h,
    Matrix.charpoly_fromBlocks_zero₂₁, LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]

end Algebra

theorem tendsto_pow_iff_roots {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (T : Module.End ℝ V) :
    (∀ x, Tendsto (fun n => (T ^ n) x) atTop (𝓝 0)) ↔ ∀ μ : ℂ, aeval μ T.charpoly = 0 → ‖μ‖ < 1 := by
  let b := Module.finBasis ℝ V
  -- coordinates, as complex numbers
  let F : V →ₗ[ℝ] Fin (Module.finrank ℝ V) → ℂ :=
    LinearMap.pi fun i => Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.proj i ∘ₗ b.equivFun.toLinearMap
  have hF : Topology.IsClosedEmbedding F := LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 fun x y h =>
    b.equivFun.injective (funext fun i => Complex.ofReal_injective (congrFun h i)))
  have hFC : ∀ w, F.liftBaseChange ℂ w = 0 → w = 0 := fun w hw => by
    have : F.liftBaseChange ℂ = (b.baseChange ℂ).equivFun.toLinearMap :=
      (b.baseChange ℂ).ext fun i => by ext j; simp [F, Finsupp.single_apply, apply_ite Complex.ofReal]
    rw [this] at hw
    exact (b.baseChange ℂ).equivFun.map_eq_zero_iff.1 hw
  have key := Inquiry.Resolution.LinearTargets.tendsto_iff_maxGenEigenspace_baseChange (A := T) (U := ⊤)
    (fun _ _ => trivial) F
  simp only [Submodule.mem_top, true_implies, Submodule.baseChange_top, top_inf_eq] at key
  have hT : ∀ x, Tendsto (fun n => (T ^ n) x) atTop (𝓝 0) ↔ Tendsto (fun n => F ((T ^ n) x)) atTop (𝓝 0) :=
    fun x => by rw [hF.tendsto_nhds_iff, map_zero]; rfl
  simp only [hT, key]
  refine forall_congr' fun μ => ?_
  have hroot : aeval μ T.charpoly = 0 ↔ Module.End.maxGenEigenspace (T.baseChange ℂ) μ ≠ ⊥ := by
    rw [← Polynomial.eval_map_algebraMap, ← LinearMap.charpoly_baseChange, ← Polynomial.IsRoot.def,
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact (Module.End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one ENat.top_pos).symm
  rw [hroot, ← not_le, not_imp_not, Submodule.eq_bot_iff]
  exact imp_congr_right fun _ => forall₂_congr fun w _ => ⟨hFC w, fun h => by rw [h, map_zero]⟩

theorem tendsto_closedLoop_iff {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U] (A : Module.End ℝ V) (B : U →ₗ[ℝ] V)
    (C : V →ₗ[ℝ] W) (G : V →ₗ[ℝ] U) (L : W →ₗ[ℝ] V) :
    (∀ p, Tendsto (fun n => (closedLoop A B C G L ^ n) p) atTop (𝓝 0)) ↔
      (∀ x, Tendsto (fun n => ((A - B ∘ₗ G) ^ n) x) atTop (𝓝 0)) ∧
        ∀ x, Tendsto (fun n => ((A - L ∘ₗ C) ^ n) x) atTop (𝓝 0) := by
  simp only [tendsto_pow_iff_roots, charpoly_closedLoop, map_mul, mul_eq_zero, or_imp, forall_and]

end Cascade.Observation.Recovery.Observers
