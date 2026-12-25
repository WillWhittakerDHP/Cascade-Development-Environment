import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The error of an observer with feedthrough in continuous time

Under the closure identity of `Exactness.feedthrough_observer_error`, along `x' = A x + b` with reading `y = C x`, the
estimate `w + E y` of `F x`, where `w' = N w + J y + (F - E C) b`, has error `exp (t N)` applied to its initial error
(`feedthrough_observer_error_continuous`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.Exactness

theorem feedthrough_observer_error_continuous {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {A : V →L[ℝ] V} {C : V →L[ℝ] W} {F : V →L[ℝ] Z} {E J : W →L[ℝ] Z} {N : Z →L[ℝ] Z}
    (hclose : (F - E ∘L C) ∘L A = N ∘L (F - E ∘L C) + J ∘L C) {b x : ℝ → V} {w : ℝ → Z}
    (hx : ∀ t, HasDerivAt x (A (x t) + b t) t)
    (hw : ∀ t, HasDerivAt w (N (w t) + J (C (x t)) + (F - E ∘L C) (b t)) t) (t : ℝ) :
    w t + E (C (x t)) - F (x t) = NormedSpace.exp (t • N) (w 0 - (F - E ∘L C) (x 0)) := by
  have he : ∀ t, HasDerivAt (fun t => w t - (F - E ∘L C) (x t)) (N (w t - (F - E ∘L C) (x t))) t := fun t => by
    refine ((hw t).sub ((F - E ∘L C).hasFDerivAt.comp_hasDerivAt t (hx t))).congr_deriv ?_
    have := DFunLike.congr_fun hclose (x t)
    rw [map_add, ← ContinuousLinearMap.comp_apply _ A, this, map_sub, ContinuousLinearMap.add_apply]
    simp only [ContinuousLinearMap.comp_apply]
    abel
  have hexp : ∀ t, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • N) (w 0 - (F - E ∘L C) (x 0)))
      (N (NormedSpace.exp (t • N) (w 0 - (F - E ∘L C) (x 0)))) t := fun t =>
    (hasDerivAt_exp_smul_const' N t).clm_apply (hasDerivAt_const t _) |>.congr_deriv (by simp)
  have := ODE_solution_unique_univ (v := fun _ => N) (s := fun _ => Set.univ) (t₀ := 0)
    (fun _ => N.lipschitz.lipschitzOnWith) (fun t => ⟨he t, trivial⟩) (fun t => ⟨hexp t, trivial⟩) (by simp)
  rw [← congrFun this t]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
  abel

end Cascade.Observation.Recovery.Exactness
