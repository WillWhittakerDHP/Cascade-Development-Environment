import Cascade.Agreement

/-!
# Point separation, joint images and marginal fields are distinct demands

On two bits take the family `diag` of the equal pairs and the family `anti` of the unequal ones.  The two coordinates
together tell every two states apart, yet each coordinate has the same field on both families
(`Cascade.Agreement.Separating.marginals_not_joint`).  So separating points does not make the pair of separate marginal
fields tell families apart.  The image under the joint view does, and so does the single question whether the bits
differ, which does not separate points.
-/

set_option autoImplicit false

namespace Cascade.Observation.Views.JointImageMarginals

open Cascade.Agreement Separating Cascade.Answer

theorem separation_not_marginal :
    Function.Injective (view coord) ∧ (∀ i, Field diag (coord i) = Field anti (coord i)) ∧
      view coord '' diag ≠ view coord '' anti ∧
      Field diag (fun p => p.1 != p.2) ≠ Field anti (fun p => p.1 != p.2) ∧
      ¬ Function.Injective fun p : Bool × Bool => p.1 != p.2 := by
  obtain ⟨h, h', hd, ha⟩ := marginals_not_joint
  refine ⟨fun p q e => Prod.ext (congrFun e false) (congrFun e true), h, h', by simp [hd, ha], fun h => ?_⟩
  exact absurd (@h (false, false) (true, true) rfl) (by decide)

end Cascade.Observation.Views.JointImageMarginals
