import Cascade.Examples.SuppliedLanding

/-!
# Deleting laws on suppliers

The six premises on reports and inputs are held in place, and all three laws on suppliers vary (`laws`).  Over the
family the landing is determined only when all three laws are kept, and the upper end gives the same answer; the
organization `baseOrg` gives the answer yes under all eight selections (`fixed_and_family`).  So it agrees with the
family exactly when no law is deleted (`base_agrees_iff`).
-/
namespace Cascade.Organization.Rival.PossibleAnswers.SupplierLaws
open Cascade Cascade.Reference Cascade.Examples.SuppliedLanding

/-- The full premises with each of the three laws on classifications kept or deleted. -/
def laws (a l b : Bool) : Premises :=
  { Premises.full with perspA := a, lawA := l, perspB := b }

theorem fixed_and_family (a l b : Bool) :
    semanticAnswer (inputOrg (laws a l b) baseOrg) qLand = .determined .yes ∧
    semanticAnswerOver (family (laws a l b)).denote (input (laws a l b)) qLand =
      (if a && l && b then .determined .yes else .underdetermined ⟨true,true,false⟩) ∧
    semanticAnswerA (upper (laws a l b)).toAtoms (input (laws a l b)) qLand =
      semanticAnswerOver (family (laws a l b)).denote (input (laws a l b)) qLand := by
  refine ⟨polar_landing, ?_, union_agrees _⟩
  rw [verdict]
  cases a <;> cases l <;> cases b <;> rfl

theorem base_agrees_iff (a l b : Bool) :
    (semanticAnswer (inputOrg (laws a l b) baseOrg) qLand =
      semanticAnswerOver (family (laws a l b)).denote (input (laws a l b)) qLand) ↔
    a = true ∧ l = true ∧ b = true := by
  rw [(fixed_and_family a l b).1, (fixed_and_family a l b).2.1]
  cases a <;> cases l <;> cases b <;> decide

end Cascade.Organization.Rival.PossibleAnswers.SupplierLaws
