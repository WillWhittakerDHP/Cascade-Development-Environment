import Cascade.Examples.SuppliedLanding

/-! RR-09. Hold the six report/input premises in place and vary all three supplier laws. -/
namespace ThirdAssemblyRecovery.Landing
open Cascade Cascade.Reference Cascade.Examples.SuppliedLanding

def laws (a l b : Bool) : Premises :=
  { Premises.full with perspA := a, lawA := l, perspB := b }

theorem fixed_and_family (a l b : Bool) :
    semanticAnswer (inputOrg (laws a l b) baseOrg) qLand = .determined .yes ∧
    Verdict.ofPossible (PossibleAnsOver (family (laws a l b)).denote (input (laws a l b)) qLand) =
      (if a && l && b then .determined .yes else .underdetermined ⟨true,true,false⟩) ∧
    Verdict.ofPossible (PossibleAnsA (upper (laws a l b)).toAtoms (input (laws a l b)) qLand) =
      Verdict.ofPossible (PossibleAnsOver (family (laws a l b)).denote (input (laws a l b)) qLand) := by
  refine ⟨polar_landing, ?_, union_agrees _⟩
  rw [verdict]
  cases a <;> cases l <;> cases b <;> rfl

theorem base_agrees_iff (a l b : Bool) :
    (semanticAnswer (inputOrg (laws a l b) baseOrg) qLand =
      Verdict.ofPossible (PossibleAnsOver (family (laws a l b)).denote (input (laws a l b)) qLand)) ↔
    a = true ∧ l = true ∧ b = true := by
  rw [(fixed_and_family a l b).1, (fixed_and_family a l b).2.1]
  cases a <;> cases l <;> cases b <;> decide

end ThirdAssemblyRecovery.Landing
