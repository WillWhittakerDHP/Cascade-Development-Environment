import CascadeMemory.Organization.Rival.PossibleAnswers.SupplierLaws

/-!
# The polar verdict on the landing does not see the law premises

The polar input `inputOrg P baseOrg` does not read the three law premises (`perspA`, `lawA`, `perspB`): they restrict
the declared family of suppliers, not the input (`inputOrg_ignores_laws`, for all eight selections).  So deleting
`perspA` leaves the polar verdict at the base organization at *determined yes*, while the verdict over the family
becomes open (`polar_vs_family_perspA`).  The two agree with all
premises (`polar_landing`), but not for every selection of premises.
-/

namespace Cascade.Answer.Supplied.PolarLanding
open Cascade Cascade.Examples.SuppliedLanding Cascade.Organization.Rival.PossibleAnswers.SupplierLaws

theorem inputOrg_ignores_laws (a l b : Bool) :
    inputOrg (laws a l b) baseOrg = inputOrg Premises.full baseOrg := rfl

theorem polar_vs_family_perspA :
    semanticAnswer (inputOrg { Premises.full with perspA := false } baseOrg) qLand =
        .determined .yes ∧
      LandingOpen { Premises.full with perspA := false } :=
  ⟨(congrArg (semanticAnswer · qLand) (inputOrg_ignores_laws false true true)).trans polar_landing,
    drop_perspA⟩

end Cascade.Answer.Supplied.PolarLanding
