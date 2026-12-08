import Cascade.Examples.SuppliedLanding

/-!
# A witness, inside release 1.0.1, against one sentence of the `SuppliedLanding` module header

The header says the listed-organizations setting "has the same verdict for every selection of
premises …, and so does the polar setting at the base organization (`polar_landing`)".
`polar_landing` is stated only at `Premises.full`.  The polar input `inputOrg P baseOrg` does not
read the three law premises (`perspA`, `lawA`, `perspB`): those restrict the declared family of
suppliers, not the input.  So deleting a law leaves the polar verdict at *determined yes* while the
family's verdict becomes open (`drop_perspA`).
-/

namespace Research.A004.SuppliedLandingHeader
open Cascade Cascade.Examples.SuppliedLanding

/-- The polar setting at the base organization ignores the law premise `perspA`. -/
theorem inputOrg_ignores_perspA :
    inputOrg { Premises.full with perspA := false } baseOrg = inputOrg Premises.full baseOrg := rfl

/-- **Witness**: with `perspA` deleted, the polar verdict at the base organization is still
*determined yes*, while the landing over the family is open. -/
theorem polar_vs_family_perspA :
    semanticAnswer (inputOrg { Premises.full with perspA := false } baseOrg) qLand =
        .determined .yes ∧
      LandingOpen { Premises.full with perspA := false } :=
  ⟨by rw [inputOrg_ignores_perspA]; exact polar_landing, drop_perspA⟩

end Research.A004.SuppliedLandingHeader
