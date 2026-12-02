import ASIDyn.Dynamics01.Math.Labelled
import ASIDyn.Dynamics01.Math.SharedEvent
import ASIDyn.Dynamics01.Math.OrganizedPassive
import ASIDyn.Dynamics01.Math.SuppliedGuard

/-!
# ASI_Dynamics01 — private generic root of the Dynamics01 candidate

STATUS: Candidate (not accepted, not promoted; Cascade unchanged; the shared roots `ASI_Math` and
`ASI_Interpretations` are untouched and do not import these leaves).

Import route (acyclic): accepted `ASIMath.Realization` → `ASIDyn.Dynamics01.Math.Labelled`; accepted
`ASIMath.TimedInput.Joint` + `Labelled` → `ASIDyn.Dynamics01.Math.SharedEvent`; accepted `ASIMath.Organized` +
`SharedEvent` → `ASIDyn.Dynamics01.Math.OrganizedPassive`; `SharedEvent` → `ASIDyn.Dynamics01.Math.SuppliedGuard`.

Downstream interpretation pointer (not an import): `ASIDyn.Dynamics01.Interp.ThermalJunction`,
`ASIDyn.Dynamics01.Interp.ThermalWitness`, `ASIDyn.Dynamics01.Interp.ThermalScope`, collected by `ASI_Interpretations_Dynamics01`.
-/
