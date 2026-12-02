import ASIDyn.Dynamics07.Math.Record
import ASIDyn.Dynamics07.Math.OneEvent
import ASIDyn.Dynamics07.Math.Exact
import ASIDyn.Dynamics07.Math.ConstSegments
import ASIDyn.Dynamics07.Math.FeasibilityGap
import ASIDyn.Dynamics07.Math.GuardRecord

/-!
# ASI_Dynamics07 — private generic root of the Dynamics07 candidate

STATUS: Candidate (not accepted, not promoted; Cascade unchanged; the shared roots `ASI_Math` and
`ASI_Interpretations` and the Dynamics01 roots are untouched and do not import these leaves).

Import route (acyclic): Dynamics01 `ASIDyn.Dynamics01.Math.Labelled` → `ASIDyn.Dynamics07.Math.Record` →
`ASIDyn.Dynamics07.Math.OneEvent` → `ASIDyn.Dynamics07.Math.Exact`; `OneEvent` →
`ASIDyn.Dynamics07.Math.FeasibilityGap`;
inherited `ASIMath.Trace` → `ASIDyn.Dynamics07.Math.ConstSegments`; `OneEvent` + `ConstSegments` + Dynamics01
`SuppliedGuard` → `ASIDyn.Dynamics07.Math.GuardRecord`.

Downstream interpretation pointer (not an import): `ASIDyn.Dynamics07.Interp.ThermalRecord`, collected by
`ASI_Interpretations_Dynamics07`.
-/
