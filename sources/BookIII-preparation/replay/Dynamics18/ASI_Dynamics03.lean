import ASI_Dynamics01
import ASIDyn.Dynamics03.Math.Relabel
import ASIDyn.Dynamics03.Math.Mixed
import ASIDyn.Dynamics03.Math.PassiveEdit
import ASIDyn.Dynamics03.Math.Exchange

/-!
# ASI_Dynamics03 — private generic root of the Dynamics03 candidate

STATUS: Candidate (not accepted, not promoted; Cascade unchanged; the shared roots `ASI_Math` and
`ASI_Interpretations` are untouched and do not import these leaves).

Explicit dependency: the layout-corrected Dynamics01 generic root `ASI_Dynamics01`.

Import route (acyclic): `ASIDyn.Dynamics01.Math.Labelled` → `ASIDyn.Dynamics03.Math.Relabel`;
`ASIDyn.Dynamics01.Math.SharedEvent` + `Relabel` → `ASIDyn.Dynamics03.Math.Mixed`;
`ASIDyn.Dynamics01.Math.SharedEvent` → `ASIDyn.Dynamics03.Math.PassiveEdit`;
`Mixed` + `PassiveEdit` → `ASIDyn.Dynamics03.Math.Exchange`.

Downstream interpretation pointer (not an import): `ASIDyn.Dynamics03.Interp.ThermalMixed`,
`ASIDyn.Dynamics03.Interp.ThermalExchange`, `ASIDyn.Dynamics03.Interp.ThermalGuard`, collected by
`ASI_Interpretations_Dynamics03`.
-/
