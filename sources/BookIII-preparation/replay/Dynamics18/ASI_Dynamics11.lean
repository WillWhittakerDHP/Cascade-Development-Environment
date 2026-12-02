import ASIDyn.Dynamics11.Math.Nest
import ASIDyn.Dynamics11.Math.History
import ASIDyn.Dynamics11.Math.Receiver
import ASIDyn.Dynamics11.Math.Idle

/-!
# ASI_Dynamics11 — private generic root of the Dynamics11 candidate

STATUS: Candidate (not accepted, not promoted; Cascade unchanged; the shared roots `ASI_Math` and
`ASI_Interpretations` and the Dynamics01 roots are untouched and do not import these leaves).

Import route (acyclic): accepted `ASIMath.TimedInput.Replace` + Dynamics01 `SharedEvent` →
`ASIDyn.Dynamics11.Math.Nest` → `ASIDyn.Dynamics11.Math.History` → `ASIDyn.Dynamics11.Math.Receiver`; accepted
`ASIMath.TimedInput.ContextRegroup` + `Receiver` → `ASIDyn.Dynamics11.Math.Idle`.

No Dynamics10 module is imported.

Downstream interpretation pointer (not an import): `ASIDyn.Dynamics11.Interp.IdealReceiver`,
`ASIDyn.Dynamics11.Interp.ThermalReceiver`, `ASIDyn.Dynamics11.Interp.ThermalHiddenRange`,
`ASIDyn.Dynamics11.Interp.ReceiverScope`, collected by `ASI_Interpretations_Dynamics11`.
-/
