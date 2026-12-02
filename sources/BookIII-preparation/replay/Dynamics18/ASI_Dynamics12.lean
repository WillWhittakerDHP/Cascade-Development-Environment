import ASIDyn.Dynamics12.Math.Readings
import ASIDyn.Dynamics12.Math.ActualHistory

/-!
# ASI_Dynamics12 — private generic root of the Dynamics12 candidate

STATUS: Candidate (not accepted, not promoted; Cascade unchanged; the shared roots `ASI_Math` and
`ASI_Interpretations` and the Dynamics01 and Dynamics07 roots are untouched and do not import these leaves).

Import route (acyclic): Dynamics01 `ASIDyn.Dynamics01.Math.Labelled` → `ASIDyn.Dynamics12.Math.Readings`;
Dynamics07 `ASIDyn.Dynamics07.Math.Record` + `Readings` → `ASIDyn.Dynamics12.Math.ActualHistory`.

Downstream interpretation pointers (not imports): `ASIDyn.Dynamics12.Interp.FurnaceModel`, `FurnaceWitness`,
`FurnaceRecord`, `FurnaceSamples`, `FurnaceAttainable`, collected by `ASI_Interpretations_Dynamics12`.
-/
