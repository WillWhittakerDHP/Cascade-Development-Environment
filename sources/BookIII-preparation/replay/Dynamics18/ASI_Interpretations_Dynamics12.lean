import ASI_Dynamics12
import ASIDyn.Dynamics12.Interp.FurnaceModel
import ASIDyn.Dynamics12.Interp.FurnaceWitness
import ASIDyn.Dynamics12.Interp.FurnaceRecord
import ASIDyn.Dynamics12.Interp.FurnaceSamples
import ASIDyn.Dynamics12.Interp.FurnaceAttainable

/-!
# ASI_Interpretations_Dynamics12 — private interpretation root of the Dynamics12 candidate

STATUS: Candidate (not accepted, not promoted).  Interpretations depend on the generic mathematics
(`ASIDyn.Dynamics12.Math.ActualHistory`, Dynamics07 `ConstSegments` and `Exact`), never the reverse.

Import route: `FurnaceModel` → `FurnaceWitness` → `FurnaceRecord` → `FurnaceSamples`;
`FurnaceRecord` → `FurnaceAttainable`.
-/
