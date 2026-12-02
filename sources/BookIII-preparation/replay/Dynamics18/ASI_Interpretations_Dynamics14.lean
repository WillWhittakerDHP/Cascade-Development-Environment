import ASI_Dynamics14
import ASIDyn.Dynamics14.Interp.Basin
import ASIDyn.Dynamics14.Interp.Furnace

/-!
# ASI_Interpretations_Dynamics14 — private interpretation root of the Dynamics14 candidate

STATUS: Candidate (not accepted, not promoted).  The two cases depend on the generic mathematics of
`ASI_Dynamics14` and on provisional overlays, never the reverse.  `Basin` uses the declared basin of
`ASIDyn.Dynamics13.Interp.Basin`.  `Furnace` takes its model, presents and steps from
`ASIDyn.Dynamics12.Interp.FurnaceModel` and `ASIDyn.Dynamics12.Interp.FurnaceWitness`, and uses
`ASIDyn.Dynamics13.Interp.Furnace` for one control statement.
-/
