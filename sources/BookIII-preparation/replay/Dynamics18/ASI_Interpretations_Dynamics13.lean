import ASI_Dynamics13
import ASIDyn.Dynamics13.Interp.Furnace
import ASIDyn.Dynamics13.Interp.Basin
import ASIDyn.Dynamics13.Interp.Present
import ASIDyn.Dynamics13.Interp.Event
import ASIDyn.Dynamics13.Interp.Interval
import ASIDyn.Dynamics13.Interp.Guard

/-!
# ASI_Interpretations_Dynamics13 — private interpretation root of the Dynamics13 candidate

STATUS: Candidate (not accepted, not promoted).  The six cases depend on the generic mathematics of
`ASI_Dynamics13` and on inherited modules, never the reverse: `Guard` on the Dynamics01 and Dynamics07 thermal
interpretations, `Interval` on the inherited `ASIMath.TimedInput.Joint`, and `Furnace`, `Basin`, `Event` on the
inherited `ASIMath.Context` and `ASIMath.RealRate`.
-/
