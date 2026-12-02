import ASI_Dynamics04
import ASIDyn.Dynamics04.Interp.ThermalEvent
import ASIDyn.Dynamics04.Interp.HiddenGuard

/-!
# ASI_Interpretations_Dynamics04 — interpretations root of the Dynamics04 private candidate

STATUS: Private candidate of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Namespace `ASIInterp.Dynamics.EventAssembly.Thermal`.

* `ASIDyn.Dynamics04.Interp.ThermalEvent` — the Dynamics01 thermal shared event with differently cut
  component histories on each side: assembly from the component laws, recovery of the originals, replay
  from the distinct same-key start, a further cut keeping the replay's junction.
* `ASIDyn.Dynamics04.Interp.HiddenGuard` — the adverse instance: at a key that hides the passive range,
  compatible blocks and matching readings do not supply the typed event at the actual junction.
-/
