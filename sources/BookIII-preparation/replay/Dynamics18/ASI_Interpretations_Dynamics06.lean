import ASI_Dynamics06
import ASIDyn.Dynamics06.Interp.ThermalTwoEvent
import ASIDyn.Dynamics06.Interp.ThermalVisible
import ASIDyn.Dynamics06.Interp.ThermalBlocked

/-!
# ASI_Interpretations_Dynamics06 — interpretations root of the Dynamics06 private candidate

STATUS: Private candidate of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).

* `ASIDyn.Dynamics06.Interp.ThermalTwoEvent` — the thermal junction pair of Dynamics01/03: differently cut
  component presentations around a re-split and a shared `addCold 1` at one instant; both orders through
  the same outer and junction presents and different intermediates; recut; replay from a distinct start.
* `ASIDyn.Dynamics06.Interp.ThermalVisible` — a key-visible widening against the shared `addCold 1`: both orders
  assembled from the component laws at named intermediates.
* `ASIDyn.Dynamics06.Interp.ThermalBlocked` — the Dynamics03 widening obstruction inside an assembled
  history: the lawful order, and no recut enabling the shared-first order at the actual junction.
-/
