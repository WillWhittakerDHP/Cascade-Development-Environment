import ASIDyn.Dynamics06.Math.TwoEventWord
import ASIDyn.Dynamics06.Math.Assemble
import ASIDyn.Dynamics06.Math.Exchange
import ASIDyn.Dynamics06.Math.Replay

/-!
# ASI_Dynamics06 — mathematics root of the Dynamics06 private candidate

STATUS: Private candidate of the isolated ASI extension (not accepted, not promoted; Cascade unchanged; the
accepted roots `ASI_Math` and `ASI_Interpretations` are untouched and do not import these leaves).

Two independently cut component blocks before and after one scheduled instant that carries two ordered
zero-span events: one shared operation of a one-way pair and one passive-side edit.

* `ASIDyn.Dynamics06.Math.TwoEventWord` — the labelled word of two blocks and two ordered events; the
  five named presents (`Ev2Join`); time chain and stamps; recut; word-level exchange; replay.
* `ASIDyn.Dynamics06.Math.Assemble` — assembly and inverse projection for four component words; the two
  fixed orders on a mixed pair; routes at a named intermediate from the constituent laws.
* `ASIDyn.Dynamics06.Math.Exchange` — exchange under Dynamics03's exact premises; exchange and recutting;
  the blocked order.
* `ASIDyn.Dynamics06.Math.Replay` — chosen-start replay with its own intermediate.

Downstream interpretation pointer (not an import): `ASIDyn.Dynamics06.Interp.ThermalTwoEvent`,
`ASIDyn.Dynamics06.Interp.ThermalVisible`, `ASIDyn.Dynamics06.Interp.ThermalBlocked`, collected by `ASI_Interpretations_Dynamics06`.
-/
