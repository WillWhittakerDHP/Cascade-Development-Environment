import ASIDyn.Dynamics04.Math.EventWord
import ASIDyn.Dynamics04.Math.Recut
import ASIDyn.Dynamics04.Math.Assemble
import ASIDyn.Dynamics04.Math.Replay

/-!
# ASI_Dynamics04 — mathematics root of the Dynamics04 private candidate

STATUS: Private candidate of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Assembly of independently cut component histories around one Dynamics01 shared operation, on Dynamics02's
common subdivisions.  Namespace `ASIMath.Dynamics.EventAssembly`.

* `ASIDyn.Dynamics04.Math.EventWord` — the labelled word of two blocks and one event; `EvJoin`, `EvCarry`.
* `ASIDyn.Dynamics04.Math.Recut` — recutting either block at fixed presents; replay from a chosen start.
* `ASIDyn.Dynamics04.Math.Assemble` — four component words, two derived common subdivisions, one typed
  event: assembly, inverse projection, named-witness route, the component-law corollary.
* `ASIDyn.Dynamics04.Math.Replay` — recut and replay of the assembled history with the originals recovered.

Downstream (pointer only, no import): `ASI_Interpretations_Dynamics04`.
-/
