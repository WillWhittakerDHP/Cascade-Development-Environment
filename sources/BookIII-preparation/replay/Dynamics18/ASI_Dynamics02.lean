import ASIDyn.Dynamics02.Math.Word
import ASIDyn.Dynamics02.Math.Refine
import ASIDyn.Dynamics02.Math.Common
import ASIDyn.Dynamics02.Math.Assemble
import ASIDyn.Dynamics02.Math.Partition
import ASIDyn.Dynamics02.Math.Adverse

/-!
# ASI_Dynamics02 — private root of the Dynamics02 candidate (common time subdivision)

STATUS: Private candidate entry module (Dynamics02; not accepted, not promoted; Cascade unchanged).
Generic mathematics only.  Interpretations are in `ASI_Interpretations_Dynamics02`.
Leaves are the modules `ASIDyn.Dynamics02.Math.*` (namespace `ASIMath.Dynamics.TimeSubdivision`).

Route: `Word` (segment words, named witnesses, one carrier) → `Refine` (subdivision: restriction,
rejoining, fitting, junction interface) → `Common` (common subdivision of two cut lists) → `Assemble`
(derived alignment, connector premise, joint history, converse) → `Partition` (the earlier one-partition
special case, recovered) and `Adverse` (what cuts do not certify).
-/
