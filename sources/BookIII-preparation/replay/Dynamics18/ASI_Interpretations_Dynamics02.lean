import ASI_Dynamics02
import ASIDyn.Dynamics02.Interp.Thermal
import ASIDyn.Dynamics02.Interp.HeldDatum

/-!
# ASI_Interpretations_Dynamics02 — private interpretation root of the Dynamics02 candidate

STATUS: Private candidate entry module (Dynamics02; not accepted, not promoted; Cascade unchanged).
Interpretations depend on the generic mathematics of `ASI_Dynamics02`; nothing generic imports them.
Leaves are the modules `ASIDyn.Dynamics02.Interp.*` (namespaces `ASIInterp.Dynamics.TimeSubdivision.*`).

* `ASIDyn.Dynamics02.Interp.Thermal` — positive witness: the accepted thermal joint suffix with the
  whole cut at `17/10` and `19/10` and the heater cut at `19/10` and `2` (cell-local profiles and witnesses).
* `ASIDyn.Dynamics02.Interp.HeldDatum` — adverse at a cut: an installed datum the reading hides.
* The adverse case inside a cell (identity against square) is generic and stays in
  `ASIDyn.Dynamics02.Math.Adverse`.
-/
