import ASIDyn.Dynamics13.Math.Inquiry
import ASIDyn.Dynamics13.Math.Finite
import ASIDyn.Dynamics13.Math.History
import ASIDyn.Dynamics13.Math.Guide

/-!
# ASI_Dynamics13 — private generic root of the Dynamics13 candidate

STATUS: Candidate (not accepted, not promoted; Cascade unchanged; the shared roots `ASI_Math` and
`ASI_Interpretations` and the Dynamics01 and Dynamics07 roots are untouched and do not import these leaves).

Import route (acyclic): `Cascade` → `ASIDyn.Dynamics13.Math.Inquiry` → `ASIDyn.Dynamics13.Math.Finite`;
`Inquiry` + Dynamics07 `ASIDyn.Dynamics07.Math.Record` → `ASIDyn.Dynamics13.Math.History`;
`Finite` + `History` + inherited `ASIMath.Context` → `ASIDyn.Dynamics13.Math.Guide`.

`Guide` is a usage guide on two neutral toys; it is collected here because the commission places the usage example
with the common core.  It is the one module of this root that is not generic mathematics.

Downstream interpretation pointers (not imports): the six cases under `ASIDyn.Dynamics13.Interp`, collected by
`ASI_Interpretations_Dynamics13`.
-/
