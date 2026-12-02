import ASIDyn.Dynamics14.Math.Bridge
import ASIDyn.Dynamics14.Math.Sides
import ASIDyn.Dynamics14.Math.Instants
import ASIDyn.Dynamics14.Math.Supplied
import ASIDyn.Dynamics14.Math.Observe

/-!
# ASI_Dynamics14 — private generic root of the Dynamics14 candidate

STATUS: Candidate (not accepted, not promoted; Cascade unchanged; the shared roots `ASI_Math` and
`ASI_Interpretations` and the Dynamics01, Dynamics07, Dynamics12 and Dynamics13 roots are untouched and do not
import these leaves).  Dynamics12 and Dynamics13 are used as provisional experimental overlays; using them here
does not settle their dispositions.

Import route (acyclic): Dynamics12 `ASIDyn.Dynamics12.Math.Readings` + Dynamics13 `ASIDyn.Dynamics13.Math.History`
→ `ASIDyn.Dynamics14.Math.Bridge` → `Sides` → `Instants`; `Sides` (+ Dynamics12
`ASIDyn.Dynamics12.Math.ActualHistory`) → `Supplied`; `Supplied` + `Instants` → `Observe`.

Module owners (one writer, the Dynamics14 Steward): `Bridge` (actual history to retained word; occupancy),
`Sides` (operation occurrences with both presents; first and last value), `Instants` (where several presents
share a timestamp and where they cannot), `Supplied` (supplied word to actual history; the range condition;
attainable sets), `Observe` (windows, channels, selectors; recovery from the retained record; retained readings
against retained record; findings on the image family; log premises; invariant to finding).

Downstream interpretation pointers (not imports): `ASIDyn.Dynamics14.Interp.Basin`,
`ASIDyn.Dynamics14.Interp.Furnace`, collected by `ASI_Interpretations_Dynamics14`.
-/
