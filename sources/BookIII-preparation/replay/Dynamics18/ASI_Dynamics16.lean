import ASIDyn.Dynamics16.Math.Duration
import ASIDyn.Dynamics16.Math.HistDuration

/-!
# ASI_Dynamics16 — elapsed time in a condition (mathematics root)

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Private Dynamics16 target.  Writer: the Dynamics16 Steward, for both leaves and both roots.

* `ASIDyn.Dynamics16.Math.Duration`: `Dur S s e d`, the interval-sum duration of a set of real times in a window,
  with uniqueness, cut, monotonicity, finite modification, additivity and the inner bound `AtLeast`.
* `ASIDyn.Dynamics16.Math.HistDuration`: time spent in a condition along a Dynamics13 actual history; any-side and
  all-side readings; concatenation, refinement; constant-segment and exact-log accumulation; reduced monitor;
  recovery from the Dynamics14 retained at-time readings.

Built on the accepted V3Migration01 base and the Dynamics12–14 overlays at their qualified retention.
Downstream interpretation pointers (not imports): `ASIDyn.Dynamics16.Interp.Furnace`,
`ASIDyn.Dynamics16.Interp.Basin`.
-/
