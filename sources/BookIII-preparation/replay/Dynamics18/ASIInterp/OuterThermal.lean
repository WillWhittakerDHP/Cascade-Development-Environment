import ASIMath.OuterCoupling
import ASIInterp.FormedThermal

/-!
# ASIInterp.OuterThermal — the thermal admission whole under an outer interval gate

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-04 interpreted consumer of `ASIMath.OuterCoupling`; its MathDev-04 frozen-candidate review (report in the MathDev-04 return)
is preserved in custody.  Verification and review scope of this version: the MathDev-05 account.  Real numbers via
Mathlib (pinned), through `ASIInterp.ThermalR`.  Quasi-static; the premises are those of `ThermalR`;
no actual-house warrant is claimed.

An outer context that permits the thermal whole to persist for a positive duration only in the
organization that includes the admitted parallel path (`P β := β.1 = true`) is a bearer gate.  The
bearer remains a continuation-sufficient interface of the gated whole (`thermal_gated_contSufficient`),
by the same two premises as for the ungated whole (rest is permitted for the rate-bounded law, and
admission transfers along the bearer).  Consequence for the inherited behaviour.  Organization `false` (no parallel path) is the pre-admission
regime; the gate forbids every positive-length segment there, so under the gate a run from the
pre-admission family reaches the admitted organization only by admission at the start of the run.  The
inherited nonconstant pre-admission segment and a later admission instant do not occur in the gated
dynamics (reviewer probe: `seg1 0 ⇝ seg1 2` is not a gated run).  The instance therefore type-checks and
exercises the generic theorem on the real thermal whole; it does not challenge the interfaces with the
inherited pre-admission behaviour, and a gate that bounds rather than forbids pre-admission duration
is not constructed.  The gate reads only the bearer; a constraint on the interface
temperature or hot end inside the interval is not covered here and, in general, need not preserve sufficiency
(`ASIMath.restrict_not_contSufficient` is the generic adverse case).  Value-reading contexts that keep the
inherited pre-admission behaviour are in `ASIInterp.ThermalContext` (`thermal_run_ctx`, `thermal_interior_bite`,
`thermal_le_contSufficient`, `thermal_lower_not_bearer`); the bearing counterpart, including the bearing
bearer interface, is in `ASIInterp.BearingSolve` and `ASIInterp.BearingContext`.
-/

set_option autoImplicit false

namespace ASIInterp.ThermalR

open ASIMath ASIMath.Move

noncomputable section

/-- The outer gate: positive-duration persistence only in the organization with the admitted path. -/
def admittedGate : (Σ G : spec.whole.O, Asg spec.whole.St (spec.whole.mem G)) → Prop :=
  fun β => β.1 = true

/-- **The bearer is continuation-sufficient for the thermal whole gated by `admittedGate`.** -/
theorem thermal_gated_contSufficient :
    ContSufficient (thDyn.restrict (bearerGate admittedGate) (fun a x _ => bearerGate_unit _ a x))
      OPres.bearer :=
  orgDyn_gate_contSufficient_bearer (spec.attachAllowed ini)
    (RBoundLaw (fun p : OPres spec.whole => p.σ) (2 : ℝ)) (fun a p _ => rbound_unit _ _ a p)
    th_rest thermal_xfer admittedGate

end

end ASIInterp.ThermalR
