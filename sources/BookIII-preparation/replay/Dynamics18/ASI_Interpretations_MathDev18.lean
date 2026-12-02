import ASI_MathDev18
import ASI_Interpretations_MathDev17
import ASIInterp.ResponseBoundaryThermal
import ASIInterp.ResponseBoundaryBearing
import ASIInterp.ResponseBoundaryThermalJoint
import ASIInterp.ResponseBoundaryBearingJoint

/-!
# ASI_Interpretations_MathDev18 — private MathDev18 root (interpretations)

Candidate, not accepted.  The response interface in both inherited interpretations, on the MathDev17 adapters and
logs (imported unchanged):

* `ResponseBoundaryThermal` — summary `(g₀, Σg, Σ gT)` derived from the conduction balance; genuine post-admission
  loss; normalized response curve insufficient for admission; present-only boundary fails.
* `ResponseBoundaryBearing` — summary = pooled contact law on nonnegative settlement; genuine post-admission loss;
  present-only boundary fails.
* `ResponseBoundaryThermalJoint`, `ResponseBoundaryBearingJoint` — response-read joint histories through admission
  with the heater/supply, full-history C-join replacement and genuine post-admission substitution.

Quasi-static qualifications of the inherited interpretations are retained.  Central integration deferred.
-/
