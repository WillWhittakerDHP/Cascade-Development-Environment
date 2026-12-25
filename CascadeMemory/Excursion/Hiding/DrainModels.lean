import CascadeMemory.Excursion.Hiding.RouteIsolation
import CascadeMemory.Inspection.HiddenConditions.SealAndCheckValve

/-!
# Two models of one drain

The drain graph of `Excursion/Hiding/RouteIsolation.lean` has four Boolean coordinates.  The model of
`Inspection/HiddenConditions/SealAndCheckValve.lean` also has a trap depth, a sewer that is charged or quiet, laws
for the test and the odor, and a vent that can be blocked.  Where the vent ends outdoors the two criteria agree;
where it ends indoors the graph never isolates, and the other model isolates exactly when it would outdoors and the
vent is blocked (`isolates_iff_graph`).
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.DrainModels

open RouteIsolation Inspection.HiddenConditions
open SealAndCheckValve (Inside orgIn orgOut)

/-- What the graph keeps of an interior: whether the trap is wet, not how deep; the sewer's charge and the vent's
state are dropped.  `out` says where the vent ends, which the other model puts in its list of routes. -/
def toCfg (x : Inside) (out : Bool) : Cfg :=
  (SealAndCheckValve.trapSealed x, x.check == .closes, x.plug == .seated, out)

theorem isolates_iff_graph (x : Inside) :
    (SealAndCheckValve.isolates orgOut x = true ↔ Isolates (toCfg x true)) ∧
      (SealAndCheckValve.isolates orgIn x = true ↔ Isolates (toCfg x true) ∧ x.vent = .blocked) ∧
      ¬ Isolates (toCfg x «false») := by
  simp only [isolates_iff]
  revert x; decide

end Cascade.Excursion.Hiding.DrainModels
