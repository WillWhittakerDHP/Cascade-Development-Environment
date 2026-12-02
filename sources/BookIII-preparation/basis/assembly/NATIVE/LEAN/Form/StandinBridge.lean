import Form.Demo
import Cascade.Examples.Standin

/-!
# Form.StandinBridge — the closed stand-in catalogue as an all-closed presentation

A worked bridge between settings: the closed catalogue of a stand-in input (`Cascade.Standin`) read as a
presentation whose boundaries are all claimed closed and whose anonymous slots are declared referents of unsettled
existence.  The two give the same determined answer within two connections and the same open answer within three;
dropping the closure claims opens the answer within two.  The catalogue's verdict is relative to its declared scope,
not an assertion about the unknown.
-/

namespace Form.Demo
open Form Form.Pres

/-! ## The closed catalogue of `Cascade.Standin` is the all-closed special case (scope, not ignorance) -/

-- `Cascade.Examples.Standin.p1` (breaker `0`, receptacle `1`, junction `2`, two anonymous slots, the direct
-- run and `2 → 1` excluded): determined `no` within 2 relative to its declared catalogue.
example : Cascade.Standin.ask Cascade.Examples.Standin.p1 Cascade.Examples.Standin.B Cascade.Examples.Standin.R 2 = .determined false := by decide

/-- The same catalogue as a presentation: the anonymous slots become declared referents of
unsettled existence (`3`, `4`), the catalogue's connections are the declared scope, every boundary
is claimed closed. -/
def Jclosed : Pres where
  refs := [0, 1, 2, 3, 4]
  parent := []
  openI := []
  closedB := [0, 1, 2, 3, 4]
  unsettled := [3, 4]
  known := [(0, 2)]
  possible := [(0, 2), (2, 3), (3, 1), (2, 4), (4, 1), (3, 4), (4, 3)]
  excluded := [(0, 1), (2, 1)]

/-- The closure claims on the panel and the receptacle dropped. -/
def Jopen : Pres := (Jclosed.openBnd 0).openBnd 1

example : Jclosed.ask [0] [1] 2 = .determined false := by decide
example : Cascade.Standin.ask Cascade.Examples.Standin.p1 Cascade.Examples.Standin.B Cascade.Examples.Standin.R 3 =
    .underdetermined Cascade.Examples.Standin.p1.hiN Cascade.Examples.Standin.p1.known := by decide
example : Jclosed.ask [0] [1] 3 = .underdetermined := by decide
example : Jopen.ask [0] [1] 2 = .underdetermined := by decide

end Form.Demo
