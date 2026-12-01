import Form.Check
import Form.Ops

/-!
# Form.LicensingCases — two countermodels separating licensing rules, and the closure matrix of
`Form.Pres.lic`

Two finite presentations separate the licensing rule `Form.Pres.lic` from a coarser rule
`licDescending`, in which declarations and openness license by descent.  Each is kernel-checked
(`decide`) against both rules:

* against `licDescending`, which they **refute** as a reading of closure and evidence: under it an
  observation grants permission (D1), and an open whole licenses a connection across the closed
  boundaries of its parts (D2); and
* against `Form.Pres.lic` and the evidence operation `observePresent`, under which neither
  happens.

The closure matrix then fixes the meaning of the closure field case by case:
parent-open/part-closed, parent-closed/part-open, a direct exclusion, and justified exceptions
(including what a whole-level declaration does *not* authorize).
-/

namespace Form.LicensingCases
open Form Form.Pres

/-- The **descending** licensing rule, stated only to exhibit its refutation: a known or possible
referent-level connection licenses every leaf pair beneath it, an open common ancestor licenses
every internal connection, and open boundaries license the rest. -/
def licDescending (P : Pres) (oa oc : Option Nat) : Bool :=
  let decl := (P.known ++ P.possible).any (fun e => decide (e.1 ∈ P.upsO oa) && decide (e.2 ∈ P.upsO oc))
  let inner := P.openI.any (fun w => decide (w ∈ P.upsO oa) && decide (w ∈ P.upsO oc))
  let side := fun (o : Option Nat) => o.isNone || (P.upsO o).all (fun x => !decide (x ∈ P.closedB))
  !P.excl oa oc && (decl || inner || (side oa && side oc))

/-! ## D1 — an observation does not silently grant permission

Whole `2` (closed interior) has point parts `3` (open boundary) and `4` (closed boundary); `5` is
closed; `4 → 5` is known and declared.  Observing "1 connects to 2" is already realizable by
`1 → 3`. -/

def D1 : Pres where
  refs := [1, 2, 3, 4, 5]
  parent := [(3, 2), (4, 2)]
  openI := []
  closedB := [4, 5]
  unsettled := []
  known := [(4, 5)]
  possible := [(4, 5)]
  excluded := []

/-- `D1` as `licDescending` reads it: under `licDescending` a known connection licenses itself, so the declaration
of `4 → 5` is dropped. -/
def D1descending : Pres := { D1 with possible := [] }

-- `licDescending`: observing `1 → 2` licenses `1 → 4` across 4's closed boundary, which was unlicensed
-- before the observation (the countermodel)
example : licDescending D1descending (some 1) (some 4) = false := by decide
example : licDescending (D1descending.observePresent (1, 2)) (some 1) (some 4) = true := by decide

-- `lic`: the observation grants nothing
example : D1.lic (some 1) (some 4) = false := by decide
example : (D1.observePresent (1, 2)).lic (some 1) (some 4) = false := by decide

/-- A completion realizing the observation inside the declared scope of `D1`. -/
def G13 : Comp := ⟨[1, 3, 4, 5], fun a => if a ∈ [1, 3, 4, 5] then some a else none, [(1, 3), (4, 5)]⟩
/-- A completion using `1 → 4`, which `licDescending` licenses after the observation; under `lic` it is
admitted neither before nor after. -/
def G14 : Comp := ⟨[1, 3, 4, 5], fun a => if a ∈ [1, 3, 4, 5] then some a else none, [(1, 4), (4, 5)]⟩

example : D1.completesB G13 = true ∧ (D1.observePresent (1, 2)).completesB G13 = true := by decide
example : D1.completesB G14 = false ∧ (D1.observePresent (1, 2)).completesB G14 = false := by decide

-- the determined answer survives the observation (admitting `G14`, whose route `1 → 4 → 5` has
-- length 2, would make it underdetermined)
example : D1.ask [1] [5] 2 = .determined false := by decide
example : (D1.observePresent (1, 2)).ask [1] [5] 2 = .determined false := by decide

-- an observation outside the declared scope is reported, never silently accommodated …
example : (D1.observePresent (1, 4)).ask [1] [5] 2 = .noAdmissible := by decide
-- … and enlarging the scope is a separate, explicit operation (`declarePossible_sup`)
example : ((D1.declarePossible (1, 4)).observePresent (1, 4)).ask [1] [5] 2 = .determined true := by
  decide

/-! ## D2 — an open whole does not bypass its closed parts -/

/-- Open whole `1`, closed point parts `10`, `11`, nothing declared. -/
def D2 : Pres where
  refs := [1, 10, 11]
  parent := [(10, 1), (11, 1)]
  openI := [1]
  closedB := [10, 11]
  unsettled := []
  known := []
  possible := []
  excluded := []

def G1011 : Comp := ⟨[10, 11], fun a => if a ∈ [10, 11] then some a else none, [(10, 11)]⟩

-- `licDescending`: the open ancestor licenses a connection crossing both closed part boundaries
example : licDescending D2 (some 10) (some 11) = true := by decide
-- `lic`: it does not
example : D2.lic (some 10) (some 11) = false := by decide
example : D2.completesB G1011 = false := by decide
example : D2.ask [10] [11] 3 = .determined false := by decide

/-! ## The closure matrix -/

-- parent-open / part-closed: an undeclared remainder leaf of the open whole may connect to the
-- exterior and to an open-boundary part; never into a closed part
example : D2.lic (some 1) none = true := by decide
example : D2.lic (some 1) (some 11) = false := by decide

/-- Parent-closed / part-open: whole `1` claims a closed boundary; its parts do not. -/
def M2 : Pres := { D2 with closedB := [1] }

-- connections between the parts do not cross the whole's boundary
example : M2.lic (some 10) (some 11) = true := by decide
-- connections from a part to the exterior do
example : M2.lic (some 10) none = false := by decide
example : M2.ask [10] [11] 1 = .underdetermined := by decide

/-- A direct exclusion between two open-boundary parts. -/
def M3 : Pres := { D2 with closedB := [], excluded := [(10, 11)] }

example : M3.lic (some 10) (some 11) = false := by decide
example : M3.lic (some 11) (some 10) = true := by decide
-- the exclusion concerns the direct connection only: a route through the remainder stays possible
example : M3.ask [10] [11] 1 = .determined false := by decide
example : M3.ask [10] [11] 2 = .underdetermined := by decide

/-- A justified exception: the crossing `10 → 11` is declared. -/
def M4 : Pres := D2.declarePossible (10, 11)

example : M4.lic (some 10) (some 11) = true := by decide
example : M4.ask [10] [11] 1 = .underdetermined := by decide

/-- A whole-level declaration `1 → 11` authorizes crossing 11's boundary from the whole's
remainder, **not** from the closed part `10` (it does not separate 10). -/
def M5 : Pres := D2.declarePossible (1, 11)

example : M5.lic (some 1) (some 11) = true := by decide
example : M5.lic (some 10) (some 11) = false := by decide

/-! ## Observation laws are exact for permissions obtained through openness

`observePresent_iff` holds without any premise on how the observed connection was permitted.
Here the observed connection is permitted only through open boundaries (no declaration). -/

def O1 : Pres where
  refs := [1, 2]
  parent := []
  openI := [1, 2]
  closedB := []
  unsettled := []
  known := []
  possible := []
  excluded := []

def G12 : Comp := ⟨[1, 2], fun a => if a ∈ [1, 2] then some a else none, [(1, 2)]⟩
def G21 : Comp := ⟨[1, 2], fun a => if a ∈ [1, 2] then some a else none, [(2, 1)]⟩

example : O1.completesB G12 = true ∧ (O1.observePresent (1, 2)).completesB G12 = true := by decide
example : O1.completesB G21 = true ∧ (O1.observePresent (1, 2)).completesB G21 = false := by decide
example : O1.ask [1] [2] 1 = .underdetermined ∧ (O1.observePresent (1, 2)).ask [1] [2] 1 = .determined true := by
  decide

/-! ## Uncovered evidence is named, not only refused

A connection known at a closed whole whose declared parts are all closed points cannot be
realized: no part's boundary crossing is authorized.  The outcome is `noAdmissible`; the
diagnostic names the connection.  Whether the cause is scope or contradiction is then read off the
named connection (a contradiction is a named connection that is also excluded). -/

def WK : Pres where
  refs := [1, 2, 10, 11]
  parent := [(10, 1), (11, 1)]
  openI := []
  closedB := [1, 2, 10, 11]
  unsettled := []
  known := [(2, 1)]
  possible := [(2, 1)]
  excluded := []

example : WK.knownOK = false ∧ WK.unrealizedKnown = [(2, 1)] := by decide
example : WK.ask [2] [1] 1 = .noAdmissible := by decide
-- self-contradictory evidence: the named connection is also excluded
example : ({ O1 with known := [(1, 2)], excluded := [(1, 2)] } : Pres).unrealizedKnown = [(1, 2)] := by
  decide

end Form.LicensingCases
