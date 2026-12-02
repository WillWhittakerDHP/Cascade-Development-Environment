import Form.Demo
import Form.Check

/-!
# Form.Oracle — complete reference structures as independent test oracles

Hand-built complete structures are checked against the **partial** presentations of `Form.Demo`
with the executable checker of `Form.Check` (`completesB_iff`, `ansB_iff`) — they are test
references, never inputs to `ask`: the procedure receives only the presentation.  Agreement is a
kernel-checked fact about each oracle.
-/

namespace Form.Oracle
open Form Form.Pres Form.Demo

/-- Furnace atomic: one leaf `100`. -/
def Gatomic : Comp := ⟨[2, 3, 4, 5, 100], fun a => if a ∈ [2, 3, 4, 5] then some a else
  if a = 100 then some 1 else none, [(2, 100), (100, 3)]⟩
/-- Furnace with two internal leaves and no internal passage. -/
def Gsplit : Comp := ⟨[2, 3, 4, 5, 100, 101], fun a => if a ∈ [2, 3, 4, 5] then some a else
  if a = 100 ∨ a = 101 then some 1 else none, [(2, 100), (101, 3)]⟩
/-- Furnace with a passage of length 1 inside and an undeclared exterior member `500`. -/
def Gpass : Comp := ⟨[2, 3, 4, 5, 100, 101, 500], fun a => if a ∈ [2, 3, 4, 5] then some a else
  if a = 100 ∨ a = 101 then some 1 else none, [(2, 100), (100, 101), (101, 3)]⟩

-- all three are complete situations admitted by the partial presentation `P0`
example : P0.completesB Gatomic = true ∧ P0.completesB Gsplit = true ∧ P0.completesB Gpass = true := by
  decide
-- … and they answer differently: the reported underdetermination is realized by independent oracles
example : P0.ansB Gatomic [2] [3] 2 = true ∧ P0.ansB Gsplit [2] [3] 2 = false ∧
    P0.ansB Gpass [2] [3] 2 = false ∧ P0.ansB Gpass [2] [3] 3 = true := by decide
-- the point reading `P0pt` rejects `Gatomic` and `Gsplit`: a point's single leaf must be the
-- referent itself (leaf `1`), and these structures name the furnace's leaves `100`, `101`
example : P0pt.completesB Gatomic = false ∧ P0pt.completesB Gsplit = false := by decide
/-- The atomic reference structure renamed so that the furnace's single leaf is `1`: the point reading admits
it, and it answers yes. -/
def GatomicPt : Comp := ⟨[1, 2, 3, 4, 5], fun a => if a ∈ [1, 2, 3, 4, 5] then some a else none,
  [(2, 1), (1, 3)]⟩
example : P0pt.completesB GatomicPt = true ∧ P0pt.ansB GatomicPt [2] [3] 2 = true := by decide
example : P0.completesB GatomicPt = true := by decide
-- an undeclared exterior member `500` is admitted while unconnected; a connection from the
-- furnace to it crosses the furnace's closed boundary without authorization, and is admitted only
-- once the boundary is opened (a scope revision)
def GextConn : Comp := { Gpass with E := Gpass.E ++ [(101, 500)] }
example : P0.completesB GextConn = false := by decide
example : (P0.openBnd 1).completesB GextConn = true := by decide

end Form.Oracle
