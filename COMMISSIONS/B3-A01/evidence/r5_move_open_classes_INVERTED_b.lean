/-
Probe r5_move_open_classes — Book II §3.3 "What a classification asserts" (II:284-289), post-r4 wording:
  "Such a record is supplied faithfully in one of two ways: by moving the classes it leaves open for
   a bearer into a perspective of their own, in which the bearer then has no class and the marker
   reports it; ... Within one classification, a class a record leaves open for a bearer is read as a
   class the bearer is not in."

Record (one perspective, venting, with non-exclusive classes C0 atmospheric, C1 power-vented, C2 sealed):
  bearer 20: not in C0 (decided); C1 and C2 open.
  bearer 21: not in C0 (decided); in C1 (decided); C2 open.
Open memberships are encoded as `false` (the book's "read as a class the bearer is not in").

  S0 — as recorded, one perspective:            np = 1, ks = [0, 0, 0]; class blobs C0=2, C1=3, C2=4
  SM — bearer 20's open classes {C1, C2} moved
       into a perspective of their own (p1):    np = 2, ks = [0, 1, 1]; class blobs C0=3, C1=4, C2=5
  SR — one perspective per class (refinement):  np = 3, ks = [0, 1, 2]; class blobs C0=4, C1=5, C2=6

What the guards establish, if they pass:
  (a) SM, "is 20 sealed?": marker `unclassifiedAlong [(1, [20])]` — the remedy works for the bearer
      whose open classes were moved (the book's sentence, for that bearer: CONFIRMED).
  (b) SM, "is 21 sealed?": marker `listed`, verdict determined no — bearer 21's OPEN membership in C2
      sits in a moved perspective where 21 has a decided class (C1), so it is read as "not in" with no
      flag.  Applying the sentence "for a bearer" does not make the record faithful for the other bearers
      whose open classes overlap but differ; the condition r4 proposed ("in each new perspective the record,
      for each bearer, either decides every class or places it in none") is what is missing.
      The same marker results if the move is done for 21 first ({C2} alone) and then for 20 ({C1, C2}),
      since that ends in SM's layout (with an empty perspective).
  (c) SR, "is 21 sealed?": marker `unclassifiedAlong [(2, [21])]` — one perspective per class repairs (b).
  (d) SM, "is 20 atmospheric?": marker `unclassifiedAlong [(0, [20])]` — a DECIDED negative (20 not in C0)
      is flagged once C0 is alone in p0: conservative over-marking, the case r4's explicit "not" class
      addressed.  Not a false certification.
  (e) S0, "is 21 sealed?": `listed`, determined no — the situation N2 described, for reference.

CONFIRMS the concrete issue reported in TARGETED_READBACK.md (the remedy as worded is not faithful for
several bearers with overlapping, unequal open sets): guards (a), (b), (c) pass.
REFUTES it: guard (b) fails (marker for 21 in SM is not `listed`).
Guards (d), (e) are context; the verdict guards (`vs`) are secondary to the marker guards (`cellScope`),
which do not depend on the polar route answering.

Run: lake env lean <this file>
-/
import Cascade.AskScoped

open Cascade Cascade.Answer Organization.CellGen

namespace R5MoveOpen

def clsM : ℕ → ℕ → Bool
  | 1, b => b == 21     -- C1 power-vented: 21 decided in
  | _, _ => false       -- C0: nobody; C2: open for 20 and 21, encoded as not-in

def S0 : Spec := ⟨1, [0, 0, 0], [20, 21], clsM⟩
def SM : Spec := ⟨2, [0, 1, 1], [20, 21], clsM⟩
def SR : Spec := ⟨3, [0, 1, 2], [20, 21], clsM⟩

def Iw (S : Spec) (b : ℕ) : Input := ⟨1, [[some b]], S.org, [], [], [], []⟩
def inBlob (X : ℕ) : Question := ⟨.denotes (.d 0), .constituent X (.d 0)⟩

def vs (o : Out PolarRoute Verdict × CellScope) : Option (Verdict × CellScope) :=
  match o.1 with
  | .answered v _ => some (v, o.2)
  | .refused _ => none

def no : Verdict := .determined .no

-- (a)
#guard SM.cellScope (Iw SM 20) (inBlob 5) == .unclassifiedAlong [(1, [20])]
-- (b)
#guard SM.cellScope (Iw SM 21) (inBlob 5) != .listed  -- INVERTED CONTROL
#guard vs (askCellScoped SM (Iw SM 21) (inBlob 5)) == some (no, .listed)
-- (b') per-bearer moves in the other order: 21's {C2} to p1, then 20's {C1, C2} to p2 (p1 left empty)
def SM' : Spec := ⟨3, [0, 2, 2], [20, 21], clsM⟩
#guard SM'.cellScope (Iw SM' 21) (inBlob 6) == .listed
-- (c)
#guard SR.cellScope (Iw SR 21) (inBlob 6) == .unclassifiedAlong [(2, [21])]
-- (d)
#guard SM.cellScope (Iw SM 20) (inBlob 3) == .unclassifiedAlong [(0, [20])]
-- (e)
#guard S0.cellScope (Iw S0 21) (inBlob 4) == .listed

end R5MoveOpen
