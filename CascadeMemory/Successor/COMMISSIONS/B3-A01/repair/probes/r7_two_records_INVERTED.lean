/-
Probe r7_two_records — B3-A01 repair, commissioner's review of N-r1, C1.

Detached regression, not native.  It shows what the general split guarantees and what it does not:
  (1) Two records over one perspective {A, B} for one bearer — A decided no / B open, and A open / B decided no — both
      satisfy the split condition, encode to the SAME specification, and so get the same marker
      (`unclassifiedAlong`) on a question reading A.  The general split protects a `listed` answer; it does not
      preserve which entry the record left open.
  (2) The signed per-class encoding (one perspective per class, with a "not" class) distinguishes them: reading A gives
      a `listed` no for the first record and `unclassifiedAlong` for the second.
  (3) An exhaustive recount over all 729 three-valued records on two bearers and three classes, with perspectives {A, B}
      and {C}: 441 satisfy the split condition; in every one, a perspective covering both candidates has no open
      candidate membership; some record without the split violates this; and under the signed per-class encoding each
      class's perspective covers both candidates exactly when the record decides that class for both.  (An independent
      recomputation of the commissioner's finite check, here from N's own `Spec.inPersp`.)

Run: lake env lean <absolute path to this file>   (in the built project)
-/
import Cascade.AskScoped

open Cascade Cascade.Answer Organization.CellGen

namespace R7TwoRecords

abbrev Record := Nat → Nat → Option Bool

/-- the encoding of N's guidance: a class contains a bearer exactly when the record decides that it is in -/
def encode (np : Nat) (ks bs : List Nat) (r : Record) : Spec := ⟨np, ks, bs, fun k b => r k b == some true⟩

/-- the split condition, decidable over the listed bearers -/
def splitOK (S : Spec) (r : Record) : Bool :=
  (List.range S.np).all fun p => S.bs.all fun b =>
    let ks := (List.range S.K).filter (fun k => S.ks.getD k 0 == p)
    ks.all (fun k => r k b != none) || ks.all (fun k => r k b != some true)

/-- the signed per-class encoding: class 2j is "in C j", class 2j+1 is "not in C j", one perspective per class -/
def signed (n : Nat) (bs : List Nat) (r : Record) : Spec :=
  ⟨n, (List.range (2 * n)).map (· / 2), bs,
   fun k b => if k % 2 = 0 then r (k / 2) b == some true else r (k / 2) b == some false⟩

def Iw (b : ℕ) (S : Spec) : Input := ⟨1, [[some b]], S.org, [], [], [], []⟩
def inBlob (X : ℕ) : Question := ⟨.denotes (.d 0), .constituent X (.d 0)⟩
def vs (o : Out PolarRoute Verdict × CellScope) : Option (Verdict × CellScope) :=
  match o.1 with
  | .answered v _ => some (v, o.2)
  | .refused _ => none
def no : Verdict := .determined .no

/-! ## (1) the two records -/

/-- A decided no, B open -/
def first : Record | 0, 7 => some false | 1, 7 => none | _, _ => some false
/-- A open, B decided no -/
def second : Record | 0, 7 => none | 1, 7 => some false | _, _ => some false

/-- one perspective {A, B}: A is class 0 (blob 2), B class 1 (blob 3) -/
def S1 : Spec := encode 1 [0, 0] [7] first
def S2 : Spec := encode 1 [0, 0] [7] second

#guard splitOK S1 first && splitOK S2 second
-- the same specification: every class membership of the listed bearer agrees (both are empty)
#guard (List.range 2).all fun k => [7, 8].all fun b => S1.cls k b == S2.cls k b
-- hence the same reply and marker to the question reading A
#guard vs (askCellScoped S1 (Iw 7 S1) (inBlob 2)) == some (no, .unclassifiedAlong [(0, [7])])
#guard vs (askCellScoped S2 (Iw 7 S2) (inBlob 2)) == some (no, .unclassifiedAlong [(0, [7])])

/-! ## (2) the signed per-class encoding distinguishes them: A is class 0 (blob 3), "not A" class 1 (blob 4) -/

def T1 : Spec := signed 2 [7] first
def T2 : Spec := signed 2 [7] second
#guard vs (askCellScoped T1 (Iw 7 T1) (inBlob 3)) == some (no, .unclassifiedAlong [(0, [7])])  -- INVERTED CONTROL: must fail
#guard vs (askCellScoped T2 (Iw 7 T2) (inBlob 3)) == some (no, .unclassifiedAlong [(0, [7])])

/-! ## (3) exhaustive recount: bearers 20, 21; classes A 0, B 1 in perspective 0, C 2 in perspective 1 -/

def vals : List (Option Bool) := [none, some false, some true]

/-- all 3^6 records on bearers 20, 21 and classes 0, 1, 2 -/
def records : List Record :=
  (List.range 729).map fun n => fun k b =>
    if k < 3 ∧ (b = 20 ∨ b = 21) then vals.getD ((n / 3 ^ (3 * (b - 20) + k)) % 3) none else some false

def bs : List Nat := [20, 21]

def splitting : List Record := records.filter fun r => splitOK (encode 2 [0, 0, 1] bs r) r

#guard records.length == 729
#guard splitting.length == 441

-- under the split: every perspective in which each candidate is in some class has no open candidate membership
#guard splitting.all fun r =>
  let S := encode 2 [0, 0, 1] bs r
  (List.range 2).all fun p =>
    !(bs.all fun b => S.inPersp p b) ||
      (bs.all fun b => (List.range 3).all fun k => S.ks.getD k 0 != p || r k b != none)

-- without the split the guarantee fails for some record (the r5 defect, in this small space)
#guard records.any fun r =>
  let S := encode 2 [0, 0, 1] bs r
  (bs.all fun b => S.inPersp 0 b) && bs.any fun b => r 0 b == none || r 1 b == none

-- signed per-class: class j's perspective covers both candidates exactly when the record decides class j for both
#guard records.all fun r =>
  let T := signed 3 bs r
  (List.range 3).all fun j => (bs.all fun b => T.inPersp j b) == (bs.all fun b => r j b != none)

end R7TwoRecords
