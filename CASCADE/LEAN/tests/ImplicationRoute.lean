import Cascade.Answer.Relational

/-!
# The implication route under the dispatcher

The route `relationalImplicationRoute` is registered in the relational setting between the extremal and
the enumeration routes (`Cascade.Answer.Setting.relational`).  Here the setting is asked under an
open-tuple allowance of eight, and the dispatcher's replies are checked by evaluation.  Relational
symbols are numbered: `R` is `0`, `S` is `1`; elements `0, 1, 2` are named by their numbers.
-/

open Cascade Cascade.Answer Cascade.Language

def ar : ℕ → List ℕ := fun _ => [0]

def R (c : ℕ) : Formula (codedSig ar) := .rel (0 : ℕ) [.const c]
def S (c : ℕ) : Formula (codedSig ar) := .rel (1 : ℕ) [.const c]
def imp (a b : Formula (codedSig ar)) : Formula (codedSig ar) := .or (.not a) b

def input (known : ℕ → List (List ℕ)) (opn : List (ℕ × List ℕ)) (cs : List (Formula (codedSig ar)))
    (q : Question (codedSig ar)) : RelationalAsk :=
  ⟨ar, fun c => if c ≤ 2 then some 0 else none,
   .interval ⟨⟨fun _ => [0, 1, 2], fun c => if c ≤ 2 then some c else none, known⟩, opn, cs⟩, q⟩

def reply (a : RelationalAsk) : Option (Verdict × RelationalRoute) :=
  match Setting.relational.askWith ⟨8⟩ a with
  | .answered v n => some (v, n)
  | .refused _ => none

/- `R(0) ↔ R(1)`, `R(1) → S(2)`, `S(2)` impossible: "R(0)?" determined no, by the implication route. -/
#guard reply (input (fun _ => []) [(0, [0]), (0, [1])] [imp (R 0) (R 1), imp (R 1) (R 0), imp (R 1) (S 2)]
    ⟨.tt, R 0⟩) == some (.determined .no, .implication)

/- No constraint: the extremal route answers first. -/
#guard reply (input (fun _ => []) [(0, [0]), (0, [1])] [] ⟨.tt, R 0⟩) ==
  some (.underdetermined ⟨true, true, false⟩, .extremal)

/- The guard fails: `R(0)` known, `R(0) → R(1)`, `R(1)` impossible — no admissible situation. -/
#guard reply (input (fun r => if r = 0 then [[0]] else []) [] [imp (R 0) (R 1)] ⟨.tt, .tt⟩) ==
  some (.noAdmissible, .implication)

/- A crossing implication: the implication route declines and enumeration answers. -/
#guard reply (input (fun _ => []) [(0, [0]), (1, [1])] [imp (R 0) (S 1)] ⟨.tt, .and (R 0) (.not (S 1))⟩) ==
  some (.determined .no, .enumerated)

/- The decline reason of the implication route for that input. -/
#guard relationalImplicationExec
    (input (fun _ => []) [(0, [0]), (1, [1])] [imp (R 0) (S 1)] ⟨.tt, .and (R 0) (.not (S 1))⟩) ==
  .decline (.outsideClass (implicationRefusalWhy (.crossing .yes)))

/- Under an allowance of one open tuple the crossing input is refused: every registered route is listed
with its reason, the enumeration route at its allowance. -/
#guard Setting.relational.askWith ⟨1⟩
    (input (fun _ => []) [(0, [0]), (1, [1])] [imp (R 0) (S 1)] ⟨.tt, .and (R 0) (.not (S 1))⟩) ==
  .refused (.allDeclined [(.listed, .outsideClass "class test failed"), (.extremal, .outsideClass "class test failed"),
    (.implication, .outsideClass "class test failed"), (.enumerated, .resource "open tuples" 1)])
