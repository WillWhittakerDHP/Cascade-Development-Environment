import Cascade.AskScoped
import CascadeMemory.AskScoped.ScopeReport.Collisions

/-!
# Eight sufficient families under one scope report

The sets `K ⊆ {0,1,2}` of kept premises are coded by bit masks `m < 8`, with premise `j` kept iff `m.testBit j`, as in
`yesOn`.  An upward-closed family that omits `∅` and contains the three pairs is given by the set of single premises
that suffice, coded by `s < 8`: it is `inR8 s`.  There are no others (`bijOn_yesFamily` in `SufficientFamilies`).

The question `witness s` has the tables, target and constant sorts of `one`; its premise `j` is `atom 0` when
`s.testBit j`, and `atom 0 ∨ atom (j+1)` otherwise.  So `witness 7` is `one` and `witness 0` is `two`.  All eight
questions have the complete scope report of `one` (`witness_report`), and the sets of premises that determine `yes` for
`witness s` are the family `inR8 s` (`witness_family`).  So each of the eight families occurs under this one report.
-/

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Cascade.AskScoped.ScopeReport.Collisions
open Cascade Cascade.Answer Cascade.Language
open Collisions (allAdded arity atom mk one row two yesOn)

/-! ## The families, coded by singleton bits -/

/-- The family in which the single premises of `s` suffice, as a predicate on masks `m < 8`. -/
def inR8 (s m : Nat) : Bool :=
  match m with
  | 0 => false
  | 1 => s.testBit 0
  | 2 => s.testBit 1
  | 4 => s.testBit 2
  | _ => true

theorem inR8_extremes :
    (∀ m < 8, inR8 7 m = decide (m ≠ 0)) ∧
    (∀ m < 8, inR8 0 m = decide (2 ≤ (m.testBit 0).toNat + (m.testBit 1).toNat
      + (m.testBit 2).toNat)) := by
  decide

/-! ## Witnesses -/

/-- Premise `j` of the witness for singleton bits `s`. -/
def prem (s j : Nat) : Formula (codedSig arity) :=
  if s.testBit j then atom 0 else .or (atom 0) (atom (j + 1))

/-- The question in which the single premises of `s` suffice. -/
def witness (s : Nat) : RelationalAsk := mk [prem s 0, prem s 1, prem s 2]

theorem witness_seven : witness 7 = one := rfl
theorem witness_zero : witness 0 = two := rfl

theorem witness_report : ∀ s < 8,
    askRelationalScoped (witness s) allAdded = askRelationalScoped one allAdded := by
  decide

theorem witness_family : ∀ s < 8, ∀ m < 8, yesOn (witness s) m = inR8 s m := by
  decide

end Cascade.AskScoped.ScopeReport.Collisions
