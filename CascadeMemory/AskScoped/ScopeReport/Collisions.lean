import Cascade.AskScoped

/-!
# Two questions with one scope report and different sufficient premises

A scope report can show that an answer depends on a group of premises, and the effect of every single deletion, without
fixing which sets of premises suffice.  The two listed relational questions `one` and `two` have the same background,
question and three hypothetical premises.  Their complete reports agree (`same_scope_report`): route, scope comparison
and the three ablations.  The sets of premises that determine `yes` differ (`different_support_profiles`): any nonempty
set for `one`, any set of at least two for `two`.  So no function of the report decides whether the first premise alone
suffices (`no_singleton_decoder`).  Other tags tell the two apart (`retagging_separates`).
-/

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Cascade.AskScoped.ScopeReport.Collisions
open Cascade Cascade.Answer Cascade.Language

def arity : Nat → List Nat := fun _ => [0]

def atom (i : Nat) : Formula (codedSig arity) := .rel i [.const 0]

/-- One row per singleton unary relation, all over a common one-point sort. -/
def row (i : Nat) : Table (codedSig arity) :=
  ⟨fun _ => [0], fun c => if c = 0 then some 0 else none,
    (fun (symbol : Nat) => if symbol = i then [[0]] else [])⟩

def mk (cs : List (Formula (codedSig arity))) : RelationalAsk :=
  ⟨arity, fun c => if c = 0 then some 0 else none,
    .listed ⟨[Collisions.row 0, Collisions.row 1, Collisions.row 2, Collisions.row 3], cs⟩, ⟨.tt, atom 0⟩⟩

def one : RelationalAsk := mk [atom 0, atom 0, atom 0]
def two : RelationalAsk := mk [ .or (atom 0) (atom 1), .or (atom 0) (atom 2), .or (atom 0) (atom 3)]
def allAdded : List Status := [.hypothetical, .hypothetical, .hypothetical]

theorem same_scope_report : askRelationalScoped one allAdded = askRelationalScoped two allAdded := by
  decide

/-- Does `askRelationalScoped` answer `determined yes` when the premises in the bit mask `mask` are kept?  A refusal
counts as no. -/
def yesOn (a : RelationalAsk) (mask : Nat) : Bool :=
  match (askRelationalScoped (a.keepPremises (fun j => mask.testBit j)) []).reply with
  | .answered (.determined .yes) _ => true
  | _ => false

theorem different_support_profiles :
    (List.range 8).map (yesOn one) = [false,true,true,true,true,true,true,true] ∧
    (List.range 8).map (yesOn two) = [false,false,false,true,false,true,true,true] := by
  decide

theorem no_singleton_decoder :
    ¬ ∃ decode : ScopeReport RelationalRoute Verdict → Bool,
        ∀ a : RelationalAsk, decode (askRelationalScoped a allAdded) = yesOn a 1 := by
  rintro ⟨d, h⟩
  have eq := (h one).symm.trans ((congrArg d same_scope_report).trans (h two))
  have ne : yesOn one 1 ≠ yesOn two 1 := by decide
  exact ne eq

theorem retagging_separates :
    (askRelationalScoped one [.recorded, .hypothetical, .hypothetical]).scope ≠
    (askRelationalScoped two [.recorded, .hypothetical, .hypothetical]).scope := by decide

end Cascade.AskScoped.ScopeReport.Collisions
