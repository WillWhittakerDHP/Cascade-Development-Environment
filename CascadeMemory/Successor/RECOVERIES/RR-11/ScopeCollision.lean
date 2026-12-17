import Cascade.AskScoped

/-! A fixed N scope report can identify a group dependence and all single
deletions while losing the whole family of minimal explanations. The two
listed relational inputs below have the same background, question and three
hypothetical positions. Their complete public reports agree. -/

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace VersionNRecovery.ScopeCollision
open Cascade Cascade.Answer Cascade.Language

def arity : Nat → List Nat := fun _ => [0]

def atom (i : Nat) : Formula (codedSig arity) := .rel i [.const 0]

/-- One row per singleton unary relation, all over a common one-point sort. -/
def row (i : Nat) : Table (codedSig arity) :=
  ⟨fun _ => [0], fun c => if c = 0 then some 0 else none,
    (fun (symbol : Nat) => if symbol = i then [[0]] else [])⟩

def mk (cs : List (Formula (codedSig arity))) : RelationalAsk :=
  ⟨arity, fun c => if c = 0 then some 0 else none,
    .listed ⟨[row 0, row 1, row 2, row 3], cs⟩, ⟨.tt, atom 0⟩⟩

def one : RelationalAsk := mk [atom 0, atom 0, atom 0]
def two : RelationalAsk := mk [ .or (atom 0) (atom 1), .or (atom 0) (atom 2), .or (atom 0) (atom 3)]
def allAdded : List Status := [.hypothetical, .hypothetical, .hypothetical]

/-- Equality includes the route, scope comparison and the three individual
ablation reports. -/
theorem same_scope_report : askRelationalScoped one allAdded = askRelationalScoped two allAdded := by
  decide

/-- Asking N for the yes determination on a specifically retained subcatalogue. -/
def yesOn (a : RelationalAsk) (mask : Nat) : Bool :=
  match (askRelationalScoped (a.keepPremises (fun j => mask.testBit j)) []).reply with
  | .answered (.determined .yes) _ => true
  | _ => false

/-- All 2^3 subsets, in bit-mask order, not a sample of removals. -/
theorem different_support_profiles :
    (List.range 8).map (yesOn one) = [false,true,true,true,true,true,true,true] ∧
    (List.range 8).map (yesOn two) = [false,false,false,true,false,true,true,true] := by
  decide

/-- The fixed report does not determine even whether the first singleton suffices. -/
theorem no_singleton_decoder :
    ¬ ∃ decode : ScopeReport RelationalRoute Verdict → Bool,
        ∀ a : RelationalAsk, decode (askRelationalScoped a allAdded) = yesOn a 1 := by
  rintro ⟨d, h⟩
  have eq := (h one).symm.trans ((congrArg d same_scope_report).trans (h two))
  have ne : yesOn one 1 ≠ yesOn two 1 := by decide
  exact ne eq

/-- Deliberately varying the warranted set distinguishes these two catalogues. -/
theorem retagging_separates :
    (askRelationalScoped one [.recorded, .hypothetical, .hypothetical]).scope ≠
    (askRelationalScoped two [.recorded, .hypothetical, .hypothetical]).scope := by decide

end VersionNRecovery.ScopeCollision
