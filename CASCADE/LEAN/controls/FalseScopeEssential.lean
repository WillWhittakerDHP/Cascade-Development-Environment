import Cascade.AskScoped
/-! Planted control: **a false explanatory claim**.  Each of two duplicate hypotheses is dispensable
alone (alternative supports); claiming the first is needed must fail. -/
open Cascade Cascade.Answer Cascade.Language
def ar : ℕ → List ℕ := fun _ => [0]
def R (c : ℕ) : Formula (codedSig ar) := .rel (0 : ℕ) [.const c]
def S (c : ℕ) : Formula (codedSig ar) := .rel (1 : ℕ) [.const c]
def hold (r s : List (List ℕ)) : ℕ → List (List ℕ) := fun x => if x = 0 then r else s
def tbl (r s : List (List ℕ)) : Table (codedSig ar) :=
  ⟨fun _ => [0], fun c => if c = 0 then some 0 else none, hold r s⟩
def a : RelationalAsk := ⟨ar, fun c => if c = 0 then some 0 else none,
  .listed ⟨[tbl [[0]] [], tbl [] [[0]], tbl [] []], [.not (S 0), .not (S 0), .or (R 0) (S 0)]⟩, ⟨.tt, R 0⟩⟩
#guard (askRelationalScoped a [.hypothetical, .hypothetical, .recorded]).ablations.contains
  (0, .needed (.underdetermined ⟨true, true, false⟩))
