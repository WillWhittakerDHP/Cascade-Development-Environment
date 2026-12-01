import Cascade.AskScoped
/-! Planted control: **a confident answer on an empty family**.  A recorded `R(0)` and a hypothetical
`¬R(0)` leave no admissible situation; reading the reply as *determined yes* must fail. -/
open Cascade Cascade.Answer Cascade.Language
def ar : ℕ → List ℕ := fun _ => [0]
def R (c : ℕ) : Formula (codedSig ar) := .rel (0 : ℕ) [.const c]
def tbl (r : List (List ℕ)) : Table (codedSig ar) :=
  ⟨fun _ => [0], fun c => if c = 0 then some 0 else none, fun _ => r⟩
def a : RelationalAsk := ⟨ar, fun c => if c = 0 then some 0 else none,
  .listed ⟨[tbl [[0]], tbl []], [R 0, .not (R 0)]⟩, ⟨.tt, R 0⟩⟩
#guard match (askRelationalScoped a [.recorded, .hypothetical]).reply with
  | .answered v _ => v == .determined .yes
  | _ => false
