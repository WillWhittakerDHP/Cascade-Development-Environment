import Cascade.AskScoped
/-! Planted control: **an unmarked negative about an unlisted bearer**.  The bearer `13` is classified
but not listed; marking the generated organization's *no* as speaking of the classification must fail. -/
open Cascade Cascade.Answer Organization.CellGen
def cls : ℕ → ℕ → Bool
  | 0, b => b == 10 || b == 13
  | _, _ => false
def S : Spec := ⟨1, [0], [10], cls⟩
def I : Input := ⟨1, [[some 13]], S.org, [], [], [], []⟩
#guard (askCellScoped S I ⟨.denotes (.d 0), .constituent 2 (.d 0)⟩).2 == .listed
