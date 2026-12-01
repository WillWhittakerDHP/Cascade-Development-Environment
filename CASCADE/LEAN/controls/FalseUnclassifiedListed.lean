import Cascade.AskScoped
/-! Planted control: **a negative along a perspective the classification leaves empty, marked as covered**.
The bearer `11` is listed and classified along the fuel perspective (electric) but in no class of the venting
perspective; marking "is it atmospheric?" as `listed` must fail. -/
open Cascade Cascade.Answer Organization.CellGen
def cls : ℕ → ℕ → Bool
  | 0, b => b == 10
  | 1, b => b == 11
  | 2, b => b == 10
  | _, _ => false
def S : Spec := ⟨2, [0, 0, 1], [10, 11], cls⟩
def I : Input := ⟨1, [[some 11]], S.org, [], [], [], []⟩
#guard (askCellScoped S I ⟨.denotes (.d 0), .constituent 5 (.d 0)⟩).2 == .listed
