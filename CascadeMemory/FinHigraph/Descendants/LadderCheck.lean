import Cascade.FinHigraph
import Cascade.Org
open Cascade

/-!
# Strict descendants by `descF` on shared containment

A ladder of depth `d`: levels `0..d`, two blobs per level, every blob above level `d` contains both
blobs of the next level. An extra atom `e` and a top `t` with subblobs `[0, e]` under different
component labels.
-/

def Cascade.FinHigraph.Descendants.ladder (d : Nat) : FinHigraph (2*d+4) where
  sub x :=
    let i := x.val
    if h : i < 2*d then [⟨2*(i/2+1), by omega⟩, ⟨2*(i/2+1)+1, by omega⟩]
    else if i = 2*d+3 then [⟨0, by omega⟩, ⟨2*d+2, by omega⟩]
    else []
  comp x y := if x.val = 2*d+3 ∧ y.val = 2*d+2 then 1 else 0
  edge := []

/-- Length of the computed strict-descendant list of blob 0. -/
def Cascade.FinHigraph.Descendants.descLen (d : Nat) : Nat :=
  ((FinHigraph.Descendants.ladder d).descF (2*d+4) ⟨0, by omega⟩).length

#eval [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14].map fun d => (d, FinHigraph.Descendants.descLen d)
#eval (FinHigraph.Descendants.ladder 8).acyclicCheck
#eval (FinHigraph.Descendants.ladder 8).disjointSource
