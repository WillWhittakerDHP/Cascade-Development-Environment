import Mathlib

/-!
# Correction tables over Bool with {id, not, set0, set1} (critic check of rjybnh57 §5)

Computed only: class counts of correction tables, start state `false`.
Outputs at elaboration (B051 critic-1): fixedCounts n=2,3,4 = [4,2], [4,6,2], [4,6,6,2]
(position 0, middle positions, last position); anyCount n=2,3,4 = 8, 20, 44;
anyCountConst n=1..6 = 1, 2, 2, 2, 2, 2 (constants-only repertoire: bounded, no linear growth).
-/

namespace WithdrawalRecords.CorrectionCounts

def opF : Fin 4 → Bool → Bool
  | 0 => id | 1 => (! ·) | 2 => fun _ => false | 3 => fun _ => true

def runH (h : List (Fin 4)) (q : Bool) : Bool := h.foldl (fun q o => opF o q) q

def hists : Nat → List (List (Fin 4))
  | 0 => [[]]
  | n+1 => (hists n).flatMap fun h => [0,1,2,3].map fun o => h ++ [o]

/-- Fixed position `k`: classes of the table `o ↦ result`, for each `k < n`. -/
def fixedCounts (n : Nat) : List Nat :=
  (List.range n).map fun k =>
    ((hists n).map fun h => ([0,1,2,3] : List (Fin 4)).map fun o => runH (h.set k o) false).eraseDups.length

/-- Any position: classes of the full table `(k, o) ↦ result`. -/
def anyCount (n : Nat) : Nat :=
  ((hists n).map fun h => (List.range n).flatMap fun k =>
     ([0,1,2,3] : List (Fin 4)).map fun o => runH (h.set k o) false).eraseDups.length

/-- Constants-only repertoire {set0, set1}: any-position table classes. -/
def anyCountConst (n : Nat) : Nat :=
  (((hists n).filter fun h => h.all (fun o => o.val ≥ 2)).map fun h => (List.range n).flatMap fun k =>
     ([2,3] : List (Fin 4)).map fun o => runH (h.set k o) false).eraseDups.length

#eval (List.range 3).map (fun i => fixedCounts (i+2))
#eval (List.range 3).map (fun i => anyCount (i+2))
#eval (List.range 6).map (fun i => anyCountConst (i+1))

end WithdrawalRecords.CorrectionCounts
