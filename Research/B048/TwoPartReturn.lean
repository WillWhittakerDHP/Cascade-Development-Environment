import Mathlib

/-!
# B048 · Two fixed local runs synchronizing on one shared event

Part A runs `a s d` through local states `0 1 0 1`; part B runs `b c s` through `0 1 2 1`.
Only `s` is shared. A joint word is admitted when its projection to A's alphabet is `a s d`
and its projection to B's alphabet is `b c s` (so `s` is one joint occurrence).
The joint state after a prefix is the pair of local states reached.

Finite facts checked here by `decide`:
* exactly three joint words are admitted;
* through `s` (prefixes of length ≤ 4) the order `a b c s d` has no repeated joint state;
* through `d` every admitted word has a repeated joint state;
* no single pair of positions, and no single joint state, witnesses the repeat in every word.
-/

namespace B048.TwoPart

inductive Ev | a | s | d | b | c
  deriving DecidableEq, Repr

open Ev

def inA : Ev → Bool
  | a | s | d => true
  | _ => false

def inB : Ev → Bool
  | b | c | s => true
  | _ => false

def statesA : List ℕ := [0, 1, 0, 1]
def statesB : List ℕ := [0, 1, 2, 1]

/-- Joint state after the first `k` letters of `w`. -/
def joint (w : List Ev) (k : ℕ) : ℕ × ℕ :=
  (statesA.getD ((w.take k).countP (fun e => inA e)) 0,
   statesB.getD ((w.take k).countP (fun e => inB e)) 0)

def admitted (w : List Ev) : Bool :=
  w.filter inA == [a, s, d] && w.filter inB == [b, c, s]

/-- Synchronized shuffles of a local A-word and a local B-word (fuel `n` bounds the length):
a shared letter (in both alphabets) is taken jointly; a private letter advances one part. -/
def merges : ℕ → List Ev → List Ev → List (List Ev)
  | 0, [], [] => [[]]
  | 0, _, _ => []
  | _ + 1, [], [] => [[]]
  | n + 1, x :: u, [] => if inB x then [] else (merges n u []).map (x :: ·)
  | n + 1, [], y :: v => if inA y then [] else (merges n [] v).map (y :: ·)
  | n + 1, x :: u, y :: v =>
      (if x = y ∧ inA x ∧ inB x then (merges n u v).map (x :: ·) else []) ++
      (if inB x then [] else (merges n u (y :: v)).map (x :: ·)) ++
      (if inA y then [] else (merges n (x :: u) v).map (y :: ·))

/-- All admitted joint words. -/
def admittedWords : List (List Ev) := merges 6 [a, s, d] [b, c, s]

theorem admittedWords_eq :
    admittedWords = [[a, b, c, s, d], [b, a, c, s, d], [b, c, a, s, d]] := by
  decide

/-- Each merged word has the required projections. -/
theorem admittedWords_admitted : ∀ w ∈ admittedWords, admitted w = true := by
  decide

/-- A repeated joint state at positions `i < j ≤ n`. -/
def ReturnAt (w : List Ev) (i j : ℕ) : Prop := i < j ∧ joint w i = joint w j

instance (w : List Ev) (i j : ℕ) : Decidable (ReturnAt w i j) := by
  unfold ReturnAt; infer_instance

def HasReturnUpTo (w : List Ev) (n : ℕ) : Prop :=
  ∃ i ∈ Finset.range (n + 1), ∃ j ∈ Finset.range (n + 1), ReturnAt w i j

instance (w : List Ev) (n : ℕ) : Decidable (HasReturnUpTo w n) := by
  unfold HasReturnUpTo; infer_instance

/-- Through `s`, the order `a b c s d` has no joint return, although each part has returned
locally (A to 0, B to 1) by then. -/
theorem no_return_through_s : ¬ HasReturnUpTo [a, b, c, s, d] 4 := by decide

theorem local_returns_through_s :
    statesA.getD 0 0 = statesA.getD 2 0 ∧ statesB.getD 1 0 = statesB.getD 3 0 := by decide

/-- Through `d`, every admitted order has a joint return. -/
theorem return_through_d : ∀ w ∈ admittedWords, HasReturnUpTo w 5 := by decide

/-- No single pair of positions is a return in every admitted order. -/
theorem no_uniform_positions :
    ¬ ∃ i ∈ Finset.range 6, ∃ j ∈ Finset.range 6, ∀ w ∈ admittedWords, ReturnAt w i j := by
  decide

/-- No single joint state recurs in every admitted order. -/
theorem no_uniform_state :
    ¬ ∃ p ∈ ((Finset.range 3) ×ˢ (Finset.range 3)),
      ∀ w ∈ admittedWords, ∃ i ∈ Finset.range 6, ∃ j ∈ Finset.range 6,
        ReturnAt w i j ∧ joint w i = p := by
  decide

/-- The disjunctive certificate: `11` recurs at cuts `{a,b}` and the end exactly when `a`
precedes `c`; `01` recurs at cuts `{b}` and `{a,b,c,s}` exactly when `b` precedes `a`.
Every admitted word satisfies one of the two, so a return is certain. -/
theorem certificate : ∀ w ∈ admittedWords,
    (w.idxOf a < w.idxOf c ∧ ReturnAt w 2 5) ∨ (w.idxOf b < w.idxOf a ∧ ReturnAt w 1 4) := by
  decide

end B048.TwoPart
