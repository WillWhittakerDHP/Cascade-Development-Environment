import Mathlib.Data.List.Basic

/-!
# Cascade.Port.G14 — replay of a stamped log across two record-time cuts

Native Book III draft for unit G14 of row A-Gen (auxiliary to the requested `PortG20.lean`).  No `sorry`, no
new axiom.

Source: `history/asi/returns/Generalization/14/working/Preservation/Organization/G14Core.lean` (final),
`split_of_sorted_aux` (L341), `split_of_sorted` (L359), `replay_split` (L364), stated there for the attributed
record `WE` with record time `e.r`, the admission step `step15` and the empty view.  Nothing in the three
proofs uses the record type, the step or the initial view; they are restated here for any entries with a
natural-number stamp, any step and any initial state.

* `filter_split`: in a log sorted by stamp, the entries with stamp at most `r1` are those with stamp at most
  `r0` followed by those with stamp in `(r0, r1]`.
* `replay_split`: so the replay to the cut `r1` is the replay to `r0` continued through the window.
* `unsorted_replay_differs`: the sortedness premise is needed — a log whose list order is not its stamp order,
  with an order-sensitive step, has a replay at `r1` that is not the replay at `r0` continued through the
  window.  (The source proves sortedness for each log it uses, `sorted_*`; the generic bridge theorems there
  are stated for `runFrom V pre` and do not assume it.)
-/

set_option autoImplicit false

namespace Cascade.Port.G14

variable {α σ : Type}

/-- The replay of a stamped log to the cut `c`: fold the step over the entries with stamp at most `c`, in
list order (the source's `replay15`). -/
def replay (step : σ → α → σ) (init : σ) (r : α → Nat) (l : List α) (c : Nat) : σ :=
  (l.filter fun e => decide (r e ≤ c)).foldl step init

/-- The window between two cuts (the source's `window`). -/
def window (r : α → Nat) (l : List α) (r0 r1 : Nat) : List α :=
  l.filter fun e => decide (r0 < r e) && decide (r e ≤ r1)

/-- **A log sorted by stamp splits at every pair of cuts** (G14 `split_of_sorted_aux`). -/
theorem filter_split (r : α → Nat) (r0 r1 : Nat) (h01 : r0 ≤ r1) :
    ∀ l : List α, l.Pairwise (fun a b => r a ≤ r b) →
      (l.filter fun e => decide (r e ≤ r1)) = (l.filter fun e => decide (r e ≤ r0)) ++ window r l r0 r1
  | [], _ => rfl
  | x :: l, hs => by
    have ih := filter_split r r0 r1 h01 l (List.Pairwise.of_cons hs)
    have hall := (List.pairwise_cons.1 hs).1
    unfold window at ih ⊢
    by_cases hx : r x ≤ r0
    · have h1 : r x ≤ r1 := Nat.le_trans hx h01
      simp [hx, h1, ih, Nat.not_lt.2 hx]
    · have hgt : r0 < r x := Nat.lt_of_not_le hx
      have hnil : (l.filter fun e => decide (r e ≤ r0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have := hall y hy
        simp
        omega
      have hsame : (l.filter fun e => decide (r e ≤ r1)) =
          l.filter fun e => decide (r0 < r e) && decide (r e ≤ r1) := by
        apply List.filter_congr
        intro y hy
        have := hall y hy
        simp
        omega
      simp [List.filter_cons, hx, hgt, hnil, hsame]

/-- **Replay across two cuts** (G14 `replay_split` with `split_of_sorted`): for a log sorted by stamp, the
replay to `r1` is the replay to `r0` continued through the window `(r0, r1]`. -/
theorem replay_split (step : σ → α → σ) (init : σ) (r : α → Nat) (l : List α) {r0 r1 : Nat} (h01 : r0 ≤ r1)
    (hs : l.Pairwise fun a b => r a ≤ r b) :
    replay step init r l r1 = (window r l r0 r1).foldl step (replay step init r l r0) := by
  unfold replay
  rw [filter_split r r0 r1 h01 l hs, List.foldl_append]

/-- **Sortedness is needed.**  The log `[2, 1]` (each entry its own stamp), with the step that appends the
entry: the replay to cut `2` is `[2, 1]`; the replay to cut `1` continued through the window `(1, 2]` is
`[1, 2]`. -/
theorem unsorted_replay_differs :
    replay (fun (s : List Nat) e => s ++ [e]) [] id [2, 1] 2 ≠
      (window id [2, 1] 1 2).foldl (fun (s : List Nat) e => s ++ [e]) (replay (fun s e => s ++ [e]) [] id [2, 1] 1) := by
  decide

end Cascade.Port.G14
