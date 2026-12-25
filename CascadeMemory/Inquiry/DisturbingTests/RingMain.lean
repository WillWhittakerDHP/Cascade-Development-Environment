import CascadeMemory.Settling.Remedies.TestsThatReset
import CascadeMemory.Dynamics.FutureEquivalence.FailingEdits

/-!
# Testing the valves of a ring main while its outlet stays supplied

An example for three general modules: `CascadeMemory.Settling.Remedies.TestsThatReset` (the first two results below),
`CascadeMemory.Dynamics.FutureEquivalence.AddedEdges` (the third) and
`CascadeMemory.Dynamics.FutureEquivalence.FailingEdits` (the fourth).

The source `0` feeds the outlet `2` through `1` by the valves `0` and `1`, the main, and through `3` by the valves `2`
and `3`, the branch.  Tests set some valves and read which points are joined, and every setting must supply the outlet
in all cases still possible (`Cascade.Settling.Remedies.SettleableByResets`).

At the start the main is open and the valve `3` is shut.  The valve `2` is out of reach, and may be open or shut.

* **One answer decides whether another question can be tested.**  Let the valves `1` and `3` answer.  Whether the valve
  `0` is stuck open can be settled by one test if the branch valve `2` is open, and by no number of tests if it is shut.
  Two tests settle it or report that `2` is shut (`main_iff_branch`).
* **A valve that may be stuck removes the safe choice.**  Let the valve `2` be open, and let the valve `3` possibly be
  stuck shut.  Then no safe test separates any two cases, and it cannot be settled whether `0` is stuck, or else
  reported that `3` is (`main_or_stuck_not_settleable`).
* **Separate answers do not combine.**  Let only the valves `1` and `2` possibly be open.  Whether the points `0`
  and `3` are joined now answers whether they are after the valve `0` alone is opened, and after the valve `3` alone.
  After both are opened it also matters whether the valve `1` is open (`separate_not_joint`).
* **Seeing the valve just moved.**  Let `0`, `1` and `2` be open, and let any operation fail unseen.  All points are
  joined before and after the valve `3` is commanded open, whether it moved or not.  If `3` is seen to be open, shutting
  `0` is certain to keep the supply; if only the joined points are read, shutting `0` may cut it
  (`moved_if_position_seen`).  The latter is a case of
  `Cascade.Dynamics.FutureEquivalence.FailingEdits.certain_iff`: the valves `1` and `2`, open at the start and never
  commanded shut, do not join the source to the outlet.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.RingMain

open SimpleGraph (fromEdgeSet fromEdgeSet_adj)
open _root_.Inquiry.Resolution
open Settling Settling.Remedies
open Dynamics.FutureEquivalence.IgnoredEdits (after mem_after)
open Dynamics.FutureEquivalence.FailingEdits (Course mk_mem_symCl_iff_reachable)
open Dynamics.FutureEquivalence.NamedEdits (mem_edit)
open Language.ConsequenceSystems (Ident.symCl Ident.symCl_isConsequence)

/-- The pair of points that each valve joins. -/
def ring : Fin 4 → Sym2 (Fin 4) := ![s(0, 1), s(1, 2), s(0, 3), s(3, 2)]

/-- The open valves of `A` join the two points of `p`. -/
def Joined (p : Fin 4 × Fin 4) (A : Set (Fin 4)) : Prop := (fromEdgeSet (ring '' A)).Reachable p.1 p.2

/-- The points joined to the source when the valves `b` are open. -/
def reached (b : Fin 4 → Bool) : Fin 4 → Bool :=
  ![true, b 0 || (b 2 && b 3 && b 1), (b 0 && b 1) || (b 2 && b 3), b 2 || (b 0 && b 1 && b 3)]

private theorem joined_iff_reached (b : Fin 4 → Bool) (v : Fin 4) :
    Joined (0, v) {e | b e = true} ↔ reached b v = true := by
  constructor
  · have key : ∀ e x y, ring e = s(x, y) → ∀ b : Fin 4 → Bool, b e = true → reached b x = true → reached b y = true := by
      decide
    rintro ⟨p⟩
    have : ∀ {x y : Fin 4}, (fromEdgeSet (ring '' {e | b e = true})).Walk x y → reached b x = true →
        reached b y = true := by
      intro x y p
      induction p with
      | nil => exact id
      | cons h _ ih =>
        obtain ⟨⟨e, he, hxy⟩, -⟩ := (fromEdgeSet_adj _).1 h
        exact fun hx => ih (key e _ _ hxy b he hx)
    exact this p rfl
  · have mem {e u v : Fin 4} (h : b e = true) (he : ring e = s(u, v)) (hne : u ≠ v) :
        (fromEdgeSet (ring '' {e | b e = true})).Reachable u v :=
      SimpleGraph.Adj.reachable ((fromEdgeSet_adj _).2 ⟨⟨e, h, he⟩, hne⟩)
    have r0 (h : b 0 = true) := mem h (rfl : ring 0 = s(0, 1)) (by decide)
    have r1 (h : b 1 = true) := mem h (rfl : ring 1 = s(1, 2)) (by decide)
    have r2 (h : b 2 = true) := mem h (rfl : ring 2 = s(0, 3)) (by decide)
    have r3 (h : b 3 = true) := mem h (rfl : ring 3 = s(3, 2)) (by decide)
    intro h
    change (fromEdgeSet (ring '' {e | b e = true})).Reachable 0 v
    fin_cases v
    · exact .refl _
    · have h : b 0 = true ∨ (b 2 = true ∧ b 3 = true) ∧ b 1 = true := by simpa [reached] using h
      rcases h with h | ⟨⟨h2, h3⟩, h1⟩
      · exact r0 h
      · exact ((r2 h2).trans (r3 h3)).trans (r1 h1).symm
    · have h : (b 0 = true ∧ b 1 = true) ∨ (b 2 = true ∧ b 3 = true) := by simpa [reached] using h
      rcases h with ⟨h0, h1⟩ | ⟨h2, h3⟩
      · exact (r0 h0).trans (r1 h1)
      · exact (r2 h2).trans (r3 h3)
    · have h : b 2 = true ∨ ((b 0 = true ∧ b 1 = true) ∧ b 3 = true) := by simpa [reached] using h
      rcases h with h | ⟨⟨h0, h1⟩, h3⟩
      · exact r2 h
      · exact ((r0 h0).trans (r1 h1)).trans (r3 h3).symm

open Classical in
private theorem joined_iff_reached_mem (C : Set (Fin 4)) (v : Fin 4) :
    Joined (0, v) C ↔ reached (fun e => decide (e ∈ C)) v = true := by
  rw [← joined_iff_reached]
  simp

private theorem joined_congr (p : Fin 4 × Fin 4) (A B : Set (Fin 4))
    (h : Ident.symCl (ring '' A) = Ident.symCl (ring '' B)) : Joined p A = Joined p B := by
  simp only [Joined, ← mk_mem_symCl_iff_reachable, h]

/-- The main is open at the start and the valve `3` shut.  The valve `2` is out of reach, and open if `c`; the valve `0`
is stuck if `m`, and the valve `3` if `k`. -/
def case (c m k : Bool) : Set (Fin 4) × Set (Fin 4) :=
  ({e | e = 0 ∨ e = 1 ∨ e = 2 ∧ c = true}, {e | e = 2 ∨ e = 0 ∧ m = true ∨ e = 3 ∧ k = true})

/-- Whether the valve `0` is stuck. -/
def MainStuck (x : Set (Fin 4) × Set (Fin 4)) (y : Prop) : Prop := y ↔ 0 ∈ x.2

private theorem mainStuck_iff (c m k : Bool) (y : Prop) : MainStuck (case c m k) y ↔ (y ↔ m = true) := by
  simp [MainStuck, case]

open Classical in
private theorem after_case (B : Set (Fin 4)) (c m k : Bool) :
    after (Set.univ, B) (case c m k) =
      {e | ![m || decide (0 ∈ B), decide (1 ∈ B), c, !k && decide (3 ∈ B)] e = true} := by
  ext e
  rw [mem_after]
  fin_cases e <;> cases m <;> cases k <;> simp [case]

variable {T : Set (Fin 4)}

private theorem branch_reading (c m k : Bool) :
    Joined (0, 2) (after (Set.univ, {0, 1}) (case c m k)) ∧
      (Joined (0, 3) (after (Set.univ, {0, 1}) (case c m k)) ↔ c = true) := by
  classical
  simp only [after_case, joined_iff_reached]
  cases c <;> cases m <;> cases k <;> simp [reached]

private theorem main_reading (m : Bool) :
    Joined (0, 2) (after (Set.univ, {3}) (case true m false)) ∧
      (Joined (0, 1) (after (Set.univ, {3}) (case true m false)) ↔ m = true) := by
  classical
  simp only [after_case, joined_iff_reached]
  cases m <;> simp [reached]

theorem main_iff_branch :
    SettleableByResets MainStuck Joined (Joined (0, 2)) T 1 {x | ∃ m, x = case true m false} ∧
      (∀ n, ¬ SettleableByResets MainStuck Joined (Joined (0, 2)) T n {x | ∃ m, x = case false m false}) ∧
      SettleableByResets (fun x (y : Option Prop) => y.elim (2 ∉ x.1) (MainStuck x)) Joined (Joined (0, 2)) T 2
        {x | ∃ c m, x = case c m false} := by
  classical
  refine ⟨?_, fun n h => ?_, ?_⟩
  · refine ⟨.ask ((Set.univ, {3}), 0, 1) fun o => .done o, ⟨⟨Set.subset_univ _, ?_⟩, fun _ => trivial⟩, ?_⟩
    · rintro _ ⟨m, rfl⟩
      exact (main_reading m).1
    · rintro o _ ⟨⟨m, rfl⟩, rfl⟩
      exact (mainStuck_iff _ _ _ _).2 (main_reading m).2
  · obtain ⟨y, hy⟩ := (settleable_iff_of_agree_off Ident.symCl_isConsequence ring (D := {0}) joined_congr
      (by
        -- without the branch the outlet is supplied only through the valve `0`
        rintro r - hr _ ⟨m, rfl⟩ _ ⟨_, rfl, rfl⟩
        have := (joined_iff_reached_mem _ _).1 (hr _ ⟨m, rfl⟩)
        refine mk_mem_symCl_iff_reachable.2 ((joined_iff_reached_mem _ 1).2 ?_)
        simp [reached, show (2 : Fin 4) ∉ after r (case false m false) by simp [mem_after, case]] at this ⊢
        exact this.1)
      (by
        rintro r - - _ ⟨m, rfl⟩ _ ⟨m', rfl⟩
        exact Set.ext fun e => by fin_cases e <;> simp [mem_after, case])).1 h
    have h1 := (mainStuck_iff _ _ _ _).1 (hy _ ⟨true, rfl⟩)
    have h2 := (mainStuck_iff _ _ _ _).1 (hy _ ⟨false, rfl⟩)
    simp_all
  · refine ⟨.ask ((Set.univ, {0, 1}), 0, 3) fun o =>
      if o then .ask ((Set.univ, {3}), 0, 1) fun o' => .done (some o') else .done none,
      ⟨⟨Set.subset_univ _, ?_⟩, fun o => ?_⟩, fun o => ?_⟩
    · rintro _ ⟨c, m, rfl⟩
      exact (branch_reading c m false).1
    · beta_reduce
      split_ifs with ho
      · refine ⟨⟨subset_rfl, ?_⟩, fun _ => trivial⟩
        rintro _ ⟨⟨c, m, rfl⟩, h⟩
        obtain rfl := (branch_reading c m false).2.1 ((iff_of_eq h).2 ho)
        exact (main_reading m).1
      · trivial
    · beta_reduce
      split_ifs with ho
      · rintro o' _ ⟨⟨⟨c, m, rfl⟩, h⟩, rfl⟩
        obtain rfl := (branch_reading c m false).2.1 ((iff_of_eq h).2 ho)
        exact (mainStuck_iff _ _ _ _).2 (main_reading m).2
      · rintro _ ⟨⟨c, m, rfl⟩, h⟩
        have := mt (branch_reading c m false).2.2 fun hj => ho ((iff_of_eq h).1 hj)
        simpa [case] using this

theorem main_or_stuck_not_settleable :
    Inseparable (readAfter Joined) (allowed _ (Joined (0, 2)) (T, {x | ∃ m k, x = case true m k}))
      {x | ∃ m k, x = case true m k} ∧
      ∀ n, ¬ SettleableByResets (fun x (y : Option Prop) => y.elim (3 ∈ x.2) (MainStuck x)) Joined (Joined (0, 2)) T n
        {x | ∃ m k, x = case true m k} := by
  classical
  have hs := inseparable_of_agree_off (T := T) (Q := Joined (0, 2)) (Γ := {x | ∃ m k, x = case true m k})
    Ident.symCl_isConsequence ring (D := {0, 3}) joined_congr
    (by
      -- the valve `3` may be stuck shut, so both valves of the main are open, and every point is joined to the source
      rintro r - hr _ ⟨m, k, rfl⟩
      have h := (joined_iff_reached_mem _ _).1 (hr _ ⟨false, true, rfl⟩)
      have all (v : Fin 4) : Joined (0, v) (after r (case true m k)) := by
        rw [joined_iff_reached_mem]
        fin_cases v <;> cases m <;> simp [reached, mem_after, case] at h ⊢ <;> tauto
      rintro _ ⟨_, rfl | rfl, rfl⟩
      exacts [mk_mem_symCl_iff_reachable.2 (all 1), mk_mem_symCl_iff_reachable.2 ((all 3).symm.trans (all 2))])
    (by
      rintro r - - _ ⟨m, k, rfl⟩ _ ⟨m', k', rfl⟩
      exact Set.ext fun e => by fin_cases e <;> simp [mem_after, case])
  refine ⟨hs, fun n h => ?_⟩
  obtain ⟨_ | y, hy⟩ := h.mem_mentionSome subset_rfl hs
  · simpa [case] using hy _ ⟨false, false, rfl⟩
  · have h1 := (mainStuck_iff _ _ _ _).1 (hy _ ⟨true, false, rfl⟩)
    have h2 := (mainStuck_iff _ _ _ _).1 (hy _ ⟨false, false, rfl⟩)
    simp_all

theorem separate_not_joint {A : Set (Fin 4)} (hA : A ⊆ {1, 2}) :
    (Joined (0, 3) (A ∪ {0}) ↔ Joined (0, 3) A) ∧ (Joined (0, 3) (A ∪ {3}) ↔ Joined (0, 3) A) ∧
      (Joined (0, 3) (A ∪ {0, 3}) ↔ Joined (0, 3) A ∨ 1 ∈ A) := by
  classical
  have h0 : (0 : Fin 4) ∉ A := fun h => by simpa using hA h
  have h3 : (3 : Fin 4) ∉ A := fun h => by simpa using hA h
  simp only [joined_iff_reached_mem]
  simp [reached, h0, h3]

/-- The valve `3` is commanded open, and then the valve `0` shut. -/
def move (k : ℕ) : Bool × Fin 4 := if k = 0 then (true, 3) else (false, 0)

theorem moved_if_position_seen :
    (∀ S, Course move 2 S → S 0 = {0, 1, 2} →
      (∀ k ≤ 1, ∀ p, Joined p (S k)) ∧ (3 ∈ S 1 → Joined (0, 2) (S 2))) ∧
      ∃ S, Course move 2 S ∧ S 0 = {0, 1, 2} ∧ ¬ Joined (0, 2) (S 2) := by
  classical
  constructor
  · intro S hS h0
    have h1 : {0, 1, 2} ⊆ S 1 := by
      intro e he
      rcases hS 0 (by omega) with h | h <;> rw [zero_add, h0] at h <;> rw [h]
      exacts [he, Set.mem_insert_of_mem _ he]
    refine ⟨fun k hk p => ?_, fun h3 => ?_⟩
    · have hA : {0, 1, 2} ⊆ S k := by
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        exacts [h0.ge, h1]
      have all (v : Fin 4) : Joined (0, v) (S k) := by
        rw [joined_iff_reached_mem]
        fin_cases v <;> simp [reached, hA (by simp : (0 : Fin 4) ∈ _), hA (by simp : (1 : Fin 4) ∈ _),
          hA (by simp : (2 : Fin 4) ∈ _)]
      exact (all p.1).symm.trans (all p.2)
    have keep {e : Fin 4} (he : e ∈ S 1) (hne : e ≠ 0) : e ∈ S 2 := by
      rcases hS 1 (by omega) with h | h
      · exact h ▸ he
      · exact h ▸ mem_edit.2 (.inr ⟨hne, he⟩)
    rw [joined_iff_reached_mem]
    simp [reached, keep (h1 (by simp : (2 : Fin 4) ∈ _)) (by decide), keep h3 (by decide)]
  · refine ⟨fun k => if k ≤ 1 then {0, 1, 2} else {1, 2}, fun k hk => ?_, by simp, ?_⟩
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact .inl (by simp)
      · refine .inr (Set.ext fun e => ?_)
        fin_cases e <;> simp [move, mem_edit]
    · rw [joined_iff_reached_mem]
      simp [reached]

end Cascade.Inquiry.DisturbingTests.RingMain
