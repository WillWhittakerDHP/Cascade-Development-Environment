import CascadeMemory.Form.LeafClaim.PortionFormulas

/-!
# A route can supply the witness of a feature question

Point `1` is settled and has no parts; the open run `2` may be empty.  The premise "`1` reaches `2`" reads no feature
and is compatible with either feature premise below, yet with it the field shrinks.  "Every leaf of `2` has the
feature" and "`1` reaches `2`" each leave open whether some leaf of `2` has it; together they force yes
(`some_leaf_fields`).  "Every leaf of `1` has the feature" quantifies only over `1`, whose presence the route cannot
change; the question whether all leaves of `2` have the feature and all lack it, which is whether `2` is empty, still
loses its yes (`empty_run_fields`).
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.OptionalWitness

open _root_.Form _root_.Form.Pres PortionFormulas

/-- A settled point `1` and an open run `2` of unsettled existence. -/
def P : Pres := ⟨[1, 2], [], [2], [], [2], [], [(1, 2)], []⟩

/-- Every leaf of `x` has feature `0`. -/
def every (x : ℕ) : QF := .alls x (.feat 0)

/-- Point `1` is connected to the run `2`. -/
def feeds : QF := .route [1] [2] 1

/-- The run empty (`false`), or with one leaf fed by the point. -/
def run (b : Bool) : Comp :=
  ⟨if b then [1, 100] else [1], fun a => if a = 1 then some 1 else some 2, if b then [(1, 100)] else []⟩

theorem run_completes (b : Bool) : P.Completes (run b) := (P.completesB_iff _).1 (by revert b; decide)

private theorem fed (w : LVal) : feeds.holds P (run true) w :=
  (P.ansB_iff (run_completes true) _ _ _).1 (by decide)

private theorem occupied {G : Comp} {w : LVal} (hG : P.Completes G) (h : feeds.holds P G w) :
    ∃ l ∈ G.leaves, P.den G 2 l := by
  obtain ⟨a, c, k, -, ⟨y, hy, hd⟩, h1, -, hw⟩ := h
  obtain rfl : y = 2 := by simpa using hy
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, hm⟩ := hw.dst_mem
  exact ⟨c, (hG.edges _ hm).2, hd⟩

theorem some_leaf_fields :
    qField P (every 2) (.exs 2 (.feat 0)) = Set.univ ∧ qField P feeds (.exs 2 (.feat 0)) = Set.univ ∧
      qField P (.and (every 2) feeds) (.exs 2 (.feat 0)) = {true} := by
  refine ⟨Set.eq_univ_of_forall fun b => ⟨run b, fun _ _ => true, run_completes b, fun _ _ _ => rfl, ?_⟩,
    Set.eq_univ_of_forall fun b => ⟨run true, fun _ _ => b, run_completes true, fed _, ?_⟩,
    Set.ext fun b => ⟨?_, ?_⟩⟩
  · simp only [QF.holds, LF.holds, ← denB_iff]; revert b; decide
  · simp only [QF.holds, LF.holds, ← denB_iff]; revert b; decide
  · rintro ⟨G, w, hG, ⟨ha, hf⟩, hb⟩
    obtain ⟨l, hl, hd⟩ := occupied hG hf
    exact hb.1 ⟨l, hl, hd, ha l hl hd⟩
  · rintro rfl
    refine ⟨run true, fun _ _ => true, run_completes true, ⟨fun _ _ _ => rfl, fed _⟩, ?_⟩
    simp only [QF.holds, LF.holds, ← denB_iff]; decide

theorem empty_run_fields :
    qField P (every 1) (.and (every 2) (.alls 2 (.not (.feat 0)))) = Set.univ ∧
      qField P (.and (every 1) feeds) (.and (every 2) (.alls 2 (.not (.feat 0)))) = {false} := by
  refine ⟨Set.eq_univ_of_forall fun b => ⟨run !b, fun _ _ => true, run_completes _, fun _ _ _ => rfl, ?_⟩,
    Set.ext fun b => ⟨?_, ?_⟩⟩
  · simp only [every, QF.holds, LF.holds, ← denB_iff]; revert b; decide
  · rintro ⟨G, w, hG, ⟨-, hf⟩, hb⟩
    obtain ⟨l, hl, hd⟩ := occupied hG hf
    exact Bool.eq_false_iff.2 fun h => (hb.2 h).2 l hl hd ((hb.2 h).1 l hl hd)
  · rintro rfl
    refine ⟨run true, fun _ _ => true, run_completes true, ⟨fun _ _ _ => rfl, fed _⟩, ?_⟩
    simp only [every, QF.holds, LF.holds, ← denB_iff]; decide

end Cascade.Form.LeafClaim.OptionalWitness
