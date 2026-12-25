import CascadeMemory.RankedRuns.ChangeVersusError.Threshold

/-!
# Two reports: which change, and the threshold when staying is not free

* `which_change_open`: with two parts, both off at first and at least one on later, a change of either part alone is
  most plausible.
* `changed_mostPlausible_staying_dear`: when staying is not free, "changed" can be among the most plausible although the
  cheapest reconciling change costs more than either error, so `changed_mostPlausible_iff_of_refl` needs `c w w = 0`.
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.TwoReport

theorem which_change_open :
    best (law fun a b : Bool × Bool => (if a.1 = b.1 then 0 else 1) + if a.2 = b.2 then 0 else 1)
      (reports {(false, false)} {w | w.1 = true ∨ w.2 = true} 2 2) =
      {run2 (false, false) (true, false), run2 (false, false) (false, true)} := by
  have hφ (w : Bool × Bool) : w ∈ {w : Bool × Bool | w.1 = true ∨ w.2 = true} ↔ w.1 = true ∨ w.2 = true := ⟨id, id⟩
  ext h
  rw [best, Set.mem_ofPred_eq]
  simp only [rank, stepCost, pen, law, reports, Fintype.sum_bool, Fin.sum_univ_one, Set.mem_singleton_iff,
    Set.mem_insert_iff, run2, hφ]
  revert h; decide

theorem changed_mostPlausible_staying_dear :
    let c (x : ℕ∞) (a b : Bool) : ℕ∞ := if a = true ∧ b = false then x else 10
    (∃ h, MostPlausible (law (c 10)) (reports {false} {true} 1 1) h ∅) ∧
      ¬ ∃ h, MostPlausible (law (c 0)) (reports {false} {true} 1 1) h ∅ := by
  have hg (c : Bool → Bool → ℕ∞) (a b : Bool) : gap c {a} {b} = c a b :=
    le_antisymm (gap_le rfl rfl) (le_iInf fun p => by rw [show p.1.1 = a from p.2.1, show p.1.2 = b from p.2.2])
  simp only [changed_mostPlausible_iff, Bool.compl_singleton, hg]
  constructor
  · refine ⟨⟨_, rfl, _, rfl, trivial⟩, ?_⟩; simp
  · rintro ⟨-, -, -, h⟩; revert h; simp; decide

end Cascade.RankedRuns.TwoReport
