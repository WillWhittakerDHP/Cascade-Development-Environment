/-
Ground for counts-under-deletion, counts-only@2 (CE-24).  Lab-track evidence SPECIFIC to one updater.

Direction of dependency: this file imports general theory (Mathlib's Finset); nothing in Cascade or Mathlib imports
it.  It proves facts about a Lean MODEL (`shortcut`) of the update rule in alternatives/counts-only/v2.py.  That the
model matches the Python code is an assumption checked only by reading and by the trial's runs: this proof does not
verify the executable alternative.

* `shortcut_exact_of_mem`: under the precondition that the deleted pair is present, decrementing the count at its
  x gives exactly the count of the family after the deletion (demand counts-after-present-deletions).
* `shortcut_wrong_without_presence`: without the precondition the rule is wrong, on the trial's minimal witness
  {(0,1)} with the request delete (0,0) (demand counts-after-deletions; counts-only@1's failure).
-/
import Mathlib.Data.Finset.Card

namespace CascadeLab.Trials.CountsUnderDeletion

/-- The reference count at `x`: the number of pairs of `G` whose first coordinate is `x`. -/
def count (G : Finset (ℕ × ℕ)) (x : ℕ) : ℕ := (G.filter (fun p => p.1 = x)).card

/-- Model of counts-only's update: given only the request `p`, decrement the count at `p.1`. -/
def shortcut (c : ℕ → ℕ) (p : ℕ × ℕ) : ℕ → ℕ := fun x => if p.1 = x then c x - 1 else c x

theorem shortcut_exact_of_mem (G : Finset (ℕ × ℕ)) (p : ℕ × ℕ) (h : p ∈ G) (x : ℕ) :
    count (G.erase p) x = shortcut (count G) p x := by
  unfold count shortcut
  rw [Finset.filter_erase]
  split_ifs with hx
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨h, hx⟩)]
  · have hn : p ∉ G.filter (fun q => q.1 = x) := fun hm => hx (Finset.mem_filter.1 hm).2
    beta_reduce
    rw [Finset.erase_eq_of_notMem hn]

theorem shortcut_wrong_without_presence :
    count (({(0, 1)} : Finset (ℕ × ℕ)).erase (0, 0)) 0 ≠ shortcut (count {(0, 1)}) (0, 0) 0 := by
  decide

end CascadeLab.Trials.CountsUnderDeletion
