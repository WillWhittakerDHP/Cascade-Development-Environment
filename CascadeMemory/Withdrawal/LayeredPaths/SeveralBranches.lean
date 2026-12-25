import CascadeMemory.Withdrawal.LayeredPaths.AbsorbedBranches

/-!
# Several branches at one node

The path `L – M – R` of `AbsorbedBranches`, with a branch for every `i : ι` hanging off `M`.  The number of minimal
withdrawals is `card β ^ card ι` (`branch_minimal_encard`), where `β` is the set of values of a branch.  So on trees the
list grows exponentially with the number of branches although the path between the valves has two links, no node has
more than `max 3 (card β)` values, and every row has one blocker set.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.LayeredPaths.AbsorbedBranches

open Finset

variable {ι β : Type*}

/-- A whole of the tree under `W`: branch `i` has the value `w i`, and at `x = 2` this is blocked by the report
`(i, w i)`. -/
def BranchWhole (W : Finset (ι × β)) (l : Bool) (x : Fin 3) (r : Bool) (w : ι → β) : Prop :=
  tLM l x ∧ tMR x r ∧ ∀ i, x = 2 → (i, w i) ∈ W

def BranchAvail (W : Finset (ι × β)) : Prop := ∃ x w, BranchWhole W false x true w

theorem branch_separate [Nonempty β] :
    (∃ x r w, BranchWhole (∅ : Finset (ι × β)) false x r w) ∧ ∃ l x w, BranchWhole (∅ : Finset (ι × β)) l x true w :=
  ⟨⟨0, false, fun _ => Classical.arbitrary β, by simp [tLM], by simp [tMR], by simp⟩,
    true, 1, fun _ => Classical.arbitrary β, by simp [tLM], by simp [tMR], by simp⟩

theorem branchAvail_iff (W : Finset (ι × β)) : BranchAvail W ↔ ∃ w : ι → β, ∀ i, (i, w i) ∈ W := by
  simp [BranchAvail, BranchWhole, tLM, tMR, Fin.exists_fin_succ]

theorem branch_minimal_encard [Fintype ι] [Fintype β] :
    {W : Finset (ι × β) | Minimal BranchAvail W}.encard = (Fintype.card β ^ Fintype.card ι : ℕ) := by
  classical
  let graph (w : ι → β) : Finset (ι × β) := univ.image fun i => (i, w i)
  have le {w W} : graph w ⊆ W ↔ ∀ i, (i, w i) ∈ W := by simp [graph, image_subset_iff]
  have mem {w i b} : (i, b) ∈ graph w ↔ w i = b := by simp [graph]
  have inj {w w'} (h : graph w ⊆ graph w') : w = w' := funext fun i => (mem.1 (le.1 h i)).symm
  have : {W : Finset (ι × β) | Minimal BranchAvail W} = Set.range graph := by
    ext W
    constructor
    · rintro ⟨h, hmin⟩
      obtain ⟨w, hw⟩ := (branchAvail_iff W).1 h
      exact ⟨w, (le.2 hw).antisymm (hmin ((branchAvail_iff _).2 ⟨w, le.1 subset_rfl⟩) (le.2 hw))⟩
    · rintro ⟨w, rfl⟩
      refine ⟨(branchAvail_iff _).2 ⟨w, le.1 subset_rfl⟩, fun W' h h' => ?_⟩
      obtain ⟨w', hw'⟩ := (branchAvail_iff W').1 h
      exact inj ((le.2 hw').trans h') ▸ le.2 hw'
  have hg : Function.Injective graph := fun _ _ h => inj h.subset
  rw [this, hg.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fun]

end Cascade.Withdrawal.LayeredPaths.AbsorbedBranches
