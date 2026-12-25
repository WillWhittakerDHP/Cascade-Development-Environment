import CascadeMemory.Support.Additivity.FaultModes

/-!
# Grounds about different moments

A case is a history: the set of moments at which a state holds.  Ground `g` says that the state holds at the moment
`τ g`.  Under the condition that the state at a moment of `D` implies the state at `t`, the state at `t` is established
under the bound `k` iff more than `k` producers report on `t` or on a moment of `D` (`established_dated_iff`).  For
`D = ∅` only the reports on `t` count.
-/

set_option autoImplicit false

namespace Cascade.Support.Additivity

open Finset Classical

theorem established_dated_iff {G U I : Type*} (u : G → U) (τ : G → I) (t : I) (D : Set I) (k : ℕ) (T : Finset G) :
    Established (fun g => {h : I → Prop | h (τ g)}) u {h | h t} k T (fun h _ => ∀ s ∈ D, h s → h t) ↔
      k < #({g ∈ T | τ g = t ∨ τ g ∈ D}.image u) := by
  rw [established_iff_lt_leastFaults fun _ _ _ _ h => h]
  constructor
  · intro H
    refine (H (fun s => ¬ (s = t ∨ s ∈ D)) (by simp) fun s hs h => (h (.inr hs)).elim).trans_eq ?_
    congr 1; ext v; simp [mem_leastFaults, and_assoc, or_iff_not_imp_left]
  · intro H h ht hD
    refine H.trans_le (card_le_card (image_subset_iff.2 fun g hg => ?_))
    obtain ⟨hg, e | hs⟩ := mem_filter.1 hg
    · exact mem_leastFaults.2 ⟨g, hg, fun hm => ht (e ▸ hm), rfl⟩
    · exact mem_leastFaults.2 ⟨g, hg, fun hm => ht (hD _ hs hm), rfl⟩

end Cascade.Support.Additivity
