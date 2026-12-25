import CascadeMemory.Support.Comparisons.PivotalComparisons
import CascadeMemory.Support.Relevance.DirectPaths

/-!
# Direct paths between upper sets

Over a finite order, let `Interval L H` be the upper sets between `L` and `H`, each read as a Boolean family with one
coordinate per element.  Any two of them are joined by a path inside the interval that changes one coordinate at a time
and only coordinates where the two differ (`directlyJoined_interval`).  So a coordinate that alone can change a decision
is found by such changes, and the comparisons a decision turns on are the ones that settle it (`settles_interval_iff`).
-/

set_option autoImplicit false

namespace Cascade.Support.Comparisons

open Set Relation Relevance Family.UpperSets.Boundary

variable {X : Type} [PartialOrder X] [Finite X] {L H : Set X}

theorem directlyJoined_interval :
    DirectlyJoined {x : X → Prop | {K | x K} ∈ Interval L H} := by
  intro x hx y hy
  set R : (X → Prop) → (X → Prop) → Prop := fun u v => {K | u K} ∈ Interval L H ∧ {K | v K} ∈ Interval L H ∧
     ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → u j = v j
  have sym : ∀ u v, R u v → R v u := fun u v ⟨a, b, i, c, h⟩ => ⟨b, a, i, c, fun j hj => (h j hj).symm⟩
  -- from a smaller to a larger member, changing only coordinates where `x` and `y` differ
  have up (U : Set X) (hU : U ∈ Interval L H) (W : Set X) (hW : W ∈ Interval L H) (hWU : W ⊆ U)
      (hd : ∀ K ∈ U, K ∉ W → x K ≠ y K) : ReflTransGen R (· ∈ W) (· ∈ U) := by
    induction hn : (U \ W).ncard generalizing W with
    | zero =>
      rw [hWU.antisymm (sdiff_eq_empty.1 ((ncard_eq_zero (toFinite _)).1 hn))]
    | succ n ih =>
      obtain ⟨K, hK⟩ := (toFinite (U \ W)).exists_maximal (nonempty_of_ncard_ne_zero (by omega))
      have hW' : insert K W ∈ Interval L H := by
        refine ⟨?_, hW.2.1.trans (subset_insert _ _), insert_subset (hU.2.2 hK.1.1) hW.2.2⟩
        rintro S T hle (rfl | hS)
        · by_cases hT : T ∈ W
          exacts [.inr hT, .inl ((hK.2 ⟨hU.1 hle hK.1.1, hT⟩ hle).antisymm hle)]
        · exact .inr (hW.1 hle hS)
      refine .head ⟨hW, hW', K, hd K hK.1.1 hK.1.2, fun j hj => ?_⟩
        (ih (insert K W) hW' (insert_subset hK.1.1 hWU) (fun T hT hTW => hd T hT fun h => hTW (.inr h)) ?_)
      · exact propext ⟨.inr, fun h => h.resolve_left hj⟩
      · rw [← union_singleton, ← sdiff_sdiff, ncard_sdiff_singleton_of_mem hK.1, hn, Nat.add_sub_cancel]
  have hI : {K | x K} ∩ {K | y K} ∈ Interval L H :=
    ⟨hx.1.inter hy.1, subset_inter hx.2.1 hy.2.1, inter_subset_left.trans hx.2.2⟩
  have h1 := up _ hx _ hI inter_subset_left fun K (a : x K) b (e : x K = y K) => b ⟨a, e.mp a⟩
  have h2 := up _ hy _ hI inter_subset_right fun K (a : y K) b (e : x K = y K) => b ⟨e.mpr a, a⟩
  have : Std.Symm R := ⟨sym⟩
  exact (Std.Symm.symm (r := ReflTransGen R) _ _ h1).trans h2

end Cascade.Support.Comparisons
