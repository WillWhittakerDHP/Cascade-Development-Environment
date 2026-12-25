import CascadeMemory.ChoiceSystem.Predecessor.NestedKernel

/-!
# Reaching and returning along a map of states

A map `d` of states whose preimage commutes with the two predecessors carries the kernel `V` back to the kernel
(`V_eq_preimage_of_comm`).  It also carries back the states that can force a target (`lfp_toward_eq_preimage`) and those
that can force infinitely many visits to it (`recur_eq_preimage`).  Both rest on one fact about fixed points: a map
between complete lattices that intertwines two monotone operators and preserves all suprema carries the least fixed
point to the least (`lfp_eq_of_comm`), and one that preserves all infima the greatest to the greatest
(`gfp_eq_of_comm`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Predecessor

section FixedPoints

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β] {l u : α → β} {h : β → α}

theorem lfp_eq_of_comm (hu : GaloisConnection h u) (F : α →o α) (G : β →o β) (e : ∀ b, F (h b) = h (G b)) :
    F.lfp = h G.lfp := by
  refine le_antisymm (F.lfp_le ?_) (hu.le_iff_le.2 (G.lfp_le (hu.le_iff_le.1 ?_)))
  · rw [e, G.map_lfp]
  · rw [← e]
    exact (F.mono (hu.l_u_le _)).trans F.map_lfp.le

theorem gfp_eq_of_comm (hl : GaloisConnection l h) (F : α →o α) (G : β →o β) (e : ∀ b, F (h b) = h (G b)) :
    F.gfp = h G.gfp := by
  refine le_antisymm (hl.le_iff_le.1 (G.le_gfp (hl.le_iff_le.2 ?_))) (F.le_gfp ?_)
  · rw [← e]
    exact F.map_gfp.ge.trans (F.mono (hl.le_u_l _))
  · rw [e, G.map_gfp]

end FixedPoints

variable {S T C D : Type} {M : ChoiceSys S C} {N : ChoiceSys T D}

theorem lfp_toward_eq_preimage (d : S → T) (h : ∀ A, P M (d ⁻¹' A) = d ⁻¹' P N A) (A : Set T) :
    (toward M (d ⁻¹' A)).lfp = d ⁻¹' (toward N A).lfp :=
  lfp_eq_of_comm (u := Set.kernImage d) Set.preimage_kernImage _ _ fun Y => by
    change d ⁻¹' A ∪ P M (d ⁻¹' Y) = d ⁻¹' (A ∪ P N Y)
    rw [h, Set.preimage_union]

theorem recur_eq_preimage (d : S → T) (h : ∀ A, P M (d ⁻¹' A) = d ⁻¹' P N A) (G : Set T) :
    recur M (d ⁻¹' G) = d ⁻¹' recur N G :=
  gfp_eq_of_comm (l := Set.image d) (fun _ _ => Set.image_subset_iff) _ _ fun X => by
    change (toward M (d ⁻¹' G ∩ P M (d ⁻¹' X))).lfp = d ⁻¹' (toward N (G ∩ P N X)).lfp
    rw [h, ← Set.preimage_inter, lfp_toward_eq_preimage d h]

end Cascade.ChoiceSystem.Predecessor
