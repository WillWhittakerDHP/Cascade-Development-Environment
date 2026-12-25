import CascadeMemory.Dynamics.FutureEquivalence.EdgeDeletion

/-!
# Connected components when links are united or one is deleted

The component partition of a union of link sets is the join of their component partitions (`reachableSetoid_sup`).  The
partition refines an equivalence relation exactly when linked vertices are equivalent (`reachableSetoid_le_iff`), and
every equivalence relation is the component partition of its own graph (`reachableSetoid_fromRel`).  The partition of
an intersection of link sets need not be the common refinement of the partitions (`reachableSetoid_inf_ne`).  Deleting
an edge changes the partition exactly if the edge is present and is a bridge (`reachable_deleteEdges_eq_iff`), so one
deletion can separate two graphs with equal components only if it removes a bridge of at least one of them
(`bridge_of_deletion_separates`).  Removing a bridge of both may split the common component in two different ways
(`common_bridge_splits_differently`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence.EdgeDeletion

open SimpleGraph

theorem reachableSetoid_sup {V : Type} (G K : SimpleGraph V) :
    (G ⊔ K).reachableSetoid = G.reachableSetoid ⊔ K.reachableSetoid := by
  refine le_antisymm (fun x y h => ?_) (sup_le (fun _ _ h => h.mono le_sup_left) fun _ _ h => h.mono le_sup_right)
  induction (reachable_sup_iff G K x y).1 h with
  | refl => exact Setoid.refl' _ x
  | tail _ e ih =>
    exact Setoid.trans' _ (ih ((reachable_sup_iff G K _ _).2 ‹_›))
      (e.elim (fun e => le_sup_left (a := G.reachableSetoid) e)
      fun e => le_sup_right (b := K.reachableSetoid) e.reachable)

variable {V : Type*}

theorem reachableSetoid_le_iff (G : SimpleGraph V) (r : Setoid V) : G.reachableSetoid ≤ r ↔ G ≤ fromRel r := by
  constructor
  · exact fun h x y e => (fromRel_adj _ _ _).2 ⟨e.ne, .inl (h e.reachable)⟩
  · rintro h x y ⟨p⟩
    induction p with
    | nil => exact r.refl' _
    | cons e _ ih => exact r.trans' (((fromRel_adj _ _ _).1 (h e)).2.elim id r.symm') ih

theorem reachableSetoid_fromRel (r : Setoid V) : (fromRel r).reachableSetoid = r :=
  le_antisymm ((reachableSetoid_le_iff _ _).2 le_rfl) fun x y h => by
    by_cases e : x = y
    · exact e ▸ Reachable.refl x
    · exact Adj.reachable ((fromRel_adj _ _ _).2 ⟨e, .inl h⟩)

theorem reachableSetoid_inf_ne : ∃ G K : SimpleGraph (Fin 3),
    (G ⊓ K).reachableSetoid ≠ G.reachableSetoid ⊓ K.reachableSetoid := by
  let G : SimpleGraph (Fin 3) := fromEdgeSet {s(0, 1)}
  let K : SimpleGraph (Fin 3) := fromEdgeSet {s(0, 2), s(1, 2)}
  refine ⟨G, K, fun h => ?_⟩
  have h2 : K.Reachable 0 1 :=
    (show K.Adj 0 2 by simp [K]).reachable.trans (show K.Adj 2 1 by simp [K, Sym2.eq_swap]).reachable
  have h1 : (G ⊓ K).reachableSetoid 0 1 := h ▸ ⟨(show G.Adj 0 1 by simp [G]).reachable, h2⟩
  have hb : G ⊓ K = ⊥ := by
    ext x y; fin_cases x <;> fin_cases y <;> simp [G, K]
  rw [hb] at h1
  exact absurd (reachable_bot.1 h1) (by decide)

theorem reachable_deleteEdges_eq_iff (G : SimpleGraph V) (e : Sym2 V) :
    (G.deleteEdges {e}).Reachable = G.Reachable ↔ (e ∈ G.edgeSet → ¬ G.IsBridge e) := by
  constructor
  · induction e with | h u v =>
    exact fun h he hb => hb (h ▸ Adj.reachable he)
  · intro h
    by_cases he : e ∈ G.edgeSet
    · exact funext₂ fun u v => propext
        ⟨fun r => r.mono (deleteEdges_le _), fun r => r.reachable_deleteEdges_of_not_isBridge (h he)⟩
    · rw [deleteEdges_eq_self.2 (Set.disjoint_singleton_right.2 he)]

theorem bridge_of_deletion_separates {G H : SimpleGraph V} {e : Sym2 V} (h : G.Reachable = H.Reachable)
    (hne : (G.deleteEdges {e}).Reachable ≠ (H.deleteEdges {e}).Reachable) :
    (e ∈ G.edgeSet ∧ G.IsBridge e) ∨ (e ∈ H.edgeSet ∧ H.IsBridge e) := by
  by_contra hb
  rw [not_or, not_and, not_and] at hb
  exact hne (((reachable_deleteEdges_eq_iff G e).2 hb.1).trans
    (h.trans ((reachable_deleteEdges_eq_iff H e).2 hb.2).symm))

open Examples.ChainTriangle in
theorem common_bridge_splits_differently :
    let star : SimpleGraph (Fin 3) := fromEdgeSet {s(0, 1), s(0, 2)}
    chain.Reachable = star.Reachable ∧ chain.IsBridge s(0, 1) ∧ star.IsBridge s(0, 1) ∧
      (chain.deleteEdges {s(0, 1)}).Reachable 1 2 ∧ ¬ (star.deleteEdges {s(0, 1)}).Reachable 1 2 := by
  intro star
  have alone : ∀ {K : SimpleGraph (Fin 3)} {u v}, u ≠ v → (∀ w, ¬ K.Adj u w) → ¬ K.Reachable u v := by
    rintro K u v hne h ⟨_ | ⟨a, _⟩⟩
    exacts [hne rfl, h _ a]
  have star0 : ∀ x, star.Reachable 0 x := fun x => by
    fin_cases x
    exacts [.rfl, Adj.reachable (by simp [star]), Adj.reachable (by simp [star])]
  refine ⟨funext₂ fun u v => propext (iff_of_true (chain_connected u v) ((star0 u).symm.trans (star0 v))),
    alone (by decide) fun w => ?_, fun h => alone (by decide) (fun w => ?_) h.symm, Adj.reachable (by simp [chain]),
    alone (by decide) fun w => ?_⟩ <;> fin_cases w <;> simp [star, chain]

end Cascade.Dynamics.FutureEquivalence.EdgeDeletion
