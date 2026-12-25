import CascadeMemory.Records.Determination.OverlapCycles

/-!
# The cycle condition on drops

Drops on the edges of a graph are the differences of values at its nodes iff they sum to zero around every cycle
(`OverlapCycles.exists_potential_iff_cycles`).  All drops with values in a nontrivial group are such differences iff the
graph has no cycles (`all_drops_potential_iff_acyclic`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

open Records.Determination.OverlapCycles

theorem all_drops_potential_iff_acyclic {V A : Type*} [AddCommGroup A] [Nontrivial A] {H : SimpleGraph V} :
    (∀ σ : V → V → A, (∀ u v, σ v u = -σ u v) → ∃ f : V → A, ∀ u v, H.Adj u v → σ u v = f v - f u) ↔ H.IsAcyclic := by
  classical
  refine ⟨fun h => ?_, fun h σ hσ => (exists_potential_iff_cycles σ hσ).2 fun u c hc => (h c hc).elim⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  rw [SimpleGraph.isBridge_iff]
  intro hr
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  -- the drop `a` on the one edge from `u` to `v`, and none elsewhere
  obtain ⟨f, hf⟩ := h (fun x y => (if x = u ∧ y = v then a else 0) - if y = u ∧ x = v then a else 0) (by simp)
  have key : ∀ {x y : V}, (H.deleteEdges {s(u, v)}).Walk x y → f x = f y := by
    intro x y p
    induction p with
    | nil => rfl
    | @cons x w _ e _ ih =>
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, not_or] at e
      have := hf x w e.1
      rw [if_neg e.2.1, if_neg fun h => e.2.2 h.symm, sub_zero] at this
      exact (sub_eq_zero.1 this.symm).symm.trans ih
  have := hf u v huv
  rw [if_pos ⟨rfl, rfl⟩, if_neg fun h => huv.ne h.2, sub_zero, key hr.some, sub_self] at this
  exact ha this

end Cascade.Assembly.Ports
