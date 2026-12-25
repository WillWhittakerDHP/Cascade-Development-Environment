import CascadeMemory.Withdrawal.Ledgers.EntryLedgers
import Mathlib

/-!
# Connectivity under deletions and additions of edges

Simple graphs on a fixed labelled vertex type `V`; the observation is
the reachability relation (equivalently the connected-component partition); an operation deletes one
candidate edge (absent edges allowed); a word is a finite list of deletions applied in order.  Future equivalence is
`Withdrawal.Ledgers.EntryLedger.Fut` for these operations.

* `run_adj`: the graph after a word is `G` with the word's edges removed.
  With finitely many vertices, two graphs are future equivalent under deletions iff they are equal
  (`NamedEdits.fut_deletions_iff`).
* `reachable_sup_iff`, `additions_future_eq`: reachability of `G ⊔ K` depends only on reachability of `G` and on `K`,
  so graphs with equal reachability stay so under additions.
* `Examples.ChainTriangle`: the three-vertex chain and triangle have equal present reachability, and deleting
  `{0,1}` separates them.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Cascade.Dynamics.FutureEquivalence.EdgeDeletion

open SimpleGraph
open Withdrawal.Ledgers.EntryLedger (runOps runOps_nil runOps_cons Fut le_fut)

variable {V : Type}

/-- Apply a word of single-edge deletions, in order. -/
abbrev run (G : SimpleGraph V) (w : List (Sym2 V)) : SimpleGraph V := runOps (fun G e => G.deleteEdges {e}) G w

theorem run_adj (G : SimpleGraph V) (w : List (Sym2 V)) (x y : V) :
    (run G w).Adj x y ↔ G.Adj x y ∧ s(x, y) ∉ w := by
  induction w generalizing G with
  | nil => simp [runOps_nil]
  | cons e w ih =>
    rw [run, runOps_cons, ih, deleteEdges_adj]
    simp only [Set.mem_singleton_iff, List.mem_cons, not_or]
    tauto

theorem reachable_sup_iff (G K : SimpleGraph V) (x y : V) :
    (G ⊔ K).Reachable x y ↔ Relation.ReflTransGen (fun a b => G.Reachable a b ∨ K.Adj a b) x y := by
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih =>
      refine ih.tail ?_
      rcases (sup_adj G K _ _).1 hab with h' | h'
      · exact Or.inl h'.reachable
      · exact Or.inr h'
  · intro h
    induction h with
    | refl => exact Reachable.refl _
    | tail _ hbc ih =>
      refine ih.trans ?_
      rcases hbc with h | h
      · exact h.mono le_sup_left
      · exact (show (G ⊔ K).Adj _ _ from (sup_adj G K _ _).2 (Or.inr h)).reachable

theorem additions_preserve (G H K : SimpleGraph V) (h : G.Reachable = H.Reachable) :
    (G ⊔ K).Reachable = (H ⊔ K).Reachable := by
  ext x y
  rw [reachable_sup_iff, reachable_sup_iff, h]

theorem additions_future_eq {G H : SimpleGraph V} (h : G.Reachable = H.Reachable) :
    Fut (fun G e => G ⊔ fromEdgeSet {e}) SimpleGraph.Reachable Set.univ G H :=
  le_fut (fun G H => G.Reachable = H.Reachable) (fun _ _ => id) (fun _ _ _ _ => additions_preserve _ _ _) h

/-! ## The chain and the triangle -/

namespace Examples.ChainTriangle

def chain : SimpleGraph (Fin 3) := fromEdgeSet {s(0, 1), s(1, 2)}
def triangle : SimpleGraph (Fin 3) := fromEdgeSet {s(0, 1), s(1, 2), s(0, 2)}

theorem chain_connected (x y : Fin 3) : chain.Reachable x y := by
  have h01 : chain.Reachable 0 1 := Adj.reachable (by simp [chain])
  have h12 : chain.Reachable 1 2 := Adj.reachable (by simp [chain])
  fin_cases x <;> fin_cases y
  all_goals first
    | exact Reachable.refl _
    | exact h01 | exact h12 | exact h01.symm | exact h12.symm
    | exact h01.trans h12 | exact (h01.trans h12).symm

theorem triangle_connected (x y : Fin 3) : triangle.Reachable x y := by
  have h01 : triangle.Reachable 0 1 := Adj.reachable (by simp [triangle])
  have h12 : triangle.Reachable 1 2 := Adj.reachable (by simp [triangle])
  fin_cases x <;> fin_cases y
  all_goals first
    | exact Reachable.refl _
    | exact h01 | exact h12 | exact h01.symm | exact h12.symm
    | exact h01.trans h12 | exact (h01.trans h12).symm

theorem same_present : chain.Reachable = triangle.Reachable := by
  ext x y; exact ⟨fun _ => triangle_connected x y, fun _ => chain_connected x y⟩

theorem deletion_separates :
    ¬ (run chain [s(0, 1)]).Reachable 0 1 ∧ (run triangle [s(0, 1)]).Reachable 0 1 := by
  constructor
  · have hno : ∀ y : Fin 3, ¬ (run chain [s(0, 1)]).Adj 0 y := by
      intro y
      rw [run_adj]
      fin_cases y <;> simp [chain]
    rintro ⟨p⟩
    cases p with
    | cons h _ => exact hno _ h
  · have h02 : (run triangle [s(0, 1)]).Adj 0 2 := by
      rw [run_adj]; simp [triangle]
    have h21 : (run triangle [s(0, 1)]).Adj 2 1 := by
      rw [run_adj]; simp [triangle]
    exact h02.reachable.trans h21.reachable

end Examples.ChainTriangle

end Cascade.Dynamics.FutureEquivalence.EdgeDeletion
