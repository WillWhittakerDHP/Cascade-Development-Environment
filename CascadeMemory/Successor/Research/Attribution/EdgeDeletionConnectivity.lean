import Mathlib

/-!
# Future connectivity under edge deletion recovers the edge set

Card fw794ta5 (B3-A07).  Simple graphs on a fixed finite labelled vertex type `V`; the observation is
the reachability relation (equivalently the connected-component partition); an operation deletes one
candidate edge (absent edges allowed); a word is a finite list of deletions applied in order.

* `run_adj`: the graph after a word is `G` with the word's edges removed.
* `future_eq_iff`: two graphs give identical observations after every deletion word iff they are equal.
  The word for a pair `{u,v}` deletes every other possible edge (`isolating_word`).
* `reachable_sup_determined`, `additions_preserve`: under additions, present reachability is sufficient
  (reachability of `G ⊔ K` depends only on reachability of `G` and on `K`).
* `ChainTriangle.*`: the three-vertex chain and triangle have equal present reachability, and deleting
  `{0,1}` separates them.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.EdgeDeletion

open SimpleGraph

variable {V : Type}

/-- Apply a word of single-edge deletions, in order. -/
def run (G : SimpleGraph V) : List (Sym2 V) → SimpleGraph V
  | [] => G
  | e :: w => run (G.deleteEdges {e}) w

theorem run_adj (G : SimpleGraph V) (w : List (Sym2 V)) (x y : V) :
    (run G w).Adj x y ↔ G.Adj x y ∧ s(x, y) ∉ w := by
  induction w generalizing G with
  | nil => simp [run]
  | cons e w ih =>
    rw [run, ih, deleteEdges_adj]
    simp only [Set.mem_singleton_iff, List.mem_cons, not_or]
    tauto

/-- The observation after a word: reachability. -/
def obsAfter (G : SimpleGraph V) (w : List (Sym2 V)) : V → V → Prop := (run G w).Reachable

/-- In a graph whose only possible edge is `{u,v}` (`u ≠ v`), `u` reaches `v` iff that edge is present. -/
theorem reachable_single_edge (H : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (honly : ∀ x y, H.Adj x y → s(x, y) = s(u, v)) : H.Reachable u v ↔ H.Adj u v := by
  constructor
  · rintro ⟨p⟩
    cases p with
    | nil => exact absurd rfl huv
    | cons h _ =>
      have e := honly _ _ h
      rw [Sym2.eq_iff] at e
      rcases e with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · exact h
      · exact absurd rfl huv
  · exact fun h => h.reachable

variable [Fintype V] [DecidableEq V]

/-- The word deleting every possible edge except `{u,v}`. -/
noncomputable def isolating_word (u v : V) : List (Sym2 V) :=
  (Finset.univ.filter (fun e : Sym2 V => e ≠ s(u, v))).toList

theorem run_isolating_adj (G : SimpleGraph V) (u v x y : V) :
    (run G (isolating_word u v)).Adj x y ↔ G.Adj x y ∧ s(x, y) = s(u, v) := by
  rw [run_adj]
  simp only [isolating_word, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
    ne_eq, not_not]

theorem reachable_isolating (G : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    obsAfter G (isolating_word u v) u v ↔ G.Adj u v := by
  unfold obsAfter
  rw [reachable_single_edge _ huv (fun x y h => ((run_isolating_adj G u v x y).1 h).2),
    run_isolating_adj]
  simp

/-- **Future connectivity under deletion is injective on edge sets.** -/
theorem future_eq_iff (G H : SimpleGraph V) :
    (∀ w : List (Sym2 V), obsAfter G w = obsAfter H w) ↔ G = H := by
  constructor
  · intro h
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [← reachable_isolating G hxy, ← reachable_isolating H hxy, h]
  · rintro rfl _; rfl

end RR18.EdgeDeletion

namespace RR18.EdgeDeletion

open SimpleGraph

variable {V : Type}

/-- **Under additions present reachability suffices**: reachability in `G ⊔ K` is the reflexive-transitive
closure of `G`-reachability together with `K`-adjacency. -/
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

/-- Sequential single-edge additions. -/
def runAdd (G : SimpleGraph V) : List (Sym2 V) → SimpleGraph V
  | [] => G
  | e :: w => runAdd (G ⊔ fromEdgeSet {e}) w

/-- **Equal present reachability stays equal after every word of additions.** -/
theorem additions_future_eq (G H : SimpleGraph V) (h : G.Reachable = H.Reachable)
    (w : List (Sym2 V)) : (runAdd G w).Reachable = (runAdd H w).Reachable := by
  induction w generalizing G H with
  | nil => exact h
  | cons e w ih => exact ih _ _ (additions_preserve G H _ h)

/-! ## The chain and the triangle -/

namespace ChainTriangle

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

/-- Same present observation. -/
theorem same_present : chain.Reachable = triangle.Reachable := by
  ext x y; exact ⟨fun _ => triangle_connected x y, fun _ => chain_connected x y⟩

/-- Deleting `{0,1}` disconnects `0` from `1` in the chain only. -/
theorem deletion_separates :
    ¬ obsAfter chain [s(0, 1)] 0 1 ∧ obsAfter triangle [s(0, 1)] 0 1 := by
  constructor
  · have hno : ∀ y : Fin 3, ¬ (run chain [s(0, 1)]).Adj 0 y := by
      intro y
      rw [run_adj]
      fin_cases y <;> simp [chain]
    rintro ⟨p⟩
    cases p with
    | cons h _ => exact hno _ h
  · unfold obsAfter
    have h02 : (run triangle [s(0, 1)]).Adj 0 2 := by
      rw [run_adj]; simp [triangle]
    have h21 : (run triangle [s(0, 1)]).Adj 2 1 := by
      rw [run_adj]; simp [triangle]
    exact h02.reachable.trans h21.reachable

end ChainTriangle

end RR18.EdgeDeletion
