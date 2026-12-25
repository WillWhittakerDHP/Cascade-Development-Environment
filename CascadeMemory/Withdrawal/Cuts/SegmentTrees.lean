import CascadeMemory.Withdrawal.Cuts.Composition
import Mathlib.Data.Set.Finite.Lattice

/-!
# Admission on trees of cuts

A whole on a tree of segments is a choice of one witness at every node that matches along the edges, and it violates
what its witnesses violate. The withdrawals admitting a value at the root are computed node by node from those of the
subtrees (`mem_message_node`), so a branch acts on the rest only through one family of withdrawals for each value at its
attachment. When every withdrawal admitting a value at the root of a subtree contains a minimal one, the minimal
withdrawals are computed from those of the subtrees too (`minSet_message_node`). This holds when every whole violates
finitely many requirements (`exists_minSet_message_of_finite`), for instance when each node has finitely many children
and each witness finitely many violations (`finite_wholes_node`, applied node by node). With infinitely many children,
finite violations at each witness do not suffice (`no_minimal_of_infinite_children`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Cuts.Composition

open Family.UpperSets.Boundary (minimals)
open Set

/-- A tree of segments. A witness `x` at a node has the value `inp x` toward the parent, the value `out i x` toward the
`i`-th child and the violations `viol x`. A requirement on an edge is placed at the child, whose witnesses can record
the parent's value in `inp`. -/
inductive SegmentTree (T C : Type) : Type 1
  | node {X ι : Type} (inp : X → T) (viol : X → Set C) (out : ι → X → T) (kids : ι → SegmentTree T C) : SegmentTree T C

namespace SegmentTree

variable {T C : Type}

/-- The wholes of a tree, as a side: families of witnesses that match along every edge, with the value toward the
parent of the root and the union of the violations. -/
def wholes : SegmentTree T C → Σ W : Type, (W → T) × (W → Set C)
  | node (X := X) inp viol out kids =>
    ⟨{w : X × ∀ i, (wholes (kids i)).1 // ∀ i, out i w.1 = (wholes (kids i)).2.1 (w.2 i)},
      fun w => inp w.1.1, fun w => viol w.1.1 ∪ ⋃ i, (wholes (kids i)).2.2 (w.1.2 i)⟩

/-- The withdrawals under which some whole on the tree has the value `t` at the root. -/
def message (S : SegmentTree T C) (t : T) : Set (Set C) :=
  {D | AdmS S.wholes.2.1 (fun _ => ()) S.wholes.2.2 t () D}

variable {X ι : Type} {inp : X → T} {viol : X → Set C} {out : ι → X → T} {kids : ι → SegmentTree T C}

theorem mem_message_node {t : T} {D : Set C} :
    D ∈ (node inp viol out kids).message t ↔
      ∃ x, inp x = t ∧ viol x ⊆ D ∧ ∀ i, D ∈ (kids i).message (out i x) := by
  constructor
  · rintro ⟨⟨⟨x, w⟩, hw⟩, ht, -, hD⟩
    exact ⟨x, ht, subset_union_left.trans hD, fun i =>
      ⟨w i, (hw i).symm, rfl, (subset_iUnion _ i).trans (subset_union_right.trans hD)⟩⟩
  · rintro ⟨x, ht, hx, h⟩
    choose w hw _ hD using h
    exact ⟨⟨⟨x, w⟩, fun i => (hw i).symm⟩, ht, rfl, union_subset hx (iUnion_subset hD)⟩

theorem finite_wholes_node [Finite ι] (hv : ∀ x, (viol x).Finite) (hk : ∀ i w, ((kids i).wholes.2.2 w).Finite)
    (w : (node inp viol out kids).wholes.1) : ((node inp viol out kids).wholes.2.2 w).Finite :=
  (hv _).union (finite_iUnion fun i => hk i _)

theorem exists_minSet_message_of_finite {S : SegmentTree T C} (h : ∀ w, (S.wholes.2.2 w).Finite) {t : T} {D : Set C}
    (hD : D ∈ S.message t) : ∃ B ∈ minimals (S.message t), B ⊆ D := by
  obtain ⟨w, hw, -, hwD⟩ := hD
  obtain ⟨B, hB, h⟩ := exists_minSet_subset (F := S.message t) ⟨w, hw, rfl, subset_rfl⟩ (h w)
  exact ⟨B, hB, h.trans hwD⟩

theorem minSet_message_node (t : T)
    (h : ∀ i s, ∀ D ∈ (kids i).message s, ∃ B ∈ minimals ((kids i).message s), B ⊆ D) :
    minimals ((node inp viol out kids).message t) =
      minimals {D | ∃ x, inp x = t ∧ ∃ B : ι → Set C, (∀ i, B i ∈ minimals ((kids i).message (out i x))) ∧
        viol x ∪ ⋃ i, B i = D} := by
  rw [← minSet_generated {D | ∃ x, _}]
  congr 1
  ext D
  rw [mem_message_node]
  constructor
  · rintro ⟨x, ht, hx, hk⟩
    choose B hB hBD using fun i => h i _ D (hk i)
    exact ⟨_, ⟨x, ht, B, hB, rfl⟩, union_subset hx (iUnion_subset hBD)⟩
  · rintro ⟨_, ⟨x, ht, B, hB, rfl⟩, hD⟩
    exact ⟨x, ht, subset_union_left.trans hD, fun i =>
      admS_mono _ _ _ _ _ ((subset_iUnion B i).trans (subset_union_right.trans hD)) (hB i).1⟩

theorem no_minimal_of_infinite_children :
    let leaf (i : ℕ) : SegmentTree ℕ ℕ :=
      node (X := ℕ) (ι := Empty) id (fun n => {c | c = i ∧ n ≤ i}) (fun e _ => e.elim) (fun e => e.elim)
    let S : SegmentTree ℕ ℕ := node (X := ℕ) (fun _ => 0) (fun _ => ∅) (fun _ n => n) leaf
    (∀ i w, ((leaf i).wholes.2.2 w).Finite) ∧ univ ∈ S.message 0 ∧ minimals (S.message 0) = ∅ := by
  intro leaf S
  have hS (D : Set ℕ) : D ∈ S.message 0 ↔ ∃ n, ∀ i, n ≤ i → i ∈ D := by
    simp only [S, leaf, mem_message_node]
    constructor
    · rintro ⟨n, -, -, h⟩
      refine ⟨n, fun i hi => ?_⟩
      obtain ⟨m, rfl, hm, -⟩ := h i
      exact hm ⟨rfl, hi⟩
    · rintro ⟨n, h⟩
      exact ⟨n, trivial, empty_subset _, fun i => ⟨n, rfl, fun c hc => hc.1 ▸ h i hc.2, fun e => e.elim⟩⟩
  refine ⟨fun i => finite_wholes_node (fun n => (finite_singleton i).subset fun c hc => hc.1) fun e => e.elim,
    (hS _).2 ⟨0, fun _ _ => trivial⟩, eq_empty_of_forall_notMem fun D hD => ?_⟩
  obtain ⟨n, hn⟩ := (hS D).1 hD.1
  have h := hD.2 ((hS (D \ {n})).2 ⟨n + 1, fun i hi => ⟨hn i (by omega), by simp; omega⟩⟩) diff_subset (hn n le_rfl)
  exact h.2 rfl

end SegmentTree

end Cascade.Withdrawal.Cuts.Composition
