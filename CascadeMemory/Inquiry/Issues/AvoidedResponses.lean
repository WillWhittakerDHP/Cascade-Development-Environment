import CascadeMemory.Inquiry.Wanted
import CascadeMemory.Settling.Obstructions.AccessWitnessBound
import CascadeMemory.Settling.Obstructions.MonotoneHardness
import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Responses that each fail on a given set

When response `y` fails exactly on the situations in `H y`, the obstructions are the minimal sets that meet every `H y`
(`isObstruction_avoid_iff`).
The family `H` is arbitrary, and every response relation is of this form with `H y` the situations that do not accept
`y`.  If the responses are the edges of a graph and an edge fails at its two ends, the obstructions are the minimal
vertex covers (`isObstruction_edges_iff`), so over finitely many vertices the witness size is the largest size of a
minimal vertex cover (`kWitnessed_edges_iff`).  These are
the complements of the maximal independent sets (`minimal_isVertexCover_iff`).  `large_minimal_cover_hard` states that
set cover reduces to asking for a minimal vertex cover of at least a given size.

By complementation `Cascade.Inquiry.Issues.AvoidedResponses.large_minimal_cover_hard` is the hardness of the minimum
independent dominating set, NP-complete already for bipartite graphs by Corneil and Perl (SRC-0285) as reported by
SRC-0150 (arXiv 1009.1381v1, p. 2). It is stated for all graphs, as a reduction from set cover.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Issues.AvoidedResponses

open _root_.Inquiry.Resolution MentionSome ObstructionBreaking Family.UpperSets.Boundary
open Settling.Obstructions.AccessWitness

theorem isObstruction_avoid_iff {X Y : Type} (H : Y → Set X) (S : Set X) :
    IsObstruction (mentionSome fun x y => x ∉ H y) S ↔ S ∈ minimals (blocker (Set.range H)) := by
  have : (mentionSome fun x y => x ∉ H y)ᶜ = blocker (Set.range H) := by
    ext T
    simp [mentionSome, blocker, Set.Nonempty, and_comm]
  rw [isObstruction_iff_mem_minimals_compl, this]

variable {V : Type} (G : SimpleGraph V)

theorem isObstruction_edges_iff (S : Set V) :
    IsObstruction (mentionSome fun v (e : G.edgeSet) => v ∉ e.1) S ↔ Minimal G.IsVertexCover S := by
  have (T : Set V) : T ∈ blocker (Set.range fun e : G.edgeSet => {v | v ∈ e.1}) ↔ G.IsVertexCover T := by
    simp only [blocker, Set.mem_setOf_eq, Set.forall_mem_range, Subtype.forall, Sym2.forall]
    refine forall₂_congr fun v w => imp_congr_right fun _ => ?_
    simp [Set.Nonempty, or_and_right, exists_or]
  exact (isObstruction_avoid_iff (fun e : G.edgeSet => {v | v ∈ e.1}) S).trans (by
    simp only [minimals, Set.mem_setOf_eq, this])

theorem kWitnessed_edges_iff [Finite V] (k : ℕ) :
    KWitnessed k (mentionSome fun v (e : G.edgeSet) => v ∉ e.1) ↔ ∀ S, Minimal G.IsVertexCover S → S.ncard ≤ k := by
  simp only [kWitnessed_iff, isObstruction_edges_iff]

theorem minimal_isVertexCover_iff (S : Set V) : Minimal G.IsVertexCover S ↔ Maximal G.IsIndepSet Sᶜ := by
  simp only [Minimal, Maximal, SimpleGraph.isIndepSet_compl_iff_isVertexCover]
  refine and_congr_right fun _ => ⟨fun h T hT hS => ?_, fun h T hT hS => ?_⟩
  · exact Set.subset_compl_comm.1 (h (SimpleGraph.isVertexCover_compl.2 hT) (Set.compl_subset_comm.1 hS))
  · exact Set.compl_subset_compl.1 (h (SimpleGraph.isIndepSet_compl_iff_isVertexCover.2 hT)
      (Set.compl_subset_compl.2 hS))

/-- A graph on `Fin n`, joining distinct `v` and `w` when `adj v w` or `adj w v`, and a bound `k`. -/
structure GraphInstance where
  (n k : ℕ)
  adj : Fin n → Fin n → Bool

/-- `n` and `k` in unary, then the rows of `adj`. -/
def GraphInstance.bits (I : GraphInstance) : List Bool :=
  Settling.Obstructions.unary I.n ++ Settling.Obstructions.unary I.k ++
    (List.finRange I.n).flatMap fun v => List.ofFn (I.adj v)

/-- Set cover reduces in polynomial time to the question whether some minimal vertex cover has at least `k` vertices,
that is, whether the witness size of `kWitnessed_edges_iff` is at least `k`. -/
def large_minimal_cover_hard : Wanted := ⟨Settling.Obstructions.CoverReduces GraphInstance.bits fun I =>
  ∃ S, Minimal (SimpleGraph.fromRel fun v w => I.adj v w = true).IsVertexCover S ∧ I.k ≤ S.ncard⟩

end Cascade.Inquiry.Issues.AvoidedResponses
