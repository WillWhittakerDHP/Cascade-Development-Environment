import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Isolated edges and vertex covers

An edge is isolated when no other edge shares an end with it.  The vertex cover number of a graph is the number of
its isolated edges plus the vertex cover number of the graph without them (`vertexCoverNum_eq`).  Vertices that lie on
some edge are told apart by the edges they lie on iff no edge is isolated (`injOn_incidenceSet_iff`), and deleting the
isolated edges leaves none (`isolatedEdges_deleteEdges`).
-/

set_option autoImplicit false

namespace Cascade.Combinatorics.VertexCover

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The edges that share no end with another edge. -/
def isolatedEdges : Set (Sym2 V) := {e ∈ G.edgeSet | ∀ f ∈ G.edgeSet, ∀ v ∈ e, v ∈ f → f = e}

theorem vertexCoverNum_eq :
    G.vertexCoverNum = (isolatedEdges G).encard + (G.deleteEdges (isolatedEdges G)).vertexCoverNum := by
  apply le_antisymm
  · obtain ⟨c, hc, hcov⟩ := vertexCoverNum_exists (G.deleteEdges (isolatedEdges G))
    let φ : Sym2 V → V := fun e => e.out.1
    have hφ : ∀ e, φ e ∈ e := fun e => Sym2.out_fst_mem e
    have : G.IsVertexCover (φ '' isolatedEdges G ∪ c) := by
      intro v w h
      by_cases hi : s(v, w) ∈ isolatedEdges G
      · rcases Sym2.mem_iff.1 (hφ s(v, w)) with e | e
        · exact .inl (.inl ⟨_, hi, e⟩)
        · exact .inr (.inl ⟨_, hi, e⟩)
      · exact (hcov (deleteEdges_adj.2 ⟨h, hi⟩)).imp .inr .inr
    calc G.vertexCoverNum ≤ (φ '' isolatedEdges G ∪ c).encard := this.vertexCoverNum_le
      _ ≤ (φ '' isolatedEdges G).encard + c.encard := Set.encard_union_le _ _
      _ ≤ _ := add_le_add (Set.encard_image_le _ _) hc.le
  · obtain ⟨c, hc, hcov⟩ := vertexCoverNum_exists G
    have hex : ∀ e ∈ G.edgeSet, ∃ v ∈ e, v ∈ c := by
      refine Sym2.ind fun v w h => ?_
      exact (hcov h).elim (fun h => ⟨v, Sym2.mem_mk_left _ _, h⟩) fun h => ⟨w, Sym2.mem_mk_right _ _, h⟩
    obtain ⟨ψ, h⟩ : ∃ ψ : Sym2 V → V, ∀ e ∈ G.edgeSet, ψ e ∈ e ∧ ψ e ∈ c := by
      classical
      refine ⟨fun e => if h : e ∈ G.edgeSet then (hex e h).choose else e.out.1, fun e he => ?_⟩
      simpa only [dite_eq_left he] using (hex e he).choose_spec
    have hψ := fun e he => (h e he).1
    have hψc := fun e he => (h e he).2
    have hinj : Set.InjOn ψ (isolatedEdges G) := fun e he f hf h =>
      hf.2 e he.1 (ψ f) (hψ f hf.1) (h ▸ hψ e he.1)
    have hsub : ψ '' isolatedEdges G ⊆ c := by
      rintro _ ⟨e, he, rfl⟩
      exact hψc e he.1
    have : (G.deleteEdges (isolatedEdges G)).IsVertexCover (c \ ψ '' isolatedEdges G) := by
      intro v w h
      obtain ⟨h, hi⟩ := deleteEdges_adj.1 h
      have key : ∀ u ∈ s(v, w), u ∉ ψ '' isolatedEdges G := by
        rintro _ hu ⟨e, he, rfl⟩
        exact hi (he.2 s(v, w) h _ (hψ e he.1) hu ▸ he)
      exact (hcov h).imp (fun hv => ⟨hv, key v (Sym2.mem_mk_left _ _)⟩)
        fun hw => ⟨hw, key w (Sym2.mem_mk_right _ _)⟩
    rw [← hc, ← Set.encard_sdiff_add_encard_of_subset hsub, hinj.encard_image, add_comm]
    exact add_le_add this.vertexCoverNum_le le_rfl

theorem isolatedEdges_deleteEdges : isolatedEdges (G.deleteEdges (isolatedEdges G)) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun e he => ?_
  rw [isolatedEdges, Set.mem_setOf_eq, edgeSet_deleteEdges] at he
  refine he.1.2 ⟨he.1.1, fun f hf v hv hvf => ?_⟩
  by_cases hi : f ∈ isolatedEdges G
  · exact (hi.2 e he.1.1 v hvf hv).symm
  · exact he.2 f ⟨hf, hi⟩ v hv hvf

theorem injOn_incidenceSet_iff : Set.InjOn G.incidenceSet G.support ↔ isolatedEdges G = ∅ := by
  constructor
  · refine fun h => Set.eq_empty_iff_forall_notMem.2 (Sym2.ind fun u v he => ?_)
    have huv : G.Adj u v := he.1
    refine huv.ne (h ⟨v, huv⟩ ⟨u, huv.symm⟩ ?_)
    ext f
    constructor
    · rintro ⟨hf, hu⟩
      exact ⟨hf, he.2 f hf u (Sym2.mem_mk_left _ _) hu ▸ Sym2.mem_mk_right _ _⟩
    · rintro ⟨hf, hv⟩
      exact ⟨hf, he.2 f hf v (Sym2.mem_mk_right _ _) hv ▸ Sym2.mem_mk_left _ _⟩
  · rintro h u ⟨w, hw⟩ v - huv
    by_contra hne
    have key : ∀ f ∈ G.edgeSet, u ∈ f ∨ v ∈ f → f = s(u, v) := by
      intro f hf hm
      have h1 : f ∈ G.incidenceSet u ↔ f ∈ G.incidenceSet v := by rw [huv]
      have h2 : u ∈ f ∧ v ∈ f :=
        hm.elim (fun hu => ⟨hu, (h1.1 ⟨hf, hu⟩).2⟩) fun hv => ⟨(h1.2 ⟨hf, hv⟩).2, hv⟩
      exact (Sym2.mem_and_mem_iff hne).1 h2
    have he : s(u, v) ∈ G.edgeSet := key s(u, w) hw (.inl (Sym2.mem_mk_left _ _)) ▸ hw
    refine h.subset ⟨he, fun f hf x hx hxf => key f hf ?_⟩
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    exacts [.inl hxf, .inr hxf]

end Cascade.Combinatorics.VertexCover
