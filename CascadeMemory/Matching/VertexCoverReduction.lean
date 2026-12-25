import CascadeMemory.Combinatorics.VertexCover.IsolatedEdges
import CascadeMemory.Matching.CapacitatedCovers

/-!
# Vertex covers of an arbitrary graph as capacitated covers

`Cascade.Matching.CapacitatedCovers.exists_iff_vertexCover` needs vertices to be told apart by their edges.  Delete the
`r` isolated edges and the vertices that are then on no edge: in the graph that remains the hypothesis holds, and the
given graph has a vertex cover with at most `n` vertices iff `r ≤ n` and the incidences of the remaining graph have a
capacitated cover with budget `n - r` (`vertexCoverNum_le_iff_capCover`).
-/

set_option autoImplicit false

namespace Cascade.Matching.VertexCoverReduction

open SimpleGraph Combinatorics.VertexCover CapacitatedCovers

variable {V : Type*} (G : SimpleGraph V)

theorem vertexCoverNum_induce_support : (G.induce G.support).vertexCoverNum = G.vertexCoverNum := by
  apply le_antisymm
  · obtain ⟨c, hc, hcov⟩ := vertexCoverNum_exists G
    have : (G.induce G.support).IsVertexCover (Subtype.val ⁻¹' c) := fun v w h => hcov h
    refine this.vertexCoverNum_le.trans (hc ▸ ?_)
    rw [← Subtype.val_injective.encard_image]
    exact Set.encard_le_encard (Set.image_preimage_subset _ _)
  · obtain ⟨c, hc, hcov⟩ := vertexCoverNum_exists (G.induce G.support)
    have : G.IsVertexCover (Subtype.val '' c) := fun v w h =>
      (hcov (v := ⟨v, w, h⟩) (w := ⟨w, v, h.symm⟩) h).imp (fun h => ⟨_, h, rfl⟩) fun h => ⟨_, h, rfl⟩
    exact this.vertexCoverNum_le.trans ((Set.encard_image_le _ _).trans hc.le)

theorem injective_incidenceSet_induce_support (h : isolatedEdges G = ∅) :
    Function.Injective (G.induce G.support).incidenceSet := by
  intro u v huv
  refine Subtype.ext ((injOn_incidenceSet_iff G).2 h u.2 v.2 ?_)
  have key : ∀ x y : G.support, (G.induce G.support).incidenceSet x = (G.induce G.support).incidenceSet y →
      G.incidenceSet x ⊆ G.incidenceSet y := by
    rintro x y hxy f ⟨hf, hx⟩
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hx
    have hxz : G.Adj x z := hf
    have : s(x, (⟨z, x, hxz.symm⟩ : G.support)) ∈ (G.induce G.support).incidenceSet x :=
      ⟨hxz, Sym2.mem_mk_left _ _⟩
    rw [hxy] at this
    refine ⟨hf, ?_⟩
    rcases Sym2.mem_iff.1 this.2 with e | e
    · exact e ▸ Sym2.mem_mk_left _ _
    · rw [e]
      exact Sym2.mem_mk_right _ _
  exact (key u v huv).antisymm (key v u huv.symm)

theorem vertexCoverNum_le_iff_embedding (n : ℕ) :
    G.vertexCoverNum ≤ n ↔ ∃ W : Set V, G.IsVertexCover W ∧ Nonempty (W ↪ Fin n) := by
  constructor
  · intro h
    obtain ⟨W, hW, hcov⟩ := vertexCoverNum_exists G
    exact ⟨W, hcov, nonempty_embedding_fin_iff.2 (hW.trans_le h)⟩
  · rintro ⟨W, hcov, h⟩
    exact hcov.vertexCoverNum_le.trans (nonempty_embedding_fin_iff.1 h)

theorem vertexCoverNum_le_iff_capCover (n : ℕ) :
    let H := G.deleteEdges (isolatedEdges G)
    G.vertexCoverNum ≤ n ↔ ∃ m : ℕ, (isolatedEdges G).encard + m = n ∧
      ∃ 𝓡, CapCover (incidence (H.induce H.support)) (fun o => o.elim (Fin m) fun _ => PUnit) (fun _ => Bool) 𝓡 := by
  intro H
  have hH : ∀ m : ℕ, (∃ 𝓡, CapCover (incidence (H.induce H.support)) (fun o => o.elim (Fin m) fun _ => PUnit)
      (fun _ => Bool) 𝓡) ↔ H.vertexCoverNum ≤ m := fun m => by
    rw [exists_iff_vertexCover _ _ (injective_incidenceSet_induce_support H (isolatedEdges_deleteEdges G)),
      ← vertexCoverNum_le_iff_embedding, vertexCoverNum_induce_support]
  simp only [hH]
  rw [vertexCoverNum_eq]
  constructor
  · intro h
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top n) (le_self_add.trans h))
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top n) (le_add_self.trans h))
    rw [← hr, ← ht] at h
    have h : r + t ≤ n := by exact_mod_cast h
    refine ⟨n - r, ?_, ?_⟩
    · rw [← hr]
      exact_mod_cast (by omega : r + (n - r) = n)
    · change (G.deleteEdges (isolatedEdges G)).vertexCoverNum ≤ _
      rw [← ht]
      exact_mod_cast (by omega : t ≤ n - r)
  · rintro ⟨m, hm, h⟩
    exact hm ▸ add_le_add_right h _

end Cascade.Matching.VertexCoverReduction
