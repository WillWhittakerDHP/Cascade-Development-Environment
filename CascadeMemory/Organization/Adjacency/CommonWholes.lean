import CascadeMemory.Dynamics.FutureEquivalence.EdgeDeletion
import Organization.Incidence

/-!
# Common wholes and connection do not give adjacency

Three participants in one whole, linked in a chain or in a triangle, have the same common wholes and the same
connections, and differ in which are adjacent.
-/

set_option autoImplicit false

namespace Cascade.Organization.Adjacency

open _root_.Organization.Incidence Dynamics.FutureEquivalence.EdgeDeletion.Examples.ChainTriangle

theorem not_from_common_wholes_and_connection :
    (∀ x y, ShareW CoMembership.I x y) ∧
      ¬ ∃ f : (Fin 3 → Unit → Prop) → (Fin 3 → Fin 3 → Prop) → Fin 3 → Fin 3 → Prop,
        ∀ G ∈ ({chain, triangle} : Set (SimpleGraph (Fin 3))), G.Adj = f CoMembership.I G.Reachable := by
  refine ⟨fun _ _ => ⟨(), trivial, trivial⟩, fun ⟨f, hf⟩ => ?_⟩
  have h : chain.Adj = triangle.Adj := by rw [hf chain (by simp), hf triangle (by simp), same_present]
  have := congrFun₂ h 0 2
  simp [chain, triangle] at this

end Cascade.Organization.Adjacency
