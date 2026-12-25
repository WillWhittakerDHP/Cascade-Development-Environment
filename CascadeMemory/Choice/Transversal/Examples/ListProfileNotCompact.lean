import CascadeMemory.Choice.Transversal.Compactness

/-!
# The profile image of the finite bit strings is not compact

The example of `list_locallyCertified` and `list_not_pointSettleable`, with the discrete topology on `Option Bool`:
compactness is needed in `pointSettleable_iff_locallyCertified_of_isCompact`.
-/

namespace Cascade.Choice.Transversal.Compactness

theorem list_profile_not_compact :
    let t : TopologicalSpace (Option Bool) := ⊥
    ¬ IsCompact ((fun w (i : (Set.univ : Set ℕ)) => lT i w) '' (Set.univ : Set (List Bool))) := by
  intro t
  haveI : DiscreteTopology (Option Bool) := ⟨rfl⟩
  intro hc
  obtain ⟨n, hn⟩ := (pointSettleable_iff_locallyCertified_of_isCompact lR lT Set.univ Set.univ
    hc).2 list_locallyCertified
  exact list_not_pointSettleable n hn

end Cascade.Choice.Transversal.Compactness
