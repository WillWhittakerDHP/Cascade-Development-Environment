import Research.Choice.Compactness

/-!
# Critic check for kngy96wj: the List example's profile image is not compact

Research Lean (not adopted), commission B014, participant critic-1. kngy96wj marks the
non-compactness of the `List Bool` example as argued; it follows from the card's own theorem
(`pointSettleable_iff_locallyCertified_of_isCompact`) with the discrete topology on `Option Bool`.
-/

namespace Choice.Compactness

/-- With the discrete topology on `Option Bool`, the profile image of all finite bit strings is not
compact (else local certificates would give one allowance, contradicting
`list_not_pointSettleable`). -/
theorem list_profile_not_compact :
    letI : TopologicalSpace (Option Bool) := ⊥
    ¬ IsCompact ((fun w (i : (Set.univ : Set ℕ)) => lT i w) '' (Set.univ : Set (List Bool))) := by
  letI : TopologicalSpace (Option Bool) := ⊥
  haveI : DiscreteTopology (Option Bool) := ⟨rfl⟩
  intro hc
  obtain ⟨n, hn⟩ := (pointSettleable_iff_locallyCertified_of_isCompact lR lT Set.univ Set.univ
    hc).2 list_locallyCertified
  exact list_not_pointSettleable n hn

end Choice.Compactness
