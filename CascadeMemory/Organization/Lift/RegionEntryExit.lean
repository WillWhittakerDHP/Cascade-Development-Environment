import CascadeMemory.Organization.Lift.RegionRoutes

/-!
# Lifting a route of overlapping regions from entry to exit

A nonempty route of regions, each step between two different ones, gives a point route between some members of its
ends if, in every region, each point entered from another region reaches each point from which a step leaves for
another region (`ex_of_entryExit`).  Regions may overlap, and the connecting route may leave the region.  `Connected`
implies the condition, and `Cascade.Correspondence.Transfer.FamilyTransfer.EntryExit` is the case of the fibres of a
map.
-/

set_option autoImplicit false

namespace Cascade.Organization.Lift.RegionRoutes
open _root_.Organization.Lift Relation

variable {X : Type} {𝒱 : Set (Set X)} {R : X → X → Prop}

/-- In every region, each point entered from another region reaches each point from which a step leaves for another
region. -/
def EntryExit (𝒱 : Set (Set X)) (R : X → X → Prop) : Prop :=
  ∀ V ∈ 𝒱, ∀ m ∈ V, ∀ m' ∈ V, (∃ U ∈ 𝒱, U ≠ V ∧ ∃ a ∈ U, R a m) → (∃ W ∈ 𝒱, V ≠ W ∧ ∃ c ∈ W, R m' c) →
    ReflTransGen R m m'

theorem ex_of_entryExit (h : EntryExit 𝒱 R) {U W : Set X}
    (hUW : TransGen (fun U W => U ≠ W ∧ onRegions 𝒱 R U W) U W) : Ex (TransGen R) U W := by
  suffices key : ∃ a ∈ U, ∃ c ∈ W, TransGen R a c ∧ ∃ V ∈ 𝒱, V ≠ W ∧ ∃ p ∈ V, R p c from
    let ⟨a, ha, c, hc, r, _⟩ := key; ⟨a, ha, c, hc, r⟩
  induction hUW with
  | single s => obtain ⟨hne, hU, -, a, ha, c, hc, r⟩ := s; exact ⟨a, ha, c, hc, .single r, U, hU, hne, a, ha, r⟩
  | tail _ s ih =>
    obtain ⟨a, ha, m, hm, r, entry⟩ := ih
    obtain ⟨hne, hV, hW, m', hm', c, hc, s⟩ := s
    exact ⟨a, ha, c, hc, (r.trans_left (h _ hV m hm m' hm' entry ⟨_, hW, hne, c, hc, s⟩)).tail s,
      _, hV, hne, m', hm', s⟩

end Cascade.Organization.Lift.RegionRoutes
