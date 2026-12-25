import CascadeMemory.DutyAssignment.Services.Division
import Mathlib.Order.Minimal

/-!
# Which minimal locating sets a refinement of the evidence can produce

A set of parts is a minimal locating set for some part of the evidence iff each of its members is, in some case, the
only one of them in breach (`exists_minimal_locatedTo_iff`).

Restricting the evidence to the cases that keep the duties of `L` leaves the sets that located it together with `L`
(`locatedTo_elimination_iff`).  Restricting it to breaches of `k` leaves `{k}` as the only possible minimal locating
set that contains `k` (`eq_singleton_of_minimal_anchored`).  Under a law that `k` and `l` are in breach together, the
two are interchangeable in locating sets (`locatedTo_coupling_iff`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

theorem exists_minimal_locatedTo_iff {ι J : Type} {X : ι → Type} (E : Set (∀ i, X i)) (D : J → Set (∀ i, X i))
    (K : Set J) :
    (∃ E' ⊆ E, Minimal (LocatedTo E' D) K) ↔ ∀ k ∈ K, ∃ v ∈ E, ∀ j ∈ K, v ∉ D j ↔ j = k := by
  constructor
  · rintro ⟨E', hE, hK, hmin⟩ k hk
    have : ¬ LocatedTo E' D (K \ {k}) := fun h => (hmin h Set.sdiff_subset hk).2 rfl
    simp only [LocatedTo, not_forall, not_exists, not_and, not_not] at this
    obtain ⟨v, hv, h⟩ := this
    have key : ∀ j ∈ K, v ∉ D j → j = k := fun j hj hn => by_contra fun hjk => hn (h j ⟨hj, hjk⟩)
    obtain ⟨j, hj, hn⟩ := hK v hv
    exact ⟨v, hE hv, fun i hi => ⟨key i hi, fun hik => hik ▸ key j hj hn ▸ hn⟩⟩
  · intro h
    refine ⟨{v ∈ E | ∃ k ∈ K, v ∉ D k}, fun v hv => hv.1, fun v hv => hv.2, fun K' hK' hKK' k hk => ?_⟩
    obtain ⟨v, hv, hvk⟩ := h k hk
    obtain ⟨j, hj, hn⟩ := hK' v ⟨hv, k, hk, (hvk k hk).2 rfl⟩
    exact (hvk j (hKK' hj)).1 hn ▸ hj

section Grounds

variable {ι J : Type} {X : ι → Type} (E : Set (∀ i, X i)) (D : J → Set (∀ i, X i))

theorem locatedTo_elimination_iff (L K : Set J) :
    LocatedTo (E ∩ ⋂ j ∈ L, D j) D K ↔ LocatedTo E D (K ∪ L) := by
  refine ⟨fun h v hv => ?_, fun h v ⟨hv, hL⟩ => ?_⟩
  · by_cases hL : v ∈ ⋂ j ∈ L, D j
    · obtain ⟨j, hj, hn⟩ := h v ⟨hv, hL⟩
      exact ⟨j, .inl hj, hn⟩
    · simp only [Set.mem_iInter, not_forall] at hL
      obtain ⟨j, hj, hn⟩ := hL
      exact ⟨j, .inr hj, hn⟩
  · obtain ⟨j, hj | hj, hn⟩ := h v hv
    · exact ⟨j, hj, hn⟩
    · exact absurd (Set.mem_iInter₂.1 hL j hj) hn

theorem eq_singleton_of_minimal_anchored {k : J} {K : Set J} (h : Minimal (LocatedTo (E ∩ (D k)ᶜ) D) K) (hk : k ∈ K) :
    K = {k} :=
  (h.2 (fun _ hv => ⟨k, rfl, hv.2⟩) (Set.singleton_subset_iff.2 hk)).antisymm (Set.singleton_subset_iff.2 hk)

theorem locatedTo_coupling_iff (k l : J) (K : Set J) :
    LocatedTo (E ∩ {v | v ∈ D k ↔ v ∈ D l}) D (insert k K) ↔
      LocatedTo (E ∩ {v | v ∈ D k ↔ v ∈ D l}) D (insert l K) := by
  refine forall₂_congr fun v hv => ?_
  simp only [Set.mem_insert_iff, exists_eq_or_imp, not_congr hv.2]

end Grounds

end Cascade.DutyAssignment.Services.Division
