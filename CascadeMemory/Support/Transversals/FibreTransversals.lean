import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Order.Minimal
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Minimal sets meeting every fibre

The minimal sets that meet every fibre of a map `π` are the ranges of its sections (`minimal_meets_iff`).  For finitely
many fibres there are as many as the product of the sizes of the fibres (`ncard_minimal_meets`), where an infinite
number counts as `0` on both sides.
-/

set_option autoImplicit false

namespace Cascade.Support.Transversals

open Set

universe u v

theorem minimal_meets_iff {E : Type u} {ι : Type v} (π : E → ι) (S : Set E) :
    Minimal (fun S : Set E => ∀ i, ∃ a ∈ S, π a = i) S ↔ ∃ c : ι → E, (∀ i, π (c i) = i) ∧ S = range c := by
  constructor
  · rintro ⟨h, hm⟩
    choose c hc hπ using h
    have hs : range c ⊆ S := range_subset_iff.2 hc
    exact ⟨c, hπ, (hm (fun i => ⟨c i, mem_range_self i, hπ i⟩) hs).antisymm hs⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i => ⟨c i, mem_range_self i, hc i⟩, fun T hT hTs => ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, ha, hai⟩ := hT i
    obtain ⟨j, rfl⟩ := hTs ha
    rw [hc] at hai
    exact hai ▸ ha

theorem ncard_minimal_meets {E ι : Type*} [Fintype ι] (π : E → ι) :
    {S | Minimal (fun S : Set E => ∀ i, ∃ a ∈ S, π a = i) S}.ncard = ∏ i, Nat.card (π ⁻¹' {i}) := by
  let f : (∀ i, π ⁻¹' {i}) → Set E := fun c => range fun i => (c i : E)
  have e : {S | Minimal (fun S : Set E => ∀ i, ∃ a ∈ S, π a = i) S} = range f := by
    ext S
    rw [mem_ofPred_eq, minimal_meets_iff]
    exact ⟨fun ⟨c, hc, h⟩ => ⟨fun i => ⟨c i, hc i⟩, h.symm⟩,
      fun ⟨c, h⟩ => ⟨fun i => c i, fun i => (c i).2, h.symm⟩⟩
  have inj : Function.Injective f := fun c d h => funext fun i => by
    have : (c i : E) ∈ f d := h ▸ mem_range_self i
    obtain ⟨j, hj⟩ := this
    have : j = i := by
      have := congrArg π hj
      rwa [show π (d j : E) = j from (d j).2, show π (c i : E) = i from (c i).2] at this
    subst this; exact Subtype.ext hj.symm
  rw [e, ncard_range_of_injective inj, Nat.card_pi]

end Cascade.Support.Transversals
