import Cascade.Answer.Field
import Mathlib.Probability.ConditionalProbability

/-!
# When a law determines what is possible

A law concentrated on a family determines the family if it charges every member (`eq_charged_points`).  Removing one
uncharged member from a family with others leaves the conditioned measure the same, although whether the value is that
member was open and becomes determined *no* (`uncharged_value_invisible`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Filtering
open Cascade.Answer MeasureTheory ProbabilityTheory

variable {X : Type} [MeasurableSpace X]

theorem eq_charged_points {ν : Measure X} {G : Set X} (h0 : ν Gᶜ = 0) (h : ∀ x ∈ G, ν {x} ≠ 0) :
    G = {x | ν {x} ≠ 0} :=
  Set.Subset.antisymm h fun _ hx => by_contra fun hG => hx (measure_mono_null (Set.singleton_subset_iff.2 hG) h0)

theorem uncharged_value_invisible {μ : Measure X} {G : Set X} {x : X} (hx : x ∈ G) (h0 : μ {x} = 0)
    (hne : (G \ {x}).Nonempty) :
    μ[|G \ {x}] = μ[|G] ∧ Field.Underdetermined G (· = x) ∧ Field.Determined (G \ {x}) (· = x) False := by
  refine ⟨?_, ?_, hne, fun y hy => eq_false hy.2⟩
  · rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_sdiff_null h0,
      Measure.restrict_congr_set (sdiff_null_ae_eq_self h0)]
  · obtain ⟨y, hy, hyx⟩ := hne
    exact ⟨x, hx, y, hy, fun h => hyx (h.mp rfl)⟩

end Cascade.Observation.Filtering
