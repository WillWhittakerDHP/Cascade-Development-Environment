import CascadeMemory.Records.PoolingCertificates.Certificates

/-!
# Order 1 in the exactly-one background

In the four-bay exactly-one background every claim is order-1 locally refutable (`locallyRefutable_one`), so by
`invariant_certain_iff` order-1 agreement of subfamilies preserves its certainty.  Among arbitrary families order-1
agreement does not preserve naming the survivor by the mark plan (`same1`, `F_wins`, `G_not_wins`).
-/

/-! ## The exactly-one background -/

namespace Cascade.Records.PoolingCertificates.Comparisons.MarkOrder
open Cascade.Records.PoolingCertificates

open Mark

theorem locallyRefutable_one (C : Case (Fin 4) Bool → Prop) :
    LocallyRefutable 1 ExactlyOne C := by
  intro x hx hC
  obtain ⟨j, rfl⟩ := exactlyOne_eq hx
  refine ⟨{j}, by simp, fun y hy hCy ha => hC ?_⟩
  obtain ⟨j', rfl⟩ := exactlyOne_eq hy
  have h := ha j (by simp)
  have : j' = j := by simpa [e, eq_comm] using h
  subst this
  exact hCy

end Cascade.Records.PoolingCertificates.Comparisons.MarkOrder

/-! ## Two families with the same order-1 record, one outside the exactly-one background -/

namespace Cascade.Records.PoolingCertificates.Comparisons.BackgroundFamilies
open Cascade.Records.PoolingCertificates

open Mark

/-- All-false case. -/
def z : Case (Fin 4) Bool := fun _ => false

/-- F = {e 0, e 1}; G = F ∪ {all-false}. -/
def F : Family (Fin 4) Bool := fun x => x = e 0 ∨ x = e 1
def G : Family (Fin 4) Bool := fun x => x = e 0 ∨ x = e 1 ∨ x = z

theorem same1 : Same 1 F BackgroundFamilies.G := by
  constructor
  · intro x hx s _
    exact ⟨x, by rcases hx with h | h <;> simp [BackgroundFamilies.G, h], fun _ _ => rfl⟩
  · intro x hx s hs
    rcases hx with h | h | h
    · exact ⟨x, Or.inl h, fun _ _ => rfl⟩
    · exact ⟨x, Or.inr h, fun _ _ => rfl⟩
    · subst h
      have hs1 := Finset.card_le_one.mp hs
      by_cases h0 : (0 : Fin 4) ∈ s
      · refine ⟨e 1, Or.inr rfl, fun i hi => ?_⟩
        have : i = 0 := hs1 i hi 0 h0
        subst this; decide
      · refine ⟨e 0, Or.inl rfl, fun i hi => ?_⟩
        have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
        simp [z, e, hi0]

theorem F_wins : Wins ev plan F := by
  intro x hx
  rcases hx with rfl | rfl <;> (unfold Succeeds; decide)

theorem G_not_wins : ¬ Wins ev plan BackgroundFamilies.G := by
  intro h
  have := h z (Or.inr (Or.inr rfl))
  revert this; (unfold Succeeds; decide)

end Cascade.Records.PoolingCertificates.Comparisons.BackgroundFamilies
