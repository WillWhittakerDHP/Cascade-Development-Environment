import Cascade.Answer.Field

/-!
# A range as the value, or as uncertainty about a point

Two successive reports give one range `I` inside a band `B`.  Read as the value, the range is in the band and is
repeated.  Read as an unknown point of `I` on each date, the point is still in the band, but whether it is the same
point is open once `I` has two points.
-/

set_option autoImplicit false

namespace Cascade.Answer.Field

theorem range_as_value_or_point {V : Type} {I B : Set V} (hI : I.Nontrivial) (hB : I ⊆ B) :
    (Determined {(I, I)} (fun r : Set V × Set V => r.1 ⊆ B ∧ r.2 ⊆ B) True ∧
      Determined {(I, I)} (fun r : Set V × Set V => r.1 = r.2) True) ∧
    Determined (I ×ˢ I) (fun x => x.1 ∈ B ∧ x.2 ∈ B) True ∧ Underdetermined (I ×ˢ I) (fun x => x.1 = x.2) := by
  obtain ⟨a, ha, b, hb, hab⟩ := hI
  refine ⟨⟨⟨⟨_, rfl⟩, ?_⟩, ⟨_, rfl⟩, ?_⟩, ⟨⟨(a, a), ha, ha⟩, fun x hx => eq_true ⟨hB hx.1, hB hx.2⟩⟩,
    (a, a), ⟨ha, ha⟩, (a, b), ⟨ha, hb⟩, by simp [hab]⟩ <;> rintro _ rfl <;> simp [hB]

end Cascade.Answer.Field
