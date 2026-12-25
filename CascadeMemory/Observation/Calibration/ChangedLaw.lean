import CascadeMemory.Observation.Calibration.Shift

/-!
# A constant error, and an error that changes at a date

The error is `b` throughout, or it is `a` before `τ` and `b` from `τ` on (`changedAt τ a b`).  Throughout, `a ≠ b`.

Readings of known values at the dates in `C` fit both laws iff no date in `C` is before `τ` (`fits_present_law_iff`).
They fit the changed law and some constant error iff the dates in `C` all lie before `τ` or all from `τ` on
(`fits_constant_law_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Calibration.Shift

variable {T G : Type*} [LinearOrder T] [AddCommGroup G] {τ : T} {a b : G}

/-- The error is `a` before `τ` and `b` from `τ` on. -/
def changedAt (τ : T) (a b : G) (t : T) : G := if t < τ then a else b

theorem fits_present_law_iff (hab : a ≠ b) (z : T → G) (C : Set T) :
    Set.EqOn (reading z (changedAt τ a b)) (reading z fun _ => b) C ↔ ∀ t ∈ C, τ ≤ t := by
  simp [Set.EqOn, reading, changedAt, hab]

theorem fits_constant_law_iff (hab : a ≠ b) (z : T → G) (C : Set T) :
    (∃ c, Set.EqOn (reading z (changedAt τ a b)) (reading z fun _ => c) C) ↔
      (∀ t ∈ C, t < τ) ∨ ∀ t ∈ C, τ ≤ t := by
  simp only [Set.EqOn, reading, add_right_inj, changedAt]
  constructor
  · rintro ⟨c, h⟩
    by_contra! hn
    obtain ⟨⟨t, ht, h₁⟩, s, hs, h₂⟩ := hn
    exact hab (by rw [← if_pos (c := s < τ) (t := a) (e := b) h₂, h hs, ← h ht, if_neg h₁.not_gt])
  · rintro (h | h)
    · exact ⟨a, fun t ht => if_pos (h t ht)⟩
    · exact ⟨b, fun t ht => if_neg (h t ht).not_gt⟩

end Cascade.Observation.Calibration.Shift
