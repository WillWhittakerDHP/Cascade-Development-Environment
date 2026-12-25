import CascadeMemory.Inquiry.StatusChanges

/-!
# When continuing coverage is coverage at the date asked about

A date that was surveyed is covered on both readings of coverage.  The two agree at every date exactly when each
surveyed date is followed at once by another surveyed date or by an event.  `continuing_ne_dated` has a survey at `12`
and nothing at `13`, so there they differ.
-/

set_option autoImplicit false

namespace Cascade.Inquiry

theorem continuing_iff_mem_iff {C E : Set ℕ} :
    (∀ v, Continuing C E v ↔ v ∈ C) ↔ ∀ s ∈ C, s + 1 ∉ C → s + 1 ∈ E := by
  constructor
  · intro h s hs hn
    by_contra hE
    refine hn ((h _).1 ⟨s, hs, s.le_succ, fun e he hle => ?_⟩)
    have : e ≠ s + 1 := by rintro rfl; exact hE he
    omega
  · refine fun h v => ⟨?_, fun hv => ⟨v, hv, le_rfl, fun _ _ h => h⟩⟩
    rintro ⟨s, hs, hsv, he⟩
    induction v, hsv using Nat.le_induction with
    | base => exact hs
    | succ v hsv ih =>
      by_contra hn
      have := he _ (h v (ih fun e hE hle => he e hE (by omega)) hn) le_rfl
      omega

end Cascade.Inquiry
