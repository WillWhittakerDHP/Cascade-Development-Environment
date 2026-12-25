import CascadeMemory.Inquiry.DisturbingTests.PointerChains
import CascadeMemory.Inquiry.Wanted
import Mathlib.Data.Set.Card

/-!
# Certificates that a number of decisions is too few

That `n` decisions do not settle a position is certified by ranked positions: a list at rank `0` leaves something
together, and a list at rank `n + 1` leaves, for some readings, all of a position of rank `n`
(`Model.not_within_iff_certificate`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

variable {X E Y : Type}

/-- `L n` is a set of positions that `n` decisions do not settle, as witnessed by `L` at lower ranks. -/
def Model.Certificate (M : Model X E Y) (L : ℕ → Set (Pairs X)) : Prop :=
  (∀ C ∈ L 0, ¬ M.fixed C) ∧ ∀ n, ∀ C ∈ L (n + 1), ∀ w, ∃ s, ∃ C' ∈ L n, Sub C' (M.branchList C w s)

theorem Model.not_within_iff_certificate (M : Model X E Y) (n : ℕ) (D : Pairs X) :
    ¬ M.within n D ↔ ∃ L, M.Certificate L ∧ D ∈ L n := by
  constructor
  · exact fun h => ⟨fun n => {C | ¬ M.within n C}, ⟨fun _ h => h, fun n C hC w =>
      ((M.not_within_succ_iff n C).1 hC w).imp fun s hs => ⟨_, hs, fun _ _ h => h⟩⟩, h⟩
  · rintro ⟨L, ⟨h₀, h₁⟩, hD⟩
    induction n generalizing D with
    | zero => exact h₀ D hD
    | succ n ih =>
      rintro ⟨w, hw⟩
      obtain ⟨s, C, hC, hs⟩ := h₁ n D hD w
      exact ih C hC (M.within_mono hs n (hw s))

def Chain.small_certificates : Cascade.Wanted :=
  ⟨∀ both : Bool, ∃ c : ℕ, ∀ k : ℕ, ∃ L, (model Bool both).Certificate L ∧
    disagreements (fun _ => True) (target (fun _ => k + 1) id) ∈ L k ∧ (⋃ n, L n).encard ≤ (k + 2) ^ c⟩

end Cascade.Inquiry.DisturbingTests.AdaptivePlans
