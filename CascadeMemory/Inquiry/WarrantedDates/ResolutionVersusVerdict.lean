import CascadeMemory.Inquiry.Resolution.LinearTargets
import CascadeMemory.Inquiry.WarrantedDates.Warranted

/-!
# Resolution of a value and the verdict on it

For a linear system with its full reading history, resolution of the target is monotone in the
date (`DatedResolved.mono`).  The verdict that the resolved value meets a threshold is not: one
history, resolved at every date, can alternate for ever.  Nor is resolution monotone when only some
readings are available: with the reading at date `0` alone, a time-invariant system can hide and
reveal its target at alternate dates.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.WarrantedDates

open Cascade.Inquiry.Resolution.LinearTargets

theorem resolved_with_alternating_verdict :
    let A : ℚ →ₗ[ℚ] ℚ := -LinearMap.id
    (∀ t, DatedResolved A LinearMap.id LinearMap.id t) ∧
      warranted {(1 : ℚ)} (fun x t => (A ^ t) x ≤ 0) = {t | Odd t} := by
  intro A
  refine ⟨fun t x x' h => congrArg _ (congrArg (A ^ t) (by simpa using h 0)), ?_⟩
  have hA : ∀ t : ℕ, (A ^ t) 1 = (-1) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ]; simp [A]
  ext t
  simp only [warranted, Set.mem_singleton_iff, forall_eq, Set.mem_setOf_eq, hA]
  rcases Nat.even_or_odd t with h | h
  · simp [h.neg_one_pow, Nat.not_odd_iff_even.2 h]
  · simp [h.neg_one_pow, h]

theorem resolved_by_first_reading_iff_even (t : ℕ) :
    let A : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ := (LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ)
    let F : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ
    (∀ x x', F x = F x' → F ((A ^ t) x) = F ((A ^ t) x')) ↔ Even t := by
  intro A F
  have h2 : A ^ 2 = 1 := by
    rw [pow_two]; exact LinearMap.ext fun x => rfl
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · simp [pow_mul, h2]
  · rw [pow_succ, pow_mul, h2, one_pow, one_mul]
    refine iff_of_false (fun h => ?_) (by simp)
    exact absurd (h (0, 0) (0, 1) rfl) (by simp [A, F])

end Cascade.Inquiry.WarrantedDates
