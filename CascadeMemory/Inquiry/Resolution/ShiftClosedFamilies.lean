import CascadeMemory.Inquiry.WarrantedDates.ResolutionVersusVerdict
import Cascade.Observation

/-!
# Resolution at later dates for shift-closed families

Read a family of trajectories in full.  If the family is closed under the shift, a target resolved at one date is
resolved at every later date (`resolves_mono`).  The trajectories of a time-invariant system from a free initial state,
with inputs that may take any value of a fixed set at each step, are such a family (`shift_mem_trajectories`).  Without
shift closure a later date can be unresolved: for the exchange of two coordinates started on a line, with nothing read,
the target is resolved at exactly the even dates (`resolves_from_line_iff_even`).  With a free initial state and only
the first reading available, see `WarrantedDates.resolved_by_first_reading_iff_even`.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Resolution.ShiftClosedFamilies

open Cascade.Observation

theorem resolves_mono {S R Y : Type} {X : Set (ℕ → S)} (hX : ∀ x ∈ X, (fun n => x (n + 1)) ∈ X)
    {o : S → R} {F : S → Y} {m t : ℕ} (h : Resolves X (fun x n => o (x n)) fun x => F (x m)) (hmt : m ≤ t) :
    Resolves X (fun x n => o (x n)) fun x => F (x t) := by
  induction t, hmt using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact fun x hx x' hx' e => ih _ (hX x hx) _ (hX x' hx') (funext fun n => congrFun e (n + 1))

theorem shift_mem_trajectories {S U : Type} (f : U → S → S) (K : Set U) :
    ∀ x ∈ {x : ℕ → S | ∀ n, ∃ u ∈ K, x (n + 1) = f u (x n)},
      (fun n => x (n + 1)) ∈ {x : ℕ → S | ∀ n, ∃ u ∈ K, x (n + 1) = f u (x n)} :=
  fun _ hx n => hx (n + 1)

theorem resolves_from_line_iff_even (t : ℕ) :
    let A : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ := (LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ)
    let C : ℚ × ℚ →ₗ[ℚ] ℚ := 0
    Resolves {x | x.1 = 0} (fun x (n : ℕ) => C ((A ^ n) x)) (fun x => ((A ^ t) x).1) ↔ Even t := by
  intro A C
  refine ⟨fun h => ?_, fun ht x hx x' hx' _ =>
    (WarrantedDates.resolved_by_first_reading_iff_even t).2 ht x x' (hx.trans hx'.symm)⟩
  by_contra ht
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 ht
  have h2 : A ^ 2 = 1 := by
    rw [pow_two]; exact LinearMap.ext fun x => rfl
  rw [pow_succ, pow_mul, h2, one_pow, one_mul] at h
  exact absurd (h (0, 0) rfl (0, 1) rfl rfl) (by simp [A])

end Cascade.Inquiry.Resolution.ShiftClosedFamilies
