import Mathlib.Tactic.Common
import Mathlib.Order.Basic

/-!
# Localizing a failure along a chain

A chain of stages `P 0, P 1, …, P n` (propositions about one history); link `i` (for `i < n`) is `P i → P (i+1)`. Some
links are *assigned* (a component carries the duty that the link hold).

* `chain_holds`: all links holding carries `P 0` to `P n`.
* `exists_failing_link`: `P 0 ∧ ¬ P n` gives a failing link.
* `localize`: if moreover every assigned link holds, some unassigned link fails.
* `Subdivision.*`: a chain of two links that fails with only the second link assigned.  No assigned duty is breached
  (`fine_fails`, `fine_no_breach`), and the failure is at the unassigned first link (`fine_unassigned_fails`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Chain

theorem chain_holds (P : ℕ → Prop) (n : ℕ) (h0 : P 0) (hl : ∀ i < n, P i → P (i + 1)) : P n := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    exact hl k (Nat.lt_succ_self k) (ih fun i hi => hl i (Nat.lt_succ_of_lt hi))

theorem exists_failing_link (P : ℕ → Prop) (n : ℕ) (h0 : P 0) (hn : ¬ P n) :
    ∃ i < n, P i ∧ ¬ P (i + 1) := by
  by_contra hc
  push Not at hc
  exact hn (chain_holds P n h0 hc)

theorem localize (P : ℕ → Prop) (assigned : ℕ → Prop) (n : ℕ) (h0 : P 0) (hn : ¬ P n)
    (hasg : ∀ i < n, assigned i → P i → P (i + 1)) :
    ∃ i < n, ¬ assigned i ∧ P i ∧ ¬ P (i + 1) := by
  obtain ⟨i, hi, hPi, hPi1⟩ := exists_failing_link P n h0 hn
  exact ⟨i, hi, fun ha => hPi1 (hasg i hi ha hPi), hPi, hPi1⟩

namespace Subdivision

/-- The chain `True → False → False`: one link `True → False` split at stage `1`. -/
def fine : ℕ → Prop := fun k => k = 0

theorem fine_assigned_hold : ∀ i < 2, i = 1 → fine i → fine (i + 1) := by
  rintro i - rfl h; simp [fine] at h

theorem fine_fails : fine 0 ∧ ¬ fine 2 := by simp [fine]

theorem fine_no_breach : ¬ ∃ i < 2, i = 1 ∧ fine i ∧ ¬ fine (i + 1) := by
  rintro ⟨i, -, rfl, h, -⟩; simp [fine] at h

theorem fine_unassigned_fails : ∃ i < 2, ¬ i = 1 ∧ fine i ∧ ¬ fine (i + 1) :=
  localize fine (· = 1) 2 fine_fails.1 fine_fails.2 fine_assigned_hold

end Subdivision

end Cascade.DutyAssignment.Chain
