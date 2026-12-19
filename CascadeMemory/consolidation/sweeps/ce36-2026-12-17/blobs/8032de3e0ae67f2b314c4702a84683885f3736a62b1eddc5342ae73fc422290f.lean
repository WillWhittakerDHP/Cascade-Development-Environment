import Mathlib.Tactic.Ring

/-- Synthetic trusted statement: sum of first n odd numbers. Proof supplied as "untrusted". -/
def oddSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum n + (2 * n + 1)

theorem oddSum_eq (n : Nat) : oddSum n = n * n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [oddSum, ih]; ring
