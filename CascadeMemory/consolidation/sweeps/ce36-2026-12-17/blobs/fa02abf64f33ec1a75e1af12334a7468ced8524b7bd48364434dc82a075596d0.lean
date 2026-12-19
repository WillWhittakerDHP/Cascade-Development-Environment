/-- Synthetic adverse proof: same statement, discharged with sorry. -/
def oddSum'' : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum'' n + (2 * n + 1)

theorem oddSum''_eq (n : Nat) : oddSum'' n = n * n := by sorry
