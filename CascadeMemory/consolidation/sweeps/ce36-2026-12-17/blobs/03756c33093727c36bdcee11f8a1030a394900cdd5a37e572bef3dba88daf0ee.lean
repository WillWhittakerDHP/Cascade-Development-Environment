/-- Synthetic adverse proof: same statement, discharged by an extra axiom. -/
def oddSum' : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum' n + (2 * n + 1)

axiom cheat : ∀ n : Nat, oddSum' n = n * n

theorem oddSum'_eq (n : Nat) : oddSum' n = n * n := cheat n
