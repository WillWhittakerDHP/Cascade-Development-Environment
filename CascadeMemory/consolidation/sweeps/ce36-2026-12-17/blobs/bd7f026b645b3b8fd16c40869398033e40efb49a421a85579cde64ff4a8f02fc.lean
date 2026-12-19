import Mathlib

example (s : Finset ℕ) : s.card ≤ s.card + 1 := by omega
