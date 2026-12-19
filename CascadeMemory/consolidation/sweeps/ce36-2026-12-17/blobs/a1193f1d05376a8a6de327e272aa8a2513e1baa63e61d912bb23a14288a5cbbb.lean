import Mathlib

open Equiv
example : (1 : ℤˣ) ≠ -1 := by decide
example : ∀ τ : Perm (Fin 1), Perm.sign τ = 1 := by
  intro τ
  rw [Subsingleton.elim τ 1, map_one]
