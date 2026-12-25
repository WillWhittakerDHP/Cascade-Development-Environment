import Mathlib.Data.Nat.Basic

-- Deliberately invalid. The CI control must reject this proof.
example : False := by
  exact True.intro
