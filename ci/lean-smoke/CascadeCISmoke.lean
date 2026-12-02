import Mathlib.Data.Nat.Basic

/-! Infrastructure smoke proof only; not a theorem of Cascade. -/
namespace CascadeCISmoke

theorem addition_commutes (a b : ℕ) : a + b = b + a :=
  Nat.add_comm a b

example : (2 : ℕ) + 3 = 5 := by decide

end CascadeCISmoke
