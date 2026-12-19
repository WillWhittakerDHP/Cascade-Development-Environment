import Mathlib.Tactic

set_option autoImplicit false

namespace Research.A010.CriticSmall

theorem repeat_without_law_match :
    ∃ (F : ℕ → Bool → Bool) (x : ℕ → Bool), (∀ n, x (n + 1) = F n (x n)) ∧ x 0 = x 2 ∧
      F 0 ≠ F 2 ∧ ∀ k, x (0 + k) = x (2 + k) := by
  refine ⟨fun n b => if n = 2 then false else b, fun _ => false, fun n => ?_, rfl, ?_,
    fun _ => rfl⟩
  · by_cases h : n = 2 <;> simp [h]
  · intro H
    have := congrFun H true
    simp at this

end Research.A010.CriticSmall
