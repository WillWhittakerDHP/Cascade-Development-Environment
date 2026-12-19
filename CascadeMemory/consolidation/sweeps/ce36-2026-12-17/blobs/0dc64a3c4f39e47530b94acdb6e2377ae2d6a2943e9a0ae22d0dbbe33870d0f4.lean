import Mathlib.Tactic.Linarith

/-- The statement printed by `extract_goal` at the intermediate state of `synth_demo`, now with a proof. -/
theorem synth_demo.extracted_1_2 (a b : ℕ) (h : a ≤ b) (h2 : a + 2 ≤ b + 2) : a + 2 ≤ b + 3 := by
  omega

#print axioms synth_demo.extracted_1_2
