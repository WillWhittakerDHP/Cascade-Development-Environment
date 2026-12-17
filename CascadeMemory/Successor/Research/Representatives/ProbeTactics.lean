import Research.Representatives.Probe

/-! Scratch probe, continued: the two tactic checks (`push_neg`, `tauto`) and the two further
`#check`s that only the `lab/formal-representatives` version of `Probe.lean` held.  The rest of that
version is in `Research/Representatives/Probe.lean`.  Not part of the Representatives library. -/
example (p : Nat → Prop) (h : ¬ ∀ n, p n) : ∃ n, ¬ p n := by push_neg at h; exact h
example (a b : Prop) : a ∧ b → b ∧ a := by tauto
#check @Set.Finite.exists_maximalFor
#check @Set.infinite_univ
