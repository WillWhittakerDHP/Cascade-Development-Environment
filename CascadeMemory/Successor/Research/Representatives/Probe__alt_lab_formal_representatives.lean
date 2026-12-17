import Cascade.Assembly
import Cascade.Language.Canonical
example (p : Nat → Prop) (h : ¬ ∀ n, p n) : ∃ n, ¬ p n := by push_neg at h; exact h
example (a b : Prop) : a ∧ b → b ∧ a := by tauto
#check @Set.Finite.exists_maximalFor
#check @Set.Finite.exists_finset_coe
#check @Set.infinite_univ
#check @Finset.induction_on
