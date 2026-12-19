import Mathlib
import Cascade.Reference

/-! L2 concurrency probe: a typical research job (imports Mathlib and Cascade, small elaboration). Timed alone and
beside Loogle pattern queries (run 7, beside Loogle). -/

example (s t : Finset ℕ) : (s ∪ t).card ≤ s.card + t.card := Finset.card_union_le s t

example (x y : ℝ) (hx : 0 ≤ x) : Real.sqrt (x * y) = Real.sqrt x * Real.sqrt y := Real.sqrt_mul hx y

example (l : List ℕ) : l.reverse.reverse = l := by simp
