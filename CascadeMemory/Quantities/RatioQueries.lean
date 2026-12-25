import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Finset.Order
import Mathlib.Order.Compare
import Mathlib.Tactic.Linarith

/-!
# Queries about a ratio that named comparison facts answer

The named facts compare two readings, `x` and a positive `y`, with finitely many stipulated proportions: `x` is below,
at or above `c * y`. They answer a query about the ratio exactly when the query answers alike for ratios that compare
alike with every stipulated proportion (`ratio_query_named_iff`). They do not give the value of the ratio
(`ratio_value_not_named`).
-/

set_option autoImplicit false

namespace Cascade.Quantities

variable {K A : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem ratio_query_named_iff (S : Finset K) (g : K → A) :
    (∃ q : (S → Ordering) → A, ∀ x y, 0 < y → g (x / y) = q fun c => cmp (c * y) x) ↔
      ∀ r r', (∀ c ∈ S, cmp c r = cmp c r') → g r = g r' := by
  constructor
  · rintro ⟨q, h⟩ r r' hr
    have h1 := h r 1 one_pos
    have h2 := h r' 1 one_pos
    simp only [div_one, mul_one] at h1 h2
    rw [h1, h2]
    exact congrArg q (funext fun c => hr c c.2)
  · intro h
    have : Nonempty A := ⟨g 0⟩
    obtain ⟨q, hq⟩ := (Function.factorsThrough_iff (f := fun r (c : S) => cmp (c : K) r) g).1
      fun r r' hr => h r r' fun c hc => congrFun hr ⟨c, hc⟩
    refine ⟨q, fun x y hy => (congrFun hq (x / y)).trans (congrArg q (funext fun c => ?_))⟩
    simpa only [div_mul_cancel₀ x hy.ne'] using (cmp_mul_pos_right hy (c : K) (x / y)).symm

theorem ratio_value_not_named (S : Finset K) :
    ¬ ∃ q : (S → Ordering) → K, ∀ x y, 0 < y → x / y = q fun c => cmp ((c : K) * y) x := by
  rw [ratio_query_named_iff S (fun r => r)]
  intro h
  obtain ⟨M, hM⟩ := S.exists_le
  have := h (M + 1) (M + 2) fun c hc => by
    have := hM c hc
    rw [cmp_eq_lt_iff _ _ |>.2 (by linarith), cmp_eq_lt_iff _ _ |>.2 (by linarith)]
  linarith

end Cascade.Quantities
