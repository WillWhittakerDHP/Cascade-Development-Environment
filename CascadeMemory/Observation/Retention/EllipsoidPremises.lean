import CascadeMemory.Observation.Retention.InformationStates

/-!
# What a set cut off by a quadratic cost does not determine

`ellipsoid_determines` recovers the centre and the offset of a nonempty set `{x | Q (x - c) + d ≤ 1}` when `Q` is
known.  With `Q` unknown the offset is lost, because `2 Q` with offset `-1` gives the set of `Q` with offset `0`
(`ell_two_mul`).  Offsets above `1` give the empty set for every centre (`ell_eq_empty`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention

variable {E : Type} [AddCommGroup E]

theorem ell_two_mul (Q : E → ℝ) (c : E) : ell Q c 0 = ell (fun x => 2 * Q x) c (-1) := by
  ext x; simp only [ell, Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith

theorem ell_eq_empty {Q : E → ℝ} (hQ : ∀ x, 0 ≤ Q x) (c : E) {d : ℝ} (hd : 1 < d) : ell Q c d = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx => by have := hQ (x - c); simp only [ell, Set.mem_ofPred_eq] at hx; linarith

end Cascade.Observation.Retention
