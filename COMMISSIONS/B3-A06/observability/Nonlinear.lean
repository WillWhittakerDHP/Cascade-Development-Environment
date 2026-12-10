import Cascade.Observation
import Cascade.Abstraction
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A local rank condition does not supply exact recovery on a family (B3-A06, on locked N-r2)

Nothing here is adopted.  Books I–II are unchanged; this file only imports them.

**Sources.**  Hermann & Krener (1977), IEEE TAC 22, 728–740, §III: the observability rank
condition at `x₀` implies *local weak* observability at `x₀` (Theorem 3.1); their Example 3.3 shows
that it does not imply observability.  Montanari, Freitas, Proverbio & Gonçalves (2022), PRR 4
043195 (author manuscript arXiv:2301.04108v1), Theorem 2 / Eq. 18: if
`dim ∇O(x) = dim [∇O(x), ∇g(x)]` on a neighbourhood of `x₀`, the functional `g` is *locally*
functionally observable at `x₀`.

**The smallest model used here.**  A static state `x ∈ ℝ` (`ẋ = 0`, no input), reading
`h(x) = x²`.  Lie derivatives along `f = 0` vanish, so the observation space is spanned by `h`, and
`dh(x) = 2x dx`.  On `ℝ ∖ {0}`:

* the rank condition and Eq. 18 for `g(x) = x` hold at every point (`rank_condition_off_zero`,
  `gradient_span_off_zero`), so both source theorems give *local* conclusions everywhere there;
* yet `x` is not resolved on `ℝ ∖ {0}`: `1` and `-1` read alike (`state_not_resolved_off_zero`);
* the admitted family `x > 0` supplies what the local theorem cannot (`resolved_on_positive`);
* a whole criterion — the tolerance `x² ≤ 1` — is resolved everywhere while the value is not
  (`tolerance_resolved`, with `state_not_resolved_off_zero`).

The source theorems themselves (local weak observability, local functional observability) are not
formalized here; only their hypotheses are checked for this model.
-/

namespace B3A06.Nonlinear

open Cascade.Observation

/-- The reading. -/
noncomputable def h (x : ℝ) : ℝ := x ^ 2

/-- The rank condition: `dh(x) = 2x ≠ 0` off zero (one-dimensional state). -/
theorem rank_condition_off_zero (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt h (2 * x) x ∧ 2 * x ≠ 0 := by
  refine ⟨?_, mul_ne_zero two_ne_zero hx⟩
  have := hasDerivAt_pow 2 x
  have e : (fun x : ℝ => x ^ 2) = h := rfl
  rw [e] at this
  simpa using this

/-- Eq. 18 for the target `g(x) = x`: its gradient `1` lies in the span of `∇h(x) = 2x`. -/
theorem gradient_span_off_zero (x : ℝ) (hx : x ≠ 0) : ∃ c : ℝ, (1 : ℝ) = c * (2 * x) :=
  ⟨(2 * x)⁻¹, by field_simp⟩

/-- At `0` the span condition fails: `∇h(0) = 0`. -/
theorem gradient_span_fails_at_zero : ¬ ∃ c : ℝ, (1 : ℝ) = c * (2 * 0) := by
  rintro ⟨c, hc⟩; simp at hc

/-- **Global obstruction.**  On `ℝ ∖ {0}` the reading does not resolve the state. -/
theorem state_not_resolved_off_zero : ¬ Resolves {x : ℝ | x ≠ 0} h id := by
  intro hr
  have := hr 1 (by norm_num) (-1) (by norm_num) (by simp [h])
  norm_num at this

/-- The same, as N-r2's non-identifiability: no function of the reading answers "`x > 0`?". -/
theorem sign_nonidentifiable :
    ¬ ∃ f : ℝ → Bool, f (h 1) = decide ((1 : ℝ) > 0) ∧ f (h (-1)) = decide ((-1 : ℝ) > 0) :=
  Cascade.Abstraction.nonidentifiable h (fun x => decide (x > 0)) (by simp [h]) (by norm_num)

/-- **The admitted family supplies the missing global premise.** -/
theorem resolved_on_positive : Resolves {x : ℝ | 0 < x} h id := by
  intro x hx x' hx' hxx
  simp only [h] at hxx
  exact (pow_left_inj₀ (le_of_lt hx) (le_of_lt hx') two_ne_zero).1 hxx

/-- **A whole criterion settled while the value stays open.**  The tolerance `x² ≤ 1` is resolved
by the reading on the whole line. -/
theorem tolerance_resolved : Resolves Set.univ h (fun x => decide (x ^ 2 ≤ 1)) := by
  intro x _ x' _ hxx
  simp only [h] at hxx
  simp only [hxx]

end B3A06.Nonlinear
