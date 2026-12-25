import CascadeMemory.Records.PoolingCertificates.RetainedPatterns
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Values that a record of patterns bounds

A reading fixes several coordinates at once, and a record keeps the joint patterns on chosen sets of them.  If a
quantity varies by at most `u i` when coordinate `i` changes, then for each set `s` whose joint patterns are kept, the
coordinates outside `s` cost at most the sum of their `u i`: a value within `ε` for every reading of one family is
within `ε` plus that sum for every reading of a family with the same record (`within_of_same_patterns`).
-/

set_option autoImplicit false

namespace Cascade.Records.PoolingCertificates

variable {I V : Type*}

open Classical in
theorem within_of_same_patterns [Fintype I] {𝒮 : Set (Finset I)} {F G : Set (Case I V)}
    (h : FutureTests.Calculus.Same (patterns 𝒮) F G) {s : Finset I} (hs : s ∈ 𝒮) {q : Case I V → ℝ} {u : I → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hq : ∀ x y, |q x - q y| ≤ ∑ i with x i ≠ y i, u i) {a ε : ℝ}
    (hF : ∀ x ∈ F, |q x - a| ≤ ε) : ∀ x ∈ G, |q x - a| ≤ ε + ∑ i ∈ sᶜ, u i := by
  intro x hx
  obtain ⟨y, hy, e⟩ := (h _ ⟨s, hs, x, rfl⟩).2 ⟨x, hx, fun _ _ => rfl⟩
  have : ∑ i with x i ≠ y i, u i ≤ ∑ i ∈ sᶜ, u i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_compl.2 fun his => (Finset.mem_filter.1 hi).2 (e i his))
      fun i _ _ => hu i
  linarith [abs_sub_le (q x) (q y) a, hq x y, hF y hy]

end Cascade.Records.PoolingCertificates
