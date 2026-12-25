import CascadeMemory.Answer.Readings.PoolingForms
import Mathlib.Basic.Real.Basic

/-!
# Location within a tolerance

Under each admitted reading the cases lie within `η` of that reading's own centre, and the centres lie within `δ` of
one value.  One place then locates all the pooled cases to within `w`, whatever the readings and cases, exactly when
`η + δ ≤ w` (`located_pool_within_iff`).  For given readings and cases the exact condition is on the pairs of pooled
cases: `Cascade.Records.PoolingCertificates.exists_within_iff` with `pairwise_pool_iff`.
-/

set_option autoImplicit false

namespace Cascade.Answer.Readings.Pooling.Located

open Sufficiency.PointDetermination (ext)

theorem located_pool_within_iff {η δ w : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ) :
    (∀ (R S : Type) (A : Set R) (J : R → Set S) (f : S → ℝ) (c : R → ℝ) (v : ℝ),
      (∀ r ∈ A, |c r - v| ≤ δ) → (∀ r ∈ A, ∀ x ∈ J r, |f x - c r| ≤ η) →
        LocatedBy (fun a x => |f x - a| ≤ w) (ext J A)) ↔ η + δ ≤ w := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h Bool Bool Set.univ (fun r => {r}) (fun b => if b then η + δ else -(η + δ))
      (fun b => if b then δ else -δ) 0 (by simp [abs_of_nonneg hδ]) (by simp [abs_of_nonneg hη, add_comm η δ])
    have h₁ := abs_le.1 (ha true ⟨true, trivial, rfl⟩)
    have h₂ := abs_le.1 (ha false ⟨false, trivial, rfl⟩)
    simp only [if_true, Bool.false_eq_true, if_false] at h₁ h₂
    linarith [h₁.2, h₂.1]
  · rintro hw R S A J f c v hc hf
    exact ⟨v, fun x ⟨r, hr, hx⟩ => (abs_sub_le _ (c r) _).trans ((add_le_add (hf r hr x hx) (hc r hr)).trans hw)⟩

end Cascade.Answer.Readings.Pooling.Located
