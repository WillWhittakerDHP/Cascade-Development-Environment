import CascadeMemory.Support.Transversals.ViolationFamily
import CascadeMemory.Bracket.Converse.Limits

/-!
# A listed explanation's constraint set as a hitting set

In each of its three cases the constraint set that `Listed.explain` returns is a support
(`Bracket.Converse.Limits.explain_isSupport`).  So it meets, minimally, the set of constraints violated by each listed
table whose answer is unwanted: an answer other than the determined one, any answer when no table is admissible, and an
answer without a witness when the question is left underdetermined.
-/

namespace Cascade.Support.Transversals
open Cascade.Language Cascade.Support

variable {σ : Signature}

theorem explain_determined_minimal_transversal (L : Listed σ) (q : Language.Question σ) {a S W}
    (h : L.explain q = .determined a S W) :
    {p | p ∈ S} ⊆ {p | p < L.constraints.length} ∧
      (∀ m ∈ L.tables, m.answer q ∈ {b | b ≠ a} →
        ({p | p ∈ S} ∩ viol (fun p (m : Table σ) => L.premise p m = true)
          {p | p < L.constraints.length} m).Nonempty) ∧
      ∀ T, T ⊂ {p | p ∈ S} → ¬ ∀ m ∈ L.tables, m.answer q ∈ {b | b ≠ a} →
        (T ∩ viol (fun p (m : Table σ) => L.premise p m = true)
          {p | p < L.constraints.length} m).Nonempty := by
  have := Bracket.Converse.Limits.explain_isSupport L q
  rw [h] at this
  exact (isSupport_iff_minimal_transversal _ _ _ _).1 this

theorem explain_noAdmissible_minimal_transversal (L : Listed σ) (q : Language.Question σ) {c}
    (h : L.explain q = .noAdmissible c) :
    {p | p ∈ c} ⊆ {p | p < L.constraints.length} ∧
      (∀ m ∈ L.tables, m.answer q ∈ Set.univ →
        ({p | p ∈ c} ∩ viol (fun p (m : Table σ) => L.premise p m = true)
          {p | p < L.constraints.length} m).Nonempty) ∧
      ∀ T, T ⊂ {p | p ∈ c} → ¬ ∀ m ∈ L.tables, m.answer q ∈ Set.univ →
        (T ∩ viol (fun p (m : Table σ) => L.premise p m = true)
          {p | p < L.constraints.length} m).Nonempty := by
  have := Bracket.Converse.Limits.explain_isSupport L q
  rw [h] at this
  exact (isSupport_iff_minimal_transversal _ _ _ _).1 this

theorem explain_underdetermined_minimal_transversal (L : Listed σ) (q : Language.Question σ) {ws S}
    (h : L.explain q = .underdetermined ws S) :
    {p | p ∈ S} ⊆ {p | p < L.constraints.length} ∧
      (∀ m ∈ L.tables, m.answer q ∈ {b | ¬ ∃ W, (b, W) ∈ ws} →
        ({p | p ∈ S} ∩ viol (fun p (m : Table σ) => L.premise p m = true)
          {p | p < L.constraints.length} m).Nonempty) ∧
      ∀ T, T ⊂ {p | p ∈ S} → ¬ ∀ m ∈ L.tables, m.answer q ∈ {b | ¬ ∃ W, (b, W) ∈ ws} →
        (T ∩ viol (fun p (m : Table σ) => L.premise p m = true)
          {p | p < L.constraints.length} m).Nonempty := by
  have := Bracket.Converse.Limits.explain_isSupport L q
  rw [h] at this
  exact (isSupport_iff_minimal_transversal _ _ _ _).1 this

end Cascade.Support.Transversals
