import Research.B1B90.Transversal
import RECOVERIES.«B1-A04».Critic1

/-!
# B1-B90: what a listed explanation's constraint set is, as a hitting set

Corollaries of the transversal characterization (Transversal.lean) and critic-1's
`explain_isSupport` (section C8 of RECOVERIES/B1-A04/Critic1.lean, imported): in each of the three cases, the
constraint set `Listed.explain` returns meets, minimally, the set of constraints violated by each
listed table whose answer is unwanted. (B1-B90 critic-1 independently proved the two non-determined
cases in workspace critic-b1b90-c1.)
-/

namespace B1B90
open Cascade.Language Cascade.Support

variable {σ : Signature}

/-- **Determined.** -/
theorem explain_determined_minimal_transversal (L : Listed σ) (q : Question σ) {a S W}
    (h : L.explain q = .determined a S W) :
    {p | p ∈ S} ⊆ {p | p < L.constraints.length} ∧
      (∀ m ∈ L.tables, m.answer q ∈ {b | b ≠ a} →
        ({p | p ∈ S} ∩ viol (fun p (m : Table σ) => L.premise p m = true)
          {p | p < L.constraints.length} m).Nonempty) ∧
      ∀ T, T ⊂ {p | p ∈ S} → ¬ ∀ m ∈ L.tables, m.answer q ∈ {b | b ≠ a} →
        (T ∩ viol (fun p (m : Table σ) => L.premise p m = true)
          {p | p < L.constraints.length} m).Nonempty := by
  have := B1A04C1.explain_isSupport L q
  rw [h] at this
  exact (isSupport_iff_minimal_transversal _ _ _ _).1 this

/-- **No admissible situation.** Every listed table violates a constraint of `c`, minimally. -/
theorem explain_noAdmissible_minimal_transversal (L : Listed σ) (q : Question σ) {c}
    (h : L.explain q = .noAdmissible c) :
    {p | p ∈ c} ⊆ {p | p < L.constraints.length} ∧
      (∀ m ∈ L.tables, m.answer q ∈ Set.univ →
        ({p | p ∈ c} ∩ viol (fun p (m : Table σ) => L.premise p m = true)
          {p | p < L.constraints.length} m).Nonempty) ∧
      ∀ T, T ⊂ {p | p ∈ c} → ¬ ∀ m ∈ L.tables, m.answer q ∈ Set.univ →
        (T ∩ viol (fun p (m : Table σ) => L.premise p m = true)
          {p | p < L.constraints.length} m).Nonempty := by
  have := B1A04C1.explain_isSupport L q
  rw [h] at this
  exact (isSupport_iff_minimal_transversal _ _ _ _).1 this

/-- **Underdetermined.** Every listed table with an unwitnessed answer violates a constraint of
`S`, minimally. -/
theorem explain_underdetermined_minimal_transversal (L : Listed σ) (q : Question σ) {ws S}
    (h : L.explain q = .underdetermined ws S) :
    {p | p ∈ S} ⊆ {p | p < L.constraints.length} ∧
      (∀ m ∈ L.tables, m.answer q ∈ {b | ¬ ∃ W, (b, W) ∈ ws} →
        ({p | p ∈ S} ∩ viol (fun p (m : Table σ) => L.premise p m = true)
          {p | p < L.constraints.length} m).Nonempty) ∧
      ∀ T, T ⊂ {p | p ∈ S} → ¬ ∀ m ∈ L.tables, m.answer q ∈ {b | ¬ ∃ W, (b, W) ∈ ws} →
        (T ∩ viol (fun p (m : Table σ) => L.premise p m = true)
          {p | p < L.constraints.length} m).Nonempty := by
  have := B1A04C1.explain_isSupport L q
  rw [h] at this
  exact (isSupport_iff_minimal_transversal _ _ _ _).1 this

end B1B90
