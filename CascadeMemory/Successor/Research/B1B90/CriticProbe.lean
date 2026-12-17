import Research.B1B90.ExplainTransversal

/-! critic-1 (B1-B90): the other two explain cases also give minimal transversals. -/

namespace B1B90Critic
open Cascade.Language Cascade.Support B1B90

variable {σ : Signature}

theorem explain_noAdmissible_minimal_hits (L : Listed σ) (q : Question σ) {c}
    (h : L.explain q = .noAdmissible c) :
    {p | p ∈ c} ⊆ {p | p < L.constraints.length} ∧
      Hits {m | m ∈ L.tables} (fun p (m : Table σ) => L.premise p m = true) (fun T => T.answer q)
        Set.univ {p | p < L.constraints.length} {p | p ∈ c} ∧
      ∀ T, T ⊂ {p | p ∈ c} → ¬ Hits {m | m ∈ L.tables} (fun p (m : Table σ) => L.premise p m = true)
        (fun T => T.answer q) Set.univ {p | p < L.constraints.length} T := by
  have := B1A04C1.explain_isSupport L q
  rw [h] at this
  exact (isSupport_iff_minimal_hits _ _ _ _).1 this

theorem explain_underdetermined_minimal_hits (L : Listed σ) (q : Question σ) {ws S}
    (h : L.explain q = .underdetermined ws S) :
    {p | p ∈ S} ⊆ {p | p < L.constraints.length} ∧
      Hits {m | m ∈ L.tables} (fun p (m : Table σ) => L.premise p m = true) (fun T => T.answer q)
        {b | ¬ ∃ W, (b, W) ∈ ws} {p | p < L.constraints.length} {p | p ∈ S} ∧
      ∀ T, T ⊂ {p | p ∈ S} → ¬ Hits {m | m ∈ L.tables} (fun p (m : Table σ) => L.premise p m = true)
        (fun T => T.answer q) {b | ¬ ∃ W, (b, W) ∈ ws} {p | p < L.constraints.length} T := by
  have := B1A04C1.explain_isSupport L q
  rw [h] at this
  exact (isSupport_iff_minimal_hits _ _ _ _).1 this

end B1B90Critic

#print axioms B1B90.isSupport_iff_minimal_hits
#print axioms B1B90.not_excludes_diff_iff
#print axioms B1B90.no_support_of_empty_viol
#print axioms B1B90.explain_determined_minimal_hits
#print axioms B1A04C1.explain_isSupport
