import Transversal
import ExplainCopy

/-!
# B1-B90: what a listed explanation's constraint set is, as a hitting set

Corollary of the transversal characterization (Transversal.lean) and critic-1's
`explain_isSupport` (copied verbatim in ExplainCopy.lean): the constraint set `Listed.explain`
returns meets, minimally, the set of constraints violated by each listed table whose answer is
unwanted.
-/

namespace B1B90
open Cascade.Language Cascade.Support

variable {σ : Signature}

/-- **The determined case.** If `explain` says *determined a* with constraint set `S`, then every
listed table answering some `b ≠ a` violates a constraint of `S`, and no proper subset of `S`
meets every such violation set. -/
theorem explain_determined_minimal_hits (L : Listed σ) (q : Question σ) {a S W}
    (h : L.explain q = .determined a S W) :
    {p | p ∈ S} ⊆ {p | p < L.constraints.length} ∧
      Hits {m | m ∈ L.tables} (fun p (m : Table σ) => L.premise p m = true) (fun T => T.answer q)
        {b | b ≠ a} {p | p < L.constraints.length} {p | p ∈ S} ∧
      ∀ T, T ⊂ {p | p ∈ S} → ¬ Hits {m | m ∈ L.tables} (fun p (m : Table σ) => L.premise p m = true)
        (fun T => T.answer q) {b | b ≠ a} {p | p < L.constraints.length} T := by
  have := B1A04C1.explain_isSupport L q
  rw [h] at this
  exact (isSupport_iff_minimal_hits _ _ _ _).1 this

end B1B90
