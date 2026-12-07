import Cascade.Language.Canonical

/-!
# B1-A04 (lead) — definability on a finite listed family is upward closure

Research Lean, not adopted.  Built on Cascade 1.0.1.

On a finite list of visible supported tables, a sub-list is cut out by some positive existential
sentence (relative to the list) iff it is upward closed along homomorphisms within the list.  This
answers, for Cascade's semantics and listed visible tables, the migrated question
`2026-12-01-definable-answer-bounds`; it is `Cascade.Language.upset_defined` read relative to the
family.  Over infinite families the analogue fails (`Cascade.Language.OddCycle.upset_not_definable`).
-/

namespace B1A04.Listed
open Cascade.Language

variable {σ : Signature}

/-- **Positive existential definability on a listed family is upward closure within it.** -/
theorem definable_iff_upClosed (ts : List (Table σ))
    (hts : ∀ U ∈ ts, U.Supported ∧ U.toInterp.Visible) (P : Table σ → Prop) :
    (∃ φ : Formula σ, φ.PosEx ∧ ∀ V ∈ ts, (sat V.toInterp Assign.empty φ ↔ P V)) ↔
      (∀ U ∈ ts, ∀ V ∈ ts, HomLE U.toInterp V.toInterp → P U → P V) := by
  classical
  constructor
  · rintro ⟨φ, hφ, hdef⟩ U hU V hV hUV hPU
    exact (hdef V hV).1 (posEx_mono hφ _ _ hUV ((hdef U hU).2 hPU))
  · intro hup
    obtain ⟨φ, hφ, hd⟩ := upset_defined (ts.filter fun U => decide (P U))
      fun U hU => hts U (List.mem_filter.1 hU).1
    refine ⟨φ, hφ, fun V hV => ?_⟩
    rw [hd ℕ V.toInterp]
    constructor
    · rintro ⟨U, hU, hUV⟩
      obtain ⟨hU, hPU⟩ := List.mem_filter.1 hU
      exact hup U hU V hV hUV (of_decide_eq_true hPU)
    · intro hPV
      exact ⟨V, List.mem_filter.2 ⟨hV, decide_eq_true hPV⟩, ⟨Hom.id _⟩⟩

end B1A04.Listed
