import Cascade.Language.Canonical

/-!
# B1-A04 (lead) — definability on a finite listed family is upward closure

Research Lean, not adopted.  Built on Cascade 1.0.1.

On a finite list of visible supported tables, a sub-list is cut out by some positive existential
sentence (relative to the list) iff it is upward closed along homomorphisms within the list.  This
answers, for Cascade's semantics and listed visible tables, the migrated question
`2026-12-01-definable-answer-bounds`; it is `Cascade.Language.upset_defined` read relative to the
family.  Over an infinite family the family-relative analogue fails: `B1A04C1.relative_not_definable`
(B1-A04 critic-1, lab/critic-b1a04-c1 @ f90a8184, on the odd cycles together with the edge).
`Cascade.Language.OddCycle.upset_not_definable` is a different statement, about definability over
all interpretations, not relative to a family.

Also here: **the unconditional bottom half of §12.5** (`bottom_posEx_iff_hull`), proposed by B1-A04
librarian-1: for any family, a visible table decides "everywhere" for every positive existential
sentence iff it maps into every member and satisfies every positive existential sentence true
throughout the family.  The released `bottoms_iff_posEx_of_upset` is the case in which the second
condition can be replaced by "some member maps into it".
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

/-- **The unconditional bottom half of the converse of extremal decision.**  For any family `Γ` of
interpretations over `ℕ` (no tables, no definability hypothesis), a visible supported table `B`
decides "everywhere" for every positive existential sentence iff `B` maps into every member and
satisfies every positive existential sentence true throughout `Γ` (`B` lies in the positive
existential hull of `Γ`). -/
theorem bottom_posEx_iff_hull {Γ : Set (Interp σ ℕ)} {B : Table σ} (S : B.Support)
    (hB : B.toInterp.Visible) :
    (∀ φ : Formula σ, φ.PosEx →
        ((∀ I ∈ Γ, sat I Assign.empty φ) ↔ sat B.toInterp Assign.empty φ)) ↔
      (∀ I ∈ Γ, HomLE B.toInterp I) ∧
        ∀ φ : Formula σ, φ.PosEx → (∀ I ∈ Γ, sat I Assign.empty φ) → sat B.toInterp Assign.empty φ := by
  constructor
  · intro h
    refine ⟨fun I hI => ?_, fun φ hφ => (h φ hφ).1⟩
    exact (Table.sat_canon_iff S hB I).1
      ((h _ (Table.canon_posEx S)).2 (S.sat_canon_of_hom hB (Hom.id _)) I hI)
  · rintro ⟨hlow, hhull⟩ φ hφ
    exact ⟨hhull φ hφ, fun hs I hI => posEx_mono hφ _ _ (hlow I hI) hs⟩

end B1A04.Listed
