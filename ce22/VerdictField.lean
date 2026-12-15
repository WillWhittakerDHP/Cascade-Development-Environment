import Cascade.Language.Basic

/-!
# CE-22 — a verdict of the general language is exactly its answer field

`Cascade.Language.Question.verdict_eq_of_field_eq` gives one direction.  The converse holds because
`Verdict.ofPoss` is injective (an underdetermined verdict carries its possible-answer set).  So a scope
report's comparison "the same verdict with fewer premises" (`Cascade.Answer.Scope`, relational
setting) is a comparison of answer fields, which `CE22.SupportBridge.field_eq_iff_excludes_compl` turns
into an exclusion in the sense of `Cascade.Support`.  Not adopted.
-/

namespace CE22.VerdictField
open Cascade Cascade.Language

theorem ofPoss_injective : Function.Injective Verdict.ofPoss := by
  rintro ⟨_ | _, _ | _, _ | _⟩ ⟨_ | _, _ | _, _ | _⟩ h <;> simp_all [Verdict.ofPoss]

variable {σ : Signature} {E E' : Type}

/-- **Same verdict iff same answer field.** -/
theorem verdict_eq_iff_field_eq (q : Question σ) {Γ : Set (Interp σ E)} {Γ' : Set (Interp σ E')} :
    q.verdict Γ = q.verdict Γ' ↔ q.field Γ = q.field Γ' := by
  refine ⟨fun h => ?_, q.verdict_eq_of_field_eq⟩
  unfold Question.verdict at h
  have hp := ofPoss_injective h
  unfold Question.poss at hp
  simp only [Poss.mk.injEq, decide_eq_decide] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  ext b
  cases b
  · exact h1
  · exact h2
  · exact h3

end CE22.VerdictField
