import Cascade.Language.Canonical

/-!
# Presupposing that every constant of the body denotes

The standard question `std φ` of a sentence presupposes that each constant it mentions denotes (`sat_std_presup`).  Its
possible answers include inapplicable exactly when some mentioned constant denotes nothing in some member of the family
(`inapplicable_mem_std_iff`).  So if it has a determined yes or no, every mentioned constant denotes in every member.
-/

set_option autoImplicit false

namespace Cascade.Language.Presupposition

open Cascade Cascade.Language

variable {σ : Signature} {E : Type}

/-- The question whether `φ`, presupposing that every constant mentioned in `φ` denotes. -/
def std (φ : Formula σ) : Question σ :=
  ⟨φ.names.foldr (fun c ψ => .and (.eq (.const c) (.const c)) ψ) .tt, φ⟩

theorem sat_std_presup (φ : Formula σ) (J : Interp σ E) :
    sat J Assign.empty (std φ).presup ↔ ∀ c ∈ φ.names, J.const c ≠ none := by
  simp only [std]
  induction φ.names with
  | nil => simp [sat]
  | cons c l ih => simp [sat, ih, Term.eval, Option.ne_none_iff_exists']

theorem inapplicable_mem_std_iff (φ : Formula σ) (Γ : Set (Interp σ E)) :
    .inapplicable ∈ (std φ).field Γ ↔ ∃ c ∈ φ.names, ∃ J ∈ Γ, J.const c = none := by
  simp only [Question.field, Answer.Field.mem_iff, Question.answer_inapplicable_iff, sat_std_presup, not_forall,
    not_not, exists_prop]
  tauto

end Cascade.Language.Presupposition
