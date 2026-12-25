import CascadeMemory.Reference.Kinds.Existence

/-!
# Recoding *inapplicable* as *no*

Recoding one answer `a` as another `b` leaves the field of a question unchanged exactly when `a` is not a
possible answer (`field_recoded_iff`), and determines `b` on a nonempty family exactly when every case answers
`a` or `b` (`determined_recoded_iff`): with *inapplicable* recoded as *no*, a question that applies in no case
gets a determined *no*.  The neutral reading of the negated attribute is the gap-fixing negation of the neutral
reading (`neutralRead_not`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Kinds.Existence

open Cascade.Answer Cascade.Language

section Recode
variable {M A : Type} [DecidableEq A] {a b : A} (Γ : Set M) (q : M → A)

theorem field_recoded_iff (h : a ≠ b) :
    Field Γ (Function.update id a b ∘ q) = Field Γ q ↔ a ∉ Field Γ q := by
  refine ⟨fun e ha => ?_, fun ha => Field.congr fun m hm => ?_⟩
  · obtain ⟨m, -, hm⟩ := e ▸ ha
    by_cases hq : q m = a <;> simp_all
  · exact Function.update_of_ne (fun e => ha ⟨m, hm, e⟩) _ _

theorem determined_recoded_iff :
    Field.Determined Γ (Function.update id a b ∘ q) b ↔ Γ.Nonempty ∧ ∀ m ∈ Γ, q m = a ∨ q m = b := by
  refine and_congr_right fun _ => forall₂_congr fun m _ => ?_
  by_cases hq : q m = a <;> simp [hq]

end Recode

theorem neutralRead_not {C : Type} (val : C → Bool) (w : DualCase C) :
    neutralRead (fun c => !val c) w = GapCodes.neg (neutralRead val w) := by
  unfold neutralRead
  cases innerRef w with
  | none => rfl
  | some c => cases h : val c <;> simp [h, GapCodes.neg]

end Cascade.Reference.Kinds.Existence
