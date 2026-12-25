import Cascade.Language.Basic
import CascadeMemory.Language.GapCodes.PairCode

/-!
# A determined no against a determined collapsed false

The collapse keeps only the test for yes.  Its false is determined over a nonempty family exactly when presupposition
and body hold together in no member, which leaves open that the presupposition fails.  A determined no asks in
addition that the presupposition hold in every member.
-/

set_option autoImplicit false

namespace Cascade.Language.Presupposition

open Cascade.Answer.Field
open GapCodes (collapse)

variable {σ : Signature} {E : Type} (q : Question σ) (Γ : Set (Interp σ E))

theorem determined_collapse_false_iff : Determined Γ (fun J => collapse (q.answer J)) false ↔
    Γ.Nonempty ∧ ∀ J ∈ Γ, ¬ (sat J Assign.empty q.presup ∧ sat J Assign.empty q.body) := by
  refine and_congr_right fun _ => forall₂_congr fun J _ => ?_
  rw [← q.answer_yes_iff J]
  cases h : q.answer J <;> simp [collapse, h]

theorem determined_no_iff_collapse : Determined Γ q.answer .no ↔
    Determined Γ (fun J => collapse (q.answer J)) false ∧ ∀ J ∈ Γ, sat J Assign.empty q.presup := by
  rw [determined_collapse_false_iff]
  simp only [Determined, Question.answer_no_iff, and_assoc, ← forall₂_and]
  exact and_congr_right fun _ => forall₂_congr fun J _ => by tauto

end Cascade.Language.Presupposition
