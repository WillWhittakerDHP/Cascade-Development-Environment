import Cascade.Language.Polarity

/-!
# A condition in the presupposition or in the body

A condition `c` of a question can be asked with the body (`inBody`) or presupposed (`inPresup`).  The two forms answer
yes in the same interpretations (`placement_yes`), and otherwise differ only where the first answers no and `c` fails:
there the second is inapplicable (`inPresup_answer`).  So a no of the second establishes `c`, while over a family `Γ` a
no of the first entails `c` iff the presupposition of `q` already entails `c` there (`body_no_entails_iff`).
-/

namespace Cascade.Language.Presupposition.Placement
open Cascade Cascade.Language

variable {σ : Signature} {E : Type}

/-- The question that asks `c` together with the body. -/
def inBody (q : Question σ) (c : Formula σ) : Question σ :=
  { q with body := .and c q.body }

/-- The question that presupposes `c` together with the presupposition of `q`. -/
def inPresup (q : Question σ) (c : Formula σ) : Question σ :=
  { q with presup := .and q.presup c }

open Classical in
theorem inPresup_answer (q : Question σ) (c : Formula σ) (J : Interp σ E) :
    (inPresup q c).answer J =
      if (inBody q c).answer J = .no ∧ ¬ sat J Assign.empty c then .inapplicable else (inBody q c).answer J := by
  by_cases hp : sat J Assign.empty q.presup <;> by_cases hc : sat J Assign.empty c <;>
    by_cases hb : sat J Assign.empty q.body <;> simp [Question.answer, inPresup, inBody, sat, hp, hc, hb]

theorem placement_yes (q : Question σ) (c : Formula σ) (J : Interp σ E) :
    (inBody q c).answer J = Ans.yes ↔ (inPresup q c).answer J = Ans.yes := by
  rw [inPresup_answer]; split_ifs with h <;> simp [h]

theorem body_no_entails_iff (q : Question σ) (c : Formula σ) (Γ : Set (Interp σ E)) :
    (∀ J ∈ Γ, (inBody q c).answer J = Ans.no → sat J Assign.empty c) ↔
    (∀ J ∈ Γ, sat J Assign.empty q.presup → sat J Assign.empty c) := by
  refine forall₂_congr fun J _ => ?_
  rw [Question.answer_no_iff]
  simp only [inBody, sat]
  tauto

end Cascade.Language.Presupposition.Placement
