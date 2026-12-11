import Cascade.Language.Polarity

/-!
# Where a condition sits: presupposition or body (B033)
-/

namespace B033
open Cascade Cascade.Language

variable {σ : Signature} {E : Type}

def inBody (q : Question σ) (c : Formula σ) : Question σ :=
  { q with body := .and c q.body }

def inPresup (q : Question σ) (c : Formula σ) : Question σ :=
  { q with presup := .and q.presup c }

theorem placement_yes (q : Question σ) (c : Formula σ) (J : Interp σ E) :
    (inBody q c).answer J = Ans.yes ↔ (inPresup q c).answer J = Ans.yes := by
  rw [(Question.answer_eq_iff_cond _ J).1, (Question.answer_eq_iff_cond _ J).1]
  simp only [Question.yesCond, inBody, inPresup, sat]
  tauto

theorem placement_no_of_presup (q : Question σ) (c : Formula σ) (J : Interp σ E)
    (h : (inPresup q c).answer J = Ans.no) : (inBody q c).answer J = Ans.no := by
  rw [(Question.answer_eq_iff_cond _ J).2.1] at h ⊢
  simp only [Question.noCond, inBody, inPresup, sat] at h ⊢
  tauto

theorem placement_no_split (q : Question σ) (c : Formula σ) (J : Interp σ E)
    (h : (inBody q c).answer J = Ans.no) :
    ((inPresup q c).answer J = Ans.no ∧ sat J Assign.empty c) ∨
    ((inPresup q c).answer J = Ans.inapplicable ∧ ¬ sat J Assign.empty c) := by
  rw [(Question.answer_eq_iff_cond _ J).2.1] at h
  rw [(Question.answer_eq_iff_cond _ J).2.1, (Question.answer_eq_iff_cond _ J).2.2]
  simp only [Question.noCond, Question.inapCond, inBody, inPresup, sat] at h ⊢
  by_cases hc : sat J Assign.empty c <;> tauto

theorem presup_no_establishes (q : Question σ) (c : Formula σ) (Γ : Set (Interp σ E))
    (h : ∀ J ∈ Γ, (inPresup q c).answer J = Ans.no) : ∀ J ∈ Γ, sat J Assign.empty c := by
  intro J hJ
  have h1 := h J hJ
  rw [(Question.answer_eq_iff_cond _ J).2.1] at h1
  simp only [Question.noCond, inPresup, sat] at h1
  exact h1.1.2

theorem body_no_iff (q : Question σ) (c : Formula σ) (J : Interp σ E) :
    (inBody q c).answer J = Ans.no ↔
      sat J Assign.empty q.presup ∧ ¬ (sat J Assign.empty c ∧ sat J Assign.empty q.body) := by
  rw [(Question.answer_eq_iff_cond _ J).2.1]
  simp only [Question.noCond, inBody, sat]

end B033
