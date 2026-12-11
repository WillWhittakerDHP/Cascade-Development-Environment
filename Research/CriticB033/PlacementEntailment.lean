import Research.B033.Placement

/-!
# Placement: the exact sense of "only a presupposed condition is established" (critic of m7an829z)

Over any class Γ of interpretations, the body-form `no` entails `c` on Γ iff the presupposition
already entails `c` on Γ. And the presupposing form's `inapplicable` merges the body form's
`inapplicable` with the body form's `no`-where-`c`-fails: moving `c` is a reassignment from `no`
to `inapplicable`, not a refinement of the three-way partition.
-/

namespace CriticB033
open Cascade Cascade.Language B033

variable {σ : Signature} {E : Type}

theorem body_no_entails_iff (q : Question σ) (c : Formula σ) (Γ : Set (Interp σ E)) :
    (∀ J ∈ Γ, (inBody q c).answer J = Ans.no → sat J Assign.empty c) ↔
    (∀ J ∈ Γ, sat J Assign.empty q.presup → sat J Assign.empty c) := by
  constructor
  · intro h J hJ hp
    by_contra hc
    exact hc (h J hJ ((body_no_iff q c J).2 ⟨hp, fun h' => hc h'.1⟩))
  · intro h J hJ hno
    exact h J hJ ((body_no_iff q c J).1 hno).1

theorem presup_inap_iff (q : Question σ) (c : Formula σ) (J : Interp σ E) :
    (inPresup q c).answer J = Ans.inapplicable ↔
      (inBody q c).answer J = Ans.inapplicable ∨
      ((inBody q c).answer J = Ans.no ∧ ¬ sat J Assign.empty c) := by
  rw [(Question.answer_eq_iff_cond _ J).2.2, (Question.answer_eq_iff_cond _ J).2.2,
    (Question.answer_eq_iff_cond _ J).2.1]
  simp only [Question.noCond, Question.inapCond, inBody, inPresup, sat]
  tauto

end CriticB033
