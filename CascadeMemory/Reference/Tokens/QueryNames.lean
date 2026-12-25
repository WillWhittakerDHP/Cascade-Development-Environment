import CascadeMemory.Reference.Tokens.Identification

/-!
# A question names bearers too

The verdict is invariant when candidates, supplier, constraints, laws and question are renamed by one permutation of
the bearers (`BearerRenaming.semanticAnswerA_ren`).  Carrying the candidate 0 to 5 while the question already asks about
bearer 5 merges two names and changes the verdict (`merging_question_name_changes_answer`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Tokens

theorem merging_question_name_changes_answer (A : Atoms) :
    semanticAnswerA A (Iat 0) ⟨.tt, .exists_ 5⟩ = .underdetermined ⟨true, true, false⟩ ∧
      semanticAnswerA A (Iat 5) ⟨.tt, .exists_ 5⟩ = .determined .yes := by
  constructor
  · rw [Examples.Supplied.verdict_of ⟨true, true, false⟩]; · rfl
    have adm (e : Bool) : AdmissibleA A (Iat 0) ⟨(Wat 0).ref, fun b => b == 0 || e, fun _ _ => false⟩ := by
      refine ⟨(adm_Wat A 0).dom, fun d b _ h => ?_, by simp [Iat], by simp [Iat]⟩
      obtain ⟨-, rfl⟩ : d = 0 ∧ 0 = b := by simpa [Wat] using h
      rfl
    rintro (_ | _ | _)
    · exact iff_of_true rfl ⟨_, adm true, by simp [answerOfA, fsemA]⟩
    · exact iff_of_true rfl ⟨_, adm false, by simp [answerOfA, fsemA]⟩
    · exact iff_of_false (by simp [Poss.has]) fun ⟨W, _, h⟩ => by simp [answerOfA, fsemA] at h; split at h <;> cases h
  · rw [Examples.Supplied.verdict_of ⟨true, false, false⟩]; · rfl
    have h : ∀ W, AdmissibleA A (Iat 5) W → answerOfA A (Iat 5) ⟨.tt, .exists_ 5⟩ W = .yes := fun W hW => by
      simp [answerOfA, fsemA, hW.exist 0 5 (by simp [Iat]) (ref_of_adm hW)]
    intro a
    refine ⟨fun ha => ⟨Wat 5, adm_Wat A 5, (h _ (adm_Wat A 5)).trans ?_⟩, ?_⟩
    · cases a <;> simp_all [Poss.has]
    · rintro ⟨W, hW, rfl⟩; rw [h W hW]; rfl

end Cascade.Reference.Tokens
