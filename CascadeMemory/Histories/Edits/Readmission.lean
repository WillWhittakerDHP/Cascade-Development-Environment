import CascadeMemory.Histories.Edits.EditTargets

/-!
# Withdrawals and readmissions change no content and no law

No sequence of withdrawals and readmissions changes a content or a law (`foldl_withdraw_readmit_content_law`): when an
entry was asserted with two different contents, these acts cannot remove the later content and return the earlier one.
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits

variable {M E C A : Type} [DecidableEq E]

theorem foldl_withdraw_readmit_content_law (S : Setup M E) (pol : Edits.Policy E C) (l : History M E C A)
    (hl : ∀ ev ∈ l, ∃ e, ev = .withdraw e ∨ ev = .readmit e) (s : St M E C) :
    (l.foldl (step S pol) s).content = s.content ∧ (l.foldl (step S pol) s).law = s.law := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons ev l ih =>
    obtain ⟨e, rfl | rfl⟩ := hl ev (by simp) <;> exact ih (fun ev h => hl ev (by simp [h])) _

end Cascade.Histories.Edits
