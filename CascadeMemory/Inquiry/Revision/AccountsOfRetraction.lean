import CascadeMemory.Inquiry.Revision.Acts

/-!
# Three accounts of one retraction

Entry `0` is retracted.  Entry `1` is its copy, entered by another source, and entry `2` an independent report by the
source of entry `0`; all three say the same.  Withdrawing whatever the source said reopens the question.  Withdrawing
the identified entry with what rests on it leaves the question settled, and so does upholding an objection that
suspends its target alone (`famObj`); these two differ once entry `2` is withdrawn as well (`accounts_of_retraction`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

theorem accounts_of_retraction :
    let I : Inquiry Bool (Fin 3) := ⟨.univ, fun _ m => m = true, fun t s => t = 1 ∧ s = 0, .univ⟩
    let source : Fin 3 → Bool := ![false, true, false]
    let objected : Fin 3 → Status := ![.upheld, .none, .none]
    (I.withdraw {t | source t = source 0}).fam = .univ ∧
      (I.withdraw {0}).fam = {true} ∧ famObj I objected true = {true} ∧
      ((I.withdraw {0}).withdraw {2}).fam = .univ ∧ famObj (I.withdraw {2}) objected true = {true} := by
  intro I source objected
  have dep (t s : Fin 3) : I.Depends t s ↔ t = s ∨ t = 1 ∧ s = 0 := by
    refine ⟨fun h => ?_, ?_⟩
    · induction h with
      | refl => exact .inl rfl
      | tail _ h ih => obtain ⟨rfl, rfl⟩ := h; simp_all
    · rintro (rfl | h)
      exacts [.refl, .single h]
  rw [I.withdraw_withdraw]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext m <;>
    simp only [Inquiry.fam, famObj, Support.fam, Inquiry.withdraw, dep] <;>
    simp [I, source, objected, keeps, Fin.forall_fin_succ]

end Cascade.Inquiry.Revision
