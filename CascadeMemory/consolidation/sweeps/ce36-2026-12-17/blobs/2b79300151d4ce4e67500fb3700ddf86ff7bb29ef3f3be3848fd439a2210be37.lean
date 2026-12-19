import Inquiry.Evidence
open Cascade
namespace ReuseTrial2
open Inquiry Inquiry.Examples in
#time theorem accept_forgets_trial :
    (∀ W, Admissible (Inquiry.cond Ifree fanStill) W ↔ Admissible (Inquiry.cond Ifan fanStill) W) ∧
      Admissible Ifree (w1 true true false) ∧ ¬ Admissible Ifan (w1 true true false) := by
  refine ⟨fun W => ?_, adm_free _ _ _, fun h => fan_cons h (by simp [w1])⟩
  rw [admissible_cond_iff, admissible_cond_iff]
  have e : ∀ J : Input, J.nDesc = Ifree.nDesc → J.org = Ifree.org → J.laws = [] →
      (fsem J W J.laws [] fanStill ↔ fsem Ifree W [] [] fanStill) := by
    intro J hn ho hl; rw [hl]; exact fsem_congr Ifree J hn ho W [] [] fanStill
  rw [e Ifan rfl rfl rfl, e Ifree rfl rfl rfl]
  change (Admissible Ifree W ∧ fsem Ifree W [] [] fanStill) ↔
    Admissible (Inquiry.cond Ifree fanStill) W ∧ fsem Ifree W [] [] fanStill
  rw [admissible_cond_iff, e Ifree rfl rfl rfl, and_assoc, and_self]
#print axioms accept_forgets_trial
end ReuseTrial2
open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type ReuseTrial2.accept_forgets_trial Inquiry.accept_forgets
