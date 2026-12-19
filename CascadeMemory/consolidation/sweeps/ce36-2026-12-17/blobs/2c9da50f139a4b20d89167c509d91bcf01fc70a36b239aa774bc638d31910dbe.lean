import Inquiry.Revision
open Cascade
namespace ReuseTrial
open Inquiry in
#time theorem append_answer_trial (I : Input) (M : List Law) (q : Question) (W : World)
    (hp : lawsBelow I.laws.length q.presup = true) (hb : lawsBelow I.laws.length q.body = true) :
    answerOf (appendLaws I M) q W = answerOf I q W := by
  classical
  unfold answerOf
  have e1 : fsem (appendLaws I M) W (appendLaws I M).laws [] q.presup ↔ fsem I W I.laws [] q.presup := by
    rw [fsem_congr I (appendLaws I M) rfl rfl]; exact fsem_laws_append I W I.laws M [] _ hp
  have e2 : fsem (appendLaws I M) W (appendLaws I M).laws [] q.body ↔ fsem I W I.laws [] q.body := by
    rw [fsem_congr I (appendLaws I M) rfl rfl]; exact fsem_laws_append I W I.laws M [] _ hb
  exact if_congr e1 (if_congr e2 rfl rfl) rfl
#print axioms append_answer_trial
end ReuseTrial
open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type ReuseTrial.append_answer_trial Inquiry.answerOf_appendLaws
