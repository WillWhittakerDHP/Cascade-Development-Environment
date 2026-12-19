import Inquiry.Evidence
open Cascade
namespace ReuseTrial2
open Inquiry Inquiry.Examples in
#time theorem semantic_trial {I I' : Input} {q : Question} (hA : ∀ W, Admissible I' W ↔ Admissible I W)
    (hq : ∀ W, answerOf I' q W = answerOf I q W) : semanticAnswer I' q = semanticAnswer I q := by
  have hP : ∀ a, PossibleAns I' q a ↔ PossibleAns I q a := fun a => by
    unfold PossibleAns
    exact exists_congr fun W => and_congr (hA W) (by rw [hq W])
  have k := fun a => (hP a).trans (possSem_has I q a).symm
  unfold semanticAnswer
  congr 1
  cases h : possSem I q with
  | mk y n i =>
    apply Inquiry.Examples.possSem_eq
    · simpa [h, Poss.has] using k .yes
    · simpa [h, Poss.has] using k .no
    · simpa [h, Poss.has] using k .inapplicable
#print axioms semantic_trial
end ReuseTrial2
open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type ReuseTrial2.semantic_trial Inquiry.semanticAnswer_congr
