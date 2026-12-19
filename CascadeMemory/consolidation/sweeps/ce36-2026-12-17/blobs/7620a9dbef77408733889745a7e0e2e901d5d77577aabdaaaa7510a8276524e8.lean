import Cascade.Standin.Presence
import Cascade.Standin.Candidates
open Cascade
namespace ReuseTrial
#time theorem witness_join_trial {n : ℕ} {F G : Set ((List (Fin n) × List Prep.GEdge) × World)}
    {S T : List (Fin n)} {ℓ : Nat} {t u : Standin.Witnesses n}
    (ht : Standin.WitnessSpec F S T ℓ t) (hu : Standin.WitnessSpec G S T ℓ u) :
    Standin.WitnessSpec (F ∪ G) S T ℓ (t.join u) := by
  exact Standin.witnessSpecBy_join (ans := Standin.answerAt S T ℓ) ht hu
#print axioms witness_join_trial
end ReuseTrial
open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type ReuseTrial.witness_join_trial Cascade.Standin.witnessSpec_join
