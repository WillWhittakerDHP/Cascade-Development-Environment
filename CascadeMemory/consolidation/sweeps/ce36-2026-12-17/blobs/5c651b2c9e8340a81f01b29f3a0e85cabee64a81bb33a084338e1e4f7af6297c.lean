import Organization.Lift
open Cascade
namespace ReuseTrial2
open Organization.Lift Organization.Lift.UnmetWitnesses in
#time theorem same_witness_trial :
    let S' : Fin 4 → Fin 4 → Prop := fun x y => x = 1 ∧ y = 3
    Ex R U V ∧ Ex S' V W ∧ Ex (compVia R S' V) U W := by
  intro S'
  refine ⟨⟨0, rfl, 1, by simp [V], rfl, rfl⟩, ⟨1, by simp [V], 3, rfl, rfl, rfl⟩, ?_⟩
  apply ex_compVia_iff.mpr
  exact ⟨1, ⟨⟨0, rfl, rfl, rfl⟩, by simp [V]⟩, 3, rfl, rfl, rfl⟩
#print axioms same_witness_trial
end ReuseTrial2
open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type ReuseTrial2.same_witness_trial Organization.Lift.UnmetWitnesses.same_witness_control
