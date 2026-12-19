import Organization.Lift
open Cascade
namespace ReuseTrial
#time theorem matching_trial :
    Organization.Lift.Matching (fun _ _ : Bool => True) Set.univ Set.univ ∧
      ¬ Organization.Lift.RelBij (fun _ _ : Bool => True) Set.univ Set.univ := by
  refine ⟨⟨id, Function.bijective_id, fun _ => trivial⟩, fun ⟨h, _⟩ => ?_⟩
  obtain ⟨b, -, -, hu⟩ := h true trivial
  have e1 := hu true trivial trivial
  have e2 := hu false trivial trivial
  exact absurd (e1.trans e2.symm) (by decide)
#print axioms matching_trial
end ReuseTrial
open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type ReuseTrial.matching_trial Organization.Lift.Bicover.matching_not_relBij
