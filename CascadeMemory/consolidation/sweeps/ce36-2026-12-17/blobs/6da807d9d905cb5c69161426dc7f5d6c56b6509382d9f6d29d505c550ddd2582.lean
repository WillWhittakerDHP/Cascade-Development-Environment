import Cascade.Assembly
open Cascade
namespace ReuseTrial
#time theorem empty_join_trial :
    let Γ₁ : Set Bool := {true}
    let Γ₂ : Set Bool := {false}
    Γ₁.Nonempty ∧ Γ₂.Nonempty ∧ Assembly.join Γ₁ Γ₂ (fun x y => x = y) = ∅ := by
  intro Γ₁ Γ₂
  refine ⟨⟨true, rfl⟩, ⟨false, rfl⟩, ?_⟩
  have hd : Disjoint Γ₁ Γ₂ := Set.disjoint_singleton.mpr (by decide)
  ext ⟨x,y⟩
  simp only [Assembly.join, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx, hy, rfl⟩
  exact Set.disjoint_left.mp hd hx hy
#print axioms empty_join_trial
end ReuseTrial
open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type ReuseTrial.empty_join_trial Cascade.Assembly.EmptyJoin.no_admissible
