import Cascade.Sufficiency
open Cascade
namespace ReuseTrial
#time theorem recognizes_trial {M V : Type} {D : Set M} {α : M → V} {e : M → Prop} :
    Sufficiency.Recognizes D α e ↔ ∃ ē : V → Prop, ∀ m ∈ D, (e m ↔ ē (α m)) := by
  constructor
  · intro h
    let f : D → V := fun m => α m
    let g : D → Prop := fun m => e m
    have hf : Function.FactorsThrough g f := fun {a b} hab => propext (h a a.property b b.property hab)
    refine ⟨Function.extend f g (fun _ => False), ?_⟩
    intro m hm
    change g ⟨m, hm⟩ ↔ Function.extend f g (fun _ => False) (f ⟨m,hm⟩)
    rw [hf.extend_apply]
  · rintro ⟨ē, hē⟩ m hm m' hm' hα
    rw [hē m hm, hē m' hm', hα]
#print axioms recognizes_trial
end ReuseTrial
open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type ReuseTrial.recognizes_trial Cascade.Sufficiency.recognizes_iff_factor
