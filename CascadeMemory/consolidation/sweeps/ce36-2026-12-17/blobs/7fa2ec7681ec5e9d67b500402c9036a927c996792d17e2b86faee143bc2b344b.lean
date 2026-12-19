import Cascade.Sufficiency
open Cascade
namespace ReuseTrial
#time theorem mixed_trial {M V : Type} {α : M → V} {e : M → Prop} {m m' : M}
    (hα : α m = α m') (he : e m) (hne : ¬ e m') :
    α '' {m} = α '' {m'} ∧ (Family.restrict {m} e).Nonempty ∧ Family.restrict {m'} e = ∅ := by
  refine ⟨by simp [hα], ⟨m, rfl, he⟩, ?_⟩
  change ({m'} : Set M) ∩ {x | e x} = ∅
  rw [Set.inter_comm]
  exact Set.inter_singleton_of_notMem hne
#print axioms mixed_trial
end ReuseTrial
open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type ReuseTrial.mixed_trial Cascade.Sufficiency.same_image_different_survivors
