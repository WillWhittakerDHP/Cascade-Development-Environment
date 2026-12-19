import Reduce.Context
import Combined.Semantics
open Cascade
namespace ReuseTrial2
open Reduce Prep in
#time theorem ctx_trial {K : List Lit} {W : World} (hK : ∀ l ∈ K, l.Holds W) {e e' : GEdge}
    (h : ctxEdge K e = some e') : e'.src = e.src ∧ e'.dst = e.dst ∧ (e'.gate.Holds W ↔ e.gate.Holds W) := by
  have he := Combined.ctxEdge_endpointPreserving K e e' h
  refine ⟨he.1, he.2, ?_⟩
  unfold ctxEdge at h
  split at h
  · cases h
  · rename_i hg
    injection h with h; subst h
    have := gEval3_sound hK e.gate true hg
    simp [Gate.Holds, this]
  · injection h with h; subst h
    exact Iff.rfl
#print axioms ctx_trial
end ReuseTrial2
open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type ReuseTrial2.ctx_trial Reduce.ctxEdge_some
