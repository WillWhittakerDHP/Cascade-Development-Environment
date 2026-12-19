import Cascade.Language.Identifications
open Cascade
namespace ReuseTrial
open Form Cascade.Language Cascade.Language.Completions in
#time theorem exists_image_trial {P : Pres} (hs : P.struct = true) {G H : Comp} (hH : P.Completes H)
    (h : P.IsoLeafEquiv G H) (hne : H.leaves ≠ []) {a : ℕ} (ha : a ∈ G.leaves) :
    ∃ b ∈ H.leaves, ∀ x, P.den G x a → P.den H x b := by
  cases ho : G.owner a with
  | none =>
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨b, hb, fun _ => den_of_owner (Or.inl ho)⟩
  | some o =>
    obtain ⟨b, hb, hdb⟩ := (h.2.2 o).1 ⟨a, ha, o, ho, P.self_mem_ups o⟩
    refine ⟨b, hb, fun x ⟨o', ho', hx⟩ => ?_⟩
    rw [ho] at ho'; cases ho'
    exact P.den_up hs hH hb hdb hx
#print axioms exists_image_trial
end ReuseTrial
open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type ReuseTrial.exists_image_trial Cascade.Language.Completions.exists_image
