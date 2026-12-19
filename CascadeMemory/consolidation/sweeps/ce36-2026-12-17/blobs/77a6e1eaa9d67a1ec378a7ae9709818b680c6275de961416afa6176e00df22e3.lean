import Cascade.Assembly
open Cascade
namespace ReuseTrial2
open Cascade.Assembly in
#time theorem survivors_point_trial {X Y I : Type} [DecidableEq I] [DecidableEq Y]
    (xs : List X) (ys : List Y) (α : X → I) (β : Y → I)
    {r : Y} (hr : r ∈ ys) (x : X) :
    x ∈ survivors xs ys α β (fun _ => true) (fun y => decide (y = r)) ↔ x ∈ xs ∧ α x = β r := by
  rw [survivors_mem_iff]
  simp only [jointList, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Cascade.Decomposition.mem_lprod, Bool.and_true]
  constructor
  · rintro ⟨⟨x',y⟩, ⟨⟨hx, hy⟩, h₁, h₂⟩, rfl⟩
    change y = r at h₂
    subst y
    exact ⟨hx, h₁⟩
  · rintro ⟨hx,he⟩
    exact ⟨(x,r), ⟨⟨hx,hr⟩, he,rfl⟩,rfl⟩
#print axioms survivors_point_trial
end ReuseTrial2
open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type ReuseTrial2.survivors_point_trial Cascade.Assembly.mem_survivors_point
