import Cascade.DescriptionCount
open Cascade
namespace ReuseTrial2
open Cascade.DescriptionCount in
#time theorem exact_functional_trial (a : CountQuestion) (x y : CountAnswer) (hx : Exact a x)
    (hy : Exact a y) : x = y := by
  cases x with
  | noAdmissible =>
    cases y with
    | noAdmissible => rfl
    | possible ks => exact absurd hy.1 hx
  | possible ks =>
    cases y with
    | noAdmissible => exact absurd hx.1 hy
    | possible ks' =>
      congr 1
      have nd : ks.Nodup := hx.2.2.1.imp (fun h => Nat.ne_of_lt h)
      have nd' : ks'.Nodup := hy.2.2.1.imp (fun h => Nat.ne_of_lt h)
      have perm : ks.Perm ks' := (List.perm_ext_iff_of_nodup nd nd').2
        (fun k => (hx.2.1 k).symm.trans (hy.2.1 k))
      exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => (Nat.lt_asymm hab hba).elim)
        hx.2.2.1 hy.2.2.1 perm
#print axioms exact_functional_trial
end ReuseTrial2
open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type ReuseTrial2.exact_functional_trial Cascade.DescriptionCount.exact_functional
