import Cascade.DescriptionCount
open Cascade Cascade.Answer Cascade.FinHigraph
open scoped Pointwise
namespace Cascade.DescriptionCount
#time theorem reuse_exact_functional (a : CountQuestion) (x y : CountAnswer) (hx : Exact a x)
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
      exact List.Pairwise.eq_of_mem_iff hx.2.2.1 hy.2.2.1
        (fun k => (hx.2.1 k).symm.trans (hy.2.1 k))
#print axioms reuse_exact_functional
end Cascade.DescriptionCount
open Lean Elab Command Meta in
elab "#same_type " a:ident b:ident : command => do
  liftTermElabM do
    let ai ← getConstInfo a.getId
    let bi ← getConstInfo b.getId
    unless (← isDefEq ai.type bi.type) do
      throwError "Types differ: {a.getId} and {b.getId}"
    logInfo m!"same type: {a.getId} = {b.getId}"
#same_type Cascade.DescriptionCount.reuse_exact_functional Cascade.DescriptionCount.exact_functional
