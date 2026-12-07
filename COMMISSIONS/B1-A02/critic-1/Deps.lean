import COMMISSIONS.«B1-A02».SeparatorBridge

/-! Dependency audit for `B1A02.SeparatorBridge` (transitive, within Cascade/B1A02 names). -/

open Lean Elab Command Cascade.TreeFamily

namespace B1A02.Critic1Deps

partial def collect (env : Environment) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n then return seen
  let seen := seen.insert n
  let some ci := env.find? n | return seen
  let refs := ci.type.getUsedConstants ++
    ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
  let mut s := seen
  for r in refs do
    if (`Cascade).isPrefixOf r || (`B1A02).isPrefixOf r then s := collect env r s
  return s

elab "#deps " id:ident : command => do
  let env ← getEnv
  let n := id.getId
  let found := (env.find? n).isSome
  let hasVal := ((env.find? n).bind (·.value? (allowOpaque := true))).isSome
  let s := collect env n {}
  let watch := [``Tree.separator, ``Tree.separator_fits, ``Forest.exists_fits_iff,
    ``Forest.msgs_eq_trees, ``Forest.fits_append, ``Forest.admits_msgs_iff, ``Tree.mem_feasible,
    ``Tree.cut_image, ``Tree.fits_edge_join, ``Tree.amalg_cut, ``Tree.fieldEq_cut,
    ``Forest.fits_append_split]
  let hits := watch.filter (s.contains ·)
  logInfo m!"{n} found={found} value={hasVal} reached={s.size}\nuses: {hits}"

#deps B1A02.SeparatorBridge.iface_of_join
#deps B1A02.SeparatorBridge.feasible_append_of_cut_image
#deps B1A02.SeparatorBridge.feasible_single
#deps B1A02.SeparatorBridge.separator_via_cut
#deps B1A02.SeparatorBridge.separator_via_cut_eq
#deps Cascade.TreeFamily.Tree.separator

end B1A02.Critic1Deps
