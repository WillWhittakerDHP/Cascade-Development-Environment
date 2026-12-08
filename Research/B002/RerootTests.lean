import Research.B002.Reroot

/-! # B002 — tests and constant scans for `Research.B002.Reroot` -/

namespace Research.B002.Reroot.Example
open Cascade.Assembly Cascade.TreeFamily Research.B002 Research.B002.Reroot

/-- Root `{0,1}`; child A `{0,1,2}` with `root ≤ A`, which has a leaf child B `{0,1,2}` with `B ≤ A`;
leaf child C `{0,1}` with `root ≠ C`. -/
def B : Forest ℕ := .cons (fun p a => decide (a ≤ p)) [0, 1, 2] .nil .nil
def kidsT : Forest ℕ :=
  .cons (fun p a => decide (p ≤ a)) [0, 1, 2] B (.cons (fun p a => p != a) [0, 1] .nil .nil)
def T : Tree ℕ := ⟨[0, 1], kidsT⟩

theorem sub0 : T.sub [0] = some ⟨[0, 1, 2], B⟩ := rfl
theorem sub00 : T.sub [0, 0] = some ⟨[0, 1, 2], .nil⟩ := rfl
theorem sub1 : T.sub [1] = some ⟨[0, 1], .nil⟩ := rfl

#eval T.joint.length
#eval (T.reroot [0]).joint.length
#eval T.joint.map (rerootAsg [0, 0])

/-- Computed (u = A, internal non-root): the relabelling round-trips through `Tree.unreroot` on every
assignment, lands in the rerooted family, the two families have equal size, and `asgAt s [0]` is the
inside half. -/
theorem check0 :
    T.joint.all (fun s => T.unreroot [0] (rerootAsg [0] s) == s &&
        (T.reroot [0]).joint.contains (rerootAsg [0] s) &&
        asgAt s [0] == some (((T.reroot [0]).cut 1).ins (rerootAsg [0] s))) = true ∧
      T.joint.length = (T.reroot [0]).joint.length ∧ T.joint.length = 11 := by
  decide

/-- Computed (u = B, a leaf at depth 2; boundary): same checks, cut after `0` subtrees. -/
theorem check00 :
    T.joint.all (fun s => T.unreroot [0, 0] (rerootAsg [0, 0] s) == s &&
        (T.reroot [0, 0]).joint.contains (rerootAsg [0, 0] s) &&
        asgAt s [0, 0] == some (((T.reroot [0, 0]).cut 0).ins (rerootAsg [0, 0] s))) = true ∧
      T.joint.length = (T.reroot [0, 0]).joint.length := by
  decide

/-- Computed (u = C, a leaf at depth 1). -/
theorem check1 :
    T.joint.all (fun s => T.unreroot [1] (rerootAsg [1] s) == s &&
        (T.reroot [1]).joint.contains (rerootAsg [1] s) &&
        asgAt s [1] == some (((T.reroot [1]).cut 0).ins (rerootAsg [1] s))) = true ∧
      T.joint.length = (T.reroot [1]).joint.length := by
  decide

/-- Semantic instance of R2 at A: the node cut of `T`'s own family is the fibre product. -/
example : ∃ (c' : ℕ → ℕ → Bool) (t' : Tree ℕ),
    (T.reroot [0]).kids = B.append (.cons c' t'.vals t'.kids .nil) ∧
    (fun s => (((T.reroot [0]).cut 1).ins (rerootAsg [0] s),
        ((T.reroot [0]).cut 1).out (rerootAsg [0] s))) '' {s | T.Fits s} =
      join {x | (⟨[0, 1, 2], B⟩ : Tree ℕ).Fits x}
        {y | (⟨[0, 1, 2], .cons c' t'.vals t'.kids .nil⟩ : Tree ℕ).Fits y} (fun x y => x.1 = y.1) :=
  node_cut_image T sub0 (List.cons_ne_nil _ _)

/-- Boundary: an empty family (C has no values). The bijection is between empty families. -/
def T₀ : Tree ℕ := ⟨[0, 1], .cons (fun p a => decide (p ≤ a)) [0, 1, 2] B (.cons (fun _ _ => true) [] .nil .nil)⟩

theorem check_empty : T₀.joint = [] ∧ (T₀.reroot [0]).joint = [] := by decide

/-- Computed: the separator's two sides agree on `T` (root feasible values `[0, 1]`) — consistent with
`separator_of_cut`. -/
theorem feasible_T : T.feasible = [0, 1] := by decide

end Research.B002.Reroot.Example

/-! ## Uncapped constant scans (same traversal as the critic's `reachAll`) -/

open Lean in
partial def Research.B002.Reroot.reachAll (env : Environment) (root : Name) : NameSet :=
  go {} #[root]
where
  go (seen : NameSet) (todo : Array Name) : NameSet :=
    if todo.isEmpty then seen else
    let n := todo.back!
    let todo := todo.pop
    if seen.contains n then go seen todo else
    let seen := seen.insert n
    match env.find? n with
    | some ci => go seen (ci.getUsedConstantsAsSet.toList.foldl (fun t c => t.push c) todo)
    | none => go seen todo

open Lean Elab Command in
elab "#reroot_scan " root:ident targets:ident* : command => do
  let r := Research.B002.Reroot.reachAll (← getEnv) root.getId
  let hits := targets.filter (fun t => r.contains t.getId) |>.map (·.getId)
  logInfo m!"{root.getId}: uncapped {r.size}; hits {hits.toList}"

-- R3: must hit none of the first six; the last four are the route actually used.
#reroot_scan Research.B002.Reroot.separator_of_cut Cascade.TreeFamily.Tree.separator
  Cascade.TreeFamily.Forest.msgs_eq_trees Cascade.TreeFamily.Forest.admits_msgs_iff
  Cascade.TreeFamily.Tree.mem_feasible Cascade.TreeFamily.Tree.separator_fits
  Cascade.TreeFamily.Forest.exists_fits_iff
  Research.B002.iface_of_ins_ident Research.B002.ins_image_cut Cascade.TreeFamily.Tree.fits_edge_join
  Cascade.TreeFamily.Tree.cut_image
#reroot_scan Research.B002.Reroot.sep_fits_peel Cascade.TreeFamily.Tree.separator
  Cascade.TreeFamily.Forest.msgs_eq_trees Cascade.TreeFamily.Forest.admits_msgs_iff
  Cascade.TreeFamily.Tree.mem_feasible Cascade.TreeFamily.Tree.separator_fits
  Cascade.TreeFamily.Forest.exists_fits_iff
-- R2: route through `cut_image_at` / `Tree.cut_image`; must not reach `amalg_cut`/`amalg_at`.
#reroot_scan Research.B002.Reroot.amalg_own Cascade.TreeFamily.Tree.amalg_cut
  Cascade.TreeFamily.Tree.amalg_at Cascade.TreeFamily.Tree.fieldEq_cut Cascade.TreeFamily.Tree.cut_image
  Research.B002.cut_image_at Cascade.TreeFamily.Tree.reroot_fits
#reroot_scan Research.B002.Reroot.node_cut_image Cascade.TreeFamily.Tree.amalg_cut
  Cascade.TreeFamily.Tree.amalg_at Cascade.TreeFamily.Tree.reroot_fits
-- Controls: the scan detects the release's own dependencies.
#reroot_scan Cascade.TreeFamily.Tree.separator Cascade.TreeFamily.Forest.msgs_eq_trees
  Cascade.TreeFamily.Forest.admits_msgs_iff
#reroot_scan Cascade.TreeFamily.Tree.mem_feasible Cascade.TreeFamily.Forest.admits_msgs_iff

#print axioms Research.B002.Reroot.rerootEquiv
#print axioms Research.B002.Reroot.image_rerootAsg
#print axioms Research.B002.Reroot.asgAt_rerootAsg
#print axioms Research.B002.Reroot.valAt_rerootAsg
#print axioms Research.B002.Reroot.node_cut_image
#print axioms Research.B002.Reroot.amalg_own
#print axioms Research.B002.Reroot.amalg_own_plain
#print axioms Research.B002.Reroot.sep_fits_peel
#print axioms Research.B002.Reroot.separator_of_cut
#print axioms Research.B002.Reroot.edge_cut_iff_node_cut
#print axioms Research.B002.Reroot.node_pair_is_cut
#print axioms Research.B002.Reroot.Example.check0
