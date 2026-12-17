import Research.B002.CutTree

/-! Critic probes for B002 cut claim (critic-1). -/

namespace Research.B002.Critic
open Cascade.Assembly Cascade.TreeFamily Research.B002

variable {α : Type}

/-- (ii) is a corollary of the adopted `Tree.cut_image` through the abstract direction alone:
no separate appeal to `Forest.fits_append` is needed once `cut_image` is in hand. -/
theorem ins_image_cut' (vals : List α) (F G : Forest α) :
    (Tree.cut ⟨vals, F.append G⟩ F.len).ins '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      {x | x ∈ {x | (⟨vals, F⟩ : Tree α).Fits x} ∧
        ∃ y ∈ {y | (⟨vals, G⟩ : Tree α).Fits y}, x.1 = y.1} :=
  ins_image_of_image_eq_join _ _ _ (Tree.cut_image vals F G)

/-- With the side sets taken to be the realized halves, (ii) and (iii) hold for every PreSurgery,
so T1 collapses to `Amalg ↔ image = join of projections` (i.e. `irect_iff`). -/
theorem proj_conditions_trivial {M X Y I : Type} {Γ : Set M} (S : PreSurgery Γ X Y I) :
    S.ins '' Γ = {x | x ∈ S.ins '' Γ ∧ ∃ y ∈ S.out '' Γ, S.ι x = S.κ y} ∧
    S.out '' Γ = {y | y ∈ S.out '' Γ ∧ ∃ x ∈ S.ins '' Γ, S.ι x = S.κ y} := by
  constructor
  · ext x; constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m, hm, rfl⟩, S.out m, ⟨m, hm, rfl⟩, S.compat m hm⟩
    · exact fun h => h.1
  · ext y; constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m, hm, rfl⟩, S.ins m, ⟨m, hm, rfl⟩, S.compat m hm⟩
    · exact fun h => h.1

/-! Edge cut: root values {false,true}, one leaf child {false,true}, compatibility `p ≤ a`
(i.e. `!p || a`).  By `Tree.fits_edge_join` the family is the join of child halves and parent
halves over `c y.1 x.1`; on the feasible halves that relation is not difunctional, so no
single-valued interface (ι, κ) represents it there. -/

def leaf : Tree Bool := ⟨[false, true], .nil⟩
def cle : Bool → Bool → Bool := fun p a => !p || a
def edgeT : Tree Bool := ⟨[false, true], .cons cle leaf.vals leaf.kids .nil⟩

theorem leaf_fits (a : Bool) : leaf.Fits (a, .nil) := by
  cases a <;> simp [leaf, Tree.Fits, Forest.Fits]

theorem rest_fits (p : Bool) : (⟨[false, true], .nil⟩ : Tree Bool).Fits (p, .nil) := by
  cases p <;> simp [Tree.Fits, Forest.Fits]

theorem edge_not_eq_interface :
    ¬ ∃ (I : Type) (ι : Bool × Labels Bool → I) (κ : Bool × Labels Bool → I),
      ∀ x y, (x, y) ∈ join {x | leaf.Fits x} {y | (⟨[false, true], .nil⟩ : Tree Bool).Fits y}
          (fun x y => cle y.1 x.1 = true) ↔
        (x, y) ∈ join {x | leaf.Fits x} {y | (⟨[false, true], .nil⟩ : Tree Bool).Fits y}
          (fun x y => ι x = κ y) := by
  rintro ⟨I, ι, κ, h⟩
  have k : ∀ a p : Bool, cle p a = true →
      ι (a, .nil) = κ (p, .nil) := fun a p hc =>
    ((h (a, .nil) (p, .nil)).1 ⟨leaf_fits a, rest_fits p, hc⟩).2.2
  have e1 := k false false rfl
  have e2 := k true false rfl
  have e3 := k true true rfl
  have : ι (false, .nil) = κ (true, .nil) := by rw [e1, ← e2, e3]
  have hm := (h (false, .nil) (true, .nil)).2 ⟨leaf_fits false, rest_fits true, this⟩
  exact absurd hm.2.2 (by decide)

/-- The edge-cut family is genuinely that join (pointwise, from the adopted theorem). -/
example (p a : Bool) (ka ra : Labels Bool) :
    edgeT.Fits (p, .cons a ka ra) ↔
      ((a, ka), (p, ra)) ∈ join {x | leaf.Fits x} {y | (⟨[false, true], .nil⟩ : Tree Bool).Fits y}
        (fun x y => cle y.1 x.1 = true) :=
  Tree.fits_edge_join _ _ _ _ p a ka ra

end Research.B002.Critic

/-! Uncapped reachability scan, with sizes. -/
open Lean in
partial def Research.B002.Critic.reachAll (env : Environment) (root : Name) : NameSet :=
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
elab "#critic_scan " root:ident targets:ident* : command => do
  let env ← getEnv
  let r := Research.B002.Critic.reachAll env root.getId
  let capped := Research.B002.reach env root.getId
  let hits := targets.filter (fun t => r.contains t.getId) |>.map (·.getId)
  logInfo m!"{root.getId}: uncapped {r.size}, capped {capped.size}; hits {hits.toList}"

#critic_scan Research.B002.amalg_cut_of_cut_image Cascade.TreeFamily.Tree.amalg_cut Cascade.TreeFamily.Tree.amalg_at Cascade.TreeFamily.Tree.fieldEq_cut Cascade.TreeFamily.Forest.fits_append
#critic_scan Research.B002.fieldEq_cut_of_cut_image Cascade.TreeFamily.Tree.amalg_cut Cascade.TreeFamily.Tree.amalg_at Cascade.TreeFamily.Tree.fieldEq_cut Cascade.Assembly.fieldEq_iff_amalg
#critic_scan Research.B002.amalg_at_of_cut_image_at Cascade.TreeFamily.Tree.amalg_cut Cascade.TreeFamily.Tree.amalg_at Cascade.TreeFamily.Tree.fieldEq_cut
#critic_scan Cascade.TreeFamily.Tree.cut_image Cascade.TreeFamily.Tree.amalg_cut Cascade.TreeFamily.Tree.amalg_at
#critic_scan Research.B002.ins_image_cut Cascade.TreeFamily.Tree.amalg_cut Cascade.TreeFamily.Tree.cut_image Cascade.TreeFamily.Forest.fits_append Cascade.TreeFamily.Forest.fits_append_split
#critic_scan Research.B002.Critic.ins_image_cut' Cascade.TreeFamily.Tree.amalg_cut Cascade.TreeFamily.Tree.cut_image

#print axioms Research.B002.Critic.edge_not_eq_interface
#print axioms Research.B002.Critic.ins_image_cut'
#print axioms Research.B002.Critic.proj_conditions_trivial
