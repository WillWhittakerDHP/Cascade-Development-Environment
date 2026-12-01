import Cascade.Answer.Setting
import Cascade.TreeFamily

/-!
# Cascade.Answer.Tree — a question about one node of a tree-structured family

A question about the value at one node of a tree-structured family (`Cascade.TreeFamily.NodeQuestion`:
a tree of parts with local values and edge compatibilities, a path naming a node, and a question about
that node's value) is answered by the verdict over the node's exact feasible values
(`Cascade.TreeFamily.Tree.fieldAt`).  An answer is correct when it agrees with the verdict of the
question over the explicit joint family (`NodeQuestion.Correct`; agreement is `Cascade.Listed.Agree`:
the same kind of verdict, the same determined answer, and the same possible answers, in any order).  A
list of possible answers that differs from the true one other than in order is not correct
(`treeLocal_possible_answers_matter`).  *No admissible situation* is an answer.

The setting is a family of values, `Setting.tree α A`, indexed by the type of local values and the
type of answers: identifiers `TreeRoute`, no resource policy, validation `validateTree` (a path that
names no node of the tree is malformed), and one route, `tree/local-field` (`treeLocalFieldRoute`):
upward messages, rerooting at the node, the node's exact feasible values.  Every answer is correct
(`treeLocalField_agree`, from `Cascade.TreeFamily.Tree.fieldAt_correct`); the route declines exactly
on paths that name no node (`treeLocalField_declines_iff`), so on validated questions it always
answers.  The counted form of its pass computes the same feasible values
(`Cascade.TreeFamily.Tree.feasibleAtCount_fst`) with at most `Σ |D_u|·|D_v|` compatibility evaluations over
the edges (`Cascade.TreeFamily.Tree.feasibleAtCount_snd_le`); the joint family is never listed.  The account
(`Setting.Account.tree`) has two classes: validation refusals, and every other question, answered by
the route, which never declines there.
-/

namespace Cascade.TreeFamily
open Cascade.Listed

/-- A question about the value at one node of a tree family. -/
structure NodeQuestion (α A : Type) where
  tree : Tree α
  path : List ℕ
  ask : α → A

/-- Correctness of a verdict for a node question: it agrees with the verdict of the question over
the explicit joint family — the same kind, the same determined answer, the same possible answers up to
their order. -/
def NodeQuestion.Correct {α A : Type} [Inhabited α] [DecidableEq A] (Q : NodeQuestion α A)
    (v : Verdict A) : Prop :=
  Agree v (eval Q.tree.joint (fun s => Q.ask ((valAt s Q.path).getD default)))

end Cascade.TreeFamily

namespace Cascade.Answer
open Cascade.TreeFamily Cascade.Listed

/-- The routes of the tree setting. -/
inductive TreeRoute where
  /-- the node's exact feasible values, from upward messages of the tree rerooted at the node -/
  | localField
  deriving DecidableEq, Repr, Inhabited

variable {α A : Type} [Inhabited α] [DecidableEq A]

/-- Validation: the path names a node of the tree. -/
def validateTree (Q : NodeQuestion α A) : Option Decline :=
  if (Q.tree.sub Q.path).isSome then none else some (.malformed "the path names no node of the tree")

/-- The class test of the local-field route: the path names a node. -/
def treeLocalFieldCls (Q : NodeQuestion α A) : Bool := (Q.tree.sub Q.path).isSome

/-- The procedure of the local-field route. -/
def treeLocalFieldExec (Q : NodeQuestion α A) : RouteOut (Verdict A) :=
  match Q.tree.fieldAt Q.path Q.ask with
  | some v => .answer v
  | none => .decline (.malformed "the path names no node of the tree")

theorem treeLocalField_agree (Q : NodeQuestion α A) (v : Verdict A) (_ : treeLocalFieldCls Q = true)
    (h : treeLocalFieldExec Q = .answer v) : Q.Correct v := by
  unfold treeLocalFieldExec at h
  split at h
  · rename_i v' hv
    cases h
    exact Tree.fieldAt_correct Q.tree Q.ask hv
  · cases h

omit [Inhabited α] in
/-- The route declines exactly on paths that name no node. -/
theorem treeLocalField_declines_iff (Q : NodeQuestion α A) :
    (∃ d, treeLocalFieldExec Q = .decline d) ↔ Q.tree.sub Q.path = none := by
  rw [← Tree.fieldAt_refuses_iff Q.tree Q.path Q.ask]
  unfold treeLocalFieldExec
  cases Q.tree.fieldAt Q.path Q.ask <;> simp

omit [Inhabited α] in
/-- **On its class the route answers.** -/
theorem treeLocalField_answers (Q : NodeQuestion α A) (h : treeLocalFieldCls Q = true) :
    ∃ v, treeLocalFieldExec Q = .answer v := by
  unfold treeLocalFieldExec Tree.fieldAt
  simp only [treeLocalFieldCls] at h
  simp only [h, ite_true]
  exact ⟨_, rfl⟩

/-- **The local-field route.** -/
def treeLocalFieldRoute : Route TreeRoute (NodeQuestion α A) (Verdict A) NodeQuestion.Correct where
  id := .localField
  Pre := fun Q => treeLocalFieldCls Q = true
  cls := treeLocalFieldCls
  cls_sound := fun _ h => h
  exec := treeLocalFieldExec
  agree := treeLocalField_agree

/-- What is documented of the route of the tree setting. -/
def TreeRoute.info : TreeRoute → RouteInfo
  | .localField =>
    { label := "tree/local-field"
      question := "question about the value at one node of a tree-structured family, over the joint family"
      routeDecl := ``Cascade.Answer.treeLocalFieldRoute
      agreement := ``Cascade.Answer.treeLocalField_agree
      classTest := "the path names a node of the tree"
      procedure := "Cascade.TreeFamily.Tree.fieldAt: upward messages of the tree rerooted at the node, the node's exact feasible values; its counted form (Tree.feasibleAtCount) performs at most Σ |D_u|·|D_v| compatibility evaluations over the edges (no allowance)"
      declines := "exactly on paths that name no node (treeLocalField_declines_iff); never on validated questions" }

/-- The label of a route, as printed in replies and tables. -/
def TreeRoute.label (r : TreeRoute) : String := (TreeRoute.info r).label

variable (α A) in
/-- **The tree setting**: questions about one node of a tree-structured family with local values of
type `α` and answers of type `A`. -/
@[reducible] def Setting.tree : Setting where
  name := "tree family, one node"
  Q := NodeQuestion α A
  A := Verdict A
  Correct := NodeQuestion.Correct
  Id := TreeRoute
  routes := [.localField]
  routes_complete := fun r => by cases r; decide
  info := TreeRoute.info
  Policy := Unit
  default := ()
  validate := validateTree
  registry := fun _ => [treeLocalFieldRoute]
  distinct := fun _ => ids_nodup_of_eq (l := [.localField]) rfl (by decide)

variable (α A) in
/-- **The account of the tree setting.** -/
def Setting.Account.tree : (Setting.tree α A).Account where
  Class := Option Unit
  classes := [none, some ()]
  complete
    | none => by decide
    | some () => by decide
  classify := (Setting.tree α A).classifyValid fun _ => ()
  label
    | none => "tree family: refused by validation (the path names no node)"
    | some () => "tree family, one node"
  claim
    | none => .invalid fun _ h => Setting.classifyValid_none h
    | some () => .answers .localField fun _ Q hq => by
      have hv := (Setting.classifyValid_some hq).1
      have hc : treeLocalFieldCls Q = true := by
        change validateTree Q = none at hv
        unfold validateTree at hv
        split at hv
        · assumption
        · cases hv
      refine ⟨hv, treeLocalFieldRoute, List.mem_singleton_self _, rfl, hc, fun d hd => ?_⟩
      obtain ⟨v, hv'⟩ := treeLocalField_answers Q hc
      change treeLocalFieldExec Q = _ at hd
      rw [hv'] at hd; cases hd

/-- On the shared-witness instance the route answers `underdetermined` at a leaf, and declines a
path that names no node. -/
theorem treeLocalField_witness :
    treeLocalFieldExec (⟨Witness.tree, [0], id⟩ : NodeQuestion ℕ ℕ) = .answer (.underdetermined [0, 1, 2]) ∧
      treeLocalFieldExec (⟨Witness.tree, [5], id⟩ : NodeQuestion ℕ ℕ) =
        .decline (.malformed "the path names no node of the tree") := by
  decide

/-- **The possible answers are part of correctness.**  At a leaf of the shared witness the possible
answers are `0`, `1` and `2`: listing them in another order is correct, and a list with other answers is
not, so no route can certify it. -/
theorem treeLocal_possible_answers_matter :
    (⟨Witness.tree, [0], id⟩ : NodeQuestion ℕ ℕ).Correct (.underdetermined [2, 1, 0]) ∧
      ¬ (⟨Witness.tree, [0], id⟩ : NodeQuestion ℕ ℕ).Correct (.underdetermined [42]) ∧
      ¬ (⟨Witness.tree, [0], id⟩ : NodeQuestion ℕ ℕ).Correct (.underdetermined [0, 1]) := by
  unfold NodeQuestion.Correct
  decide

end Cascade.Answer
