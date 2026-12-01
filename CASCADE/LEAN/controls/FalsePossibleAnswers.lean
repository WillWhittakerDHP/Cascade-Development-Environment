import Cascade.Answer.Tree

/-! Adverse control (must fail to elaborate): a route of the tree setting that replaces the list of
possible answers of every underdetermined verdict by `[42]`.  The field `Route.agree` cannot be
supplied: correctness of a node question (`Cascade.TreeFamily.NodeQuestion.Correct`) requires the same
possible answers as the verdict over the joint family, up to their order, and at a leaf of the shared
witness they are `0`, `1` and `2`.  The same fact, as a theorem, is
`Cascade.Answer.treeLocal_possible_answers_matter`. -/

open Cascade Cascade.Answer Cascade.TreeFamily Cascade.Listed

def replaceListsExec (Q : NodeQuestion ℕ ℕ) : RouteOut (Verdict ℕ) :=
  match Q.tree.fieldAt Q.path Q.ask with
  | some (.underdetermined _) => .answer (.underdetermined [42])
  | some (.determined a) => .answer (.determined a)
  | some .noAdmissible => .answer .noAdmissible
  | none => .decline (.malformed "no node")

def replaceListsRoute : Route TreeRoute (NodeQuestion ℕ ℕ) (Verdict ℕ) NodeQuestion.Correct where
  id := .localField
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := replaceListsExec
  agree := fun Q v _ h => by
    unfold replaceListsExec at h
    split at h
    · rename_i l hl
      cases h
      have hc := Tree.fieldAt_correct Q.tree Q.ask hl
      unfold NodeQuestion.Correct
      revert hc
      cases eval Q.tree.joint (fun s => Q.ask ((valAt s Q.path).getD default)) <;> simp [Agree]
    · rename_i a ha; cases h; exact Tree.fieldAt_correct Q.tree Q.ask ha
    · rename_i ha; cases h; exact Tree.fieldAt_correct Q.tree Q.ask ha
    · cases h
