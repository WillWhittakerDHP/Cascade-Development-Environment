import Cascade.Answer.Which

/-!
# CE-22 (b): what does `Cascade.Answer.which_functional` depend on?

Its mathematics is one fact: a relation of the form `R q a :↔ a = F q` (the graph of a function)
admits at most one answer per question. Nothing about `F` is used.
-/

namespace CE22.WhichFunctional
open Cascade Cascade.Answer

/-- The whole mathematical content, with no Cascade declaration in it. -/
theorem graph_functional {Q A : Type} (F : Q → A) :
    ∀ q a b, a = F q → b = F q → a = b :=
  fun _ _ _ h1 h2 => h1.trans h2.symm

/-- The same fact for any setting whose correctness relation is a graph: routes, registry,
validation and policy play no part. -/
theorem setting_functional_of_graph (S : Setting) (F : S.Q → S.A)
    (hS : ∀ q a, S.Correct q a ↔ a = F q) : S.Functional :=
  fun q a b h1 h2 => graph_functional F q a b ((hS q a).1 h1) ((hS q b).1 h2)

/-- `which_functional`, re-derived from the graph lemma alone. The function is `statusSem`'s
table, but any function would do. -/
theorem which_functional' : Setting.which.Functional :=
  setting_functional_of_graph Setting.which
    (fun a => (List.range a.I.nDesc).map fun x => (x, statusSem a.I a.qual a.body x))
    (fun _ _ => Iff.rfl)

/-- The table is arbitrary: replace `statusSem` by any per-description function and the
relation stays functional. So no fact about admissibility, `WhichHolds`, verdicts or search is used. -/
theorem whichCorrect_shape_functional (f : WhichAsk → Nat → Verdict) :
    ∀ a (s t : WhichStatus),
      s = (List.range a.I.nDesc).map (fun x => (x, f a x)) →
      t = (List.range a.I.nDesc).map (fun x => (x, f a x)) → s = t :=
  fun a s t => graph_functional (fun a => (List.range a.I.nDesc).map (fun x => (x, f a x))) a s t

/-- A setting with the same correctness relation as `Setting.which` but with *no routes at all*
is functional by the same proof: the registry (which carries the 600-odd proved declarations)
is not involved. -/
def whichNoRoutes : Setting where
  name := "which (no routes)"
  Q := WhichAsk
  A := WhichStatus
  Correct := WhichCorrect
  Id := Unit
  routes := [()]
  routes_complete := fun _ => List.mem_singleton_self _
  info := fun _ => { label := "", question := "", routeDecl := .anonymous, agreement := .anonymous,
                     classTest := "", procedure := "", declines := "" }
  Policy := Unit
  default := ()
  validate := fun _ => none
  registry := fun _ => []
  distinct := fun _ => List.nodup_nil

theorem whichNoRoutes_functional : whichNoRoutes.Functional := whichCorrect_functional

end CE22.WhichFunctional

-- Axiom reports, for the account.
#print axioms CE22.WhichFunctional.graph_functional
#print axioms CE22.WhichFunctional.whichCorrect_shape_functional
#print axioms CE22.WhichFunctional.whichNoRoutes_functional
#print axioms CE22.WhichFunctional.which_functional'
#print axioms Cascade.Answer.which_functional
