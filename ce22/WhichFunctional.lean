import Cascade.Answer.Which

/-!
# CE-22 (b): what does `Cascade.Answer.which_functional` depend on?

`Setting.Functional S` reads only `S.Q`, `S.A`, `S.Correct`. `Setting.which.Correct` is
`WhichCorrect`, which says `st = F a` for one particular `F` (the list of declarative statuses).
Any relation of the form `st = F a` is functional, whatever `F` is. So the proof uses only
equality. The routes, policies, validation and route-correctness proofs stored in the setting
value play no part, though they are in the transitive closure of the compiled term.
-/

namespace CE22
open Cascade Cascade.Answer

/-- A relation that says "the answer is `F q`" is functional, for every `F`. -/
theorem functional_of_graph {Q A : Type} (F : Q → A) :
    ∀ q a b, a = F q → b = F q → a = b :=
  fun _ _ _ h1 h2 => h1.trans h2.symm

/-- The `which` setting's correctness relation is the `which` contract, definitionally. -/
example : Setting.which.Correct = WhichCorrect := rfl

/-- `which_functional` again, from the generic lemma, with nothing about `statusSem`. -/
theorem which_functional' : Setting.which.Functional :=
  fun a => functional_of_graph (fun a : WhichAsk =>
    (List.range a.I.nDesc).map fun x => (x, statusSem a.I a.qual a.body x)) a

/-- Any setting whose correctness relation is `WhichCorrect` is functional, whatever its routes,
policy, validation and registry: here with no routes at all. -/
def whichNoRoutes : Setting where
  name := "which (no routes)"
  Q := WhichAsk
  A := WhichStatus
  Correct := WhichCorrect
  Id := WhichRoute
  routes := [.status, .reference]
  routes_complete := fun r => by cases r <;> decide
  info := WhichRoute.info
  Policy := Unit
  default := ()
  validate := fun _ => none
  registry := fun _ => []
  distinct := fun _ => List.nodup_nil

theorem whichNoRoutes_functional : whichNoRoutes.Functional := whichCorrect_functional

/-- The content of `statusSem` is irrelevant: replacing it by any function keeps functionality. -/
theorem functional_any_status (s : Input → Fml → Fml → Nat → Verdict) :
    ∀ (a : WhichAsk) (st st' : WhichStatus),
      st = (List.range a.I.nDesc).map (fun x => (x, s a.I a.qual a.body x)) →
      st' = (List.range a.I.nDesc).map (fun x => (x, s a.I a.qual a.body x)) → st = st' :=
  fun _ _ _ h1 h2 => h1.trans h2.symm

end CE22

#print axioms CE22.functional_of_graph
#print axioms CE22.which_functional'
#print axioms CE22.whichNoRoutes_functional
#print axioms Cascade.Answer.whichCorrect_functional
#print axioms Cascade.Answer.which_functional
