import Cascade.Answer.Which

/-!
# CE-22 (b): what `Cascade.Answer.which_functional` rests on

1. `graph_functional`: the whole mathematical content. A relation defined as "equals the value of
   a function" admits at most one related element. No Cascade notion and no axiom.
2. `which_functional_iff`: `Setting.which.Functional` is, by definitional unfolding (`Iff.rfl`),
   the statement about `WhichCorrect` alone. The routes, policy, registry, validation and
   `distinct` proof inside `Setting.which` play no part in the statement's meaning.
3. `whichCorrect_functional'` / `which_functional'`: the release results re-derived from
   `graph_functional`, so the proof's only Cascade input is that `WhichCorrect a` is the graph of
   a function of `a`.
4. `functional_of_correct_graph`: the same for any `Setting` whose `Correct` is a graph.
   This is the general fact every `Setting.Functional` instance of this form specializes.
-/

namespace CE22
open Cascade Cascade.Answer

/-- Equality to a function value is functional. -/
theorem graph_functional {α β : Sort _} (F : α → β) :
    ∀ a s t, s = F a → t = F a → s = t :=
  fun _ _ _ h1 h2 => h1.trans h2.symm

/-- The statement of `which_functional` unfolds to a statement about `WhichCorrect` alone. -/
theorem which_functional_iff :
    Setting.which.Functional ↔ ∀ a s t, WhichCorrect a s → WhichCorrect a t → s = t :=
  Iff.rfl

theorem whichCorrect_functional' : ∀ a s t, WhichCorrect a s → WhichCorrect a t → s = t :=
  graph_functional (fun a : WhichAsk =>
    (List.range a.I.nDesc).map fun x => (x, statusSem a.I a.qual a.body x))

theorem which_functional' : Setting.which.Functional :=
  which_functional_iff.mpr whichCorrect_functional'

/-- Any setting whose correctness relation is the graph of a function is functional. -/
theorem functional_of_correct_graph (S : Setting) (F : S.Q → S.A)
    (h : ∀ q a, S.Correct q a ↔ a = F q) : S.Functional :=
  fun q a b ha hb => graph_functional F q a b ((h q a).mp ha) ((h q b).mp hb)

/-- `Setting.which` is an instance, with `F` the declarative status list. -/
theorem which_functional'' : Setting.which.Functional :=
  functional_of_correct_graph Setting.which
    (fun a : WhichAsk => (List.range a.I.nDesc).map fun x => (x, statusSem a.I a.qual a.body x))
    (fun _ _ => Iff.rfl)

end CE22

#print axioms CE22.graph_functional
#print axioms CE22.which_functional_iff
#print axioms CE22.whichCorrect_functional'
#print axioms CE22.which_functional'
#print axioms CE22.functional_of_correct_graph
#print axioms CE22.which_functional''
#print axioms Cascade.Answer.which_functional
