import Cascade.Answer.Which
/-! CE-22 VC2: what the mathematics of `Cascade.Answer.which_functional` needs.

`which_functional : Setting.which.Functional := whichCorrect_functional`.
Its compiled `uses` closure (index) is 639 Cascade declarations in 24 modules, because the
statement mentions the packaged value `Setting.which`, whose body carries the route registry
(`whichRoutes` → closure route, reference fallback, their agreement proofs, the frontier and
chain machinery).  Below: the content is functionality of a relation of the form `st = f a`,
which holds for every `f`; neither the routes nor the meaning of `statusSem` are used. -/
open Cascade Cascade.Answer

/-- Any "equals a function value" relation is functional.  No Cascade declaration involved. -/
theorem eqForm_functional {Q A : Type _} (f : Q → A) :
    ∀ q (s t : A), s = f q → t = f q → s = t := by
  intro q s t h1 h2; rw [h1, h2]

/-- `Setting.which.Functional` from the generic lemma: the only Cascade fact used is that
`Setting.which.Correct` unfolds to `WhichCorrect`, which unfolds to an equation. -/
theorem which_functional' : Setting.which.Functional :=
  fun a s t h1 h2 =>
    eqForm_functional (fun a : WhichAsk => (List.range a.I.nDesc).map fun x =>
      (x, statusSem a.I a.qual a.body x)) a s t h1 h2

/-- The status semantics is irrelevant: replace `statusSem` by an arbitrary `g`; the
relation is still functional, by the same one-line proof. -/
theorem whichCorrect_functional_any (g : Input → Fml → Fml → Nat → Verdict) :
    ∀ (a : WhichAsk) (s t : WhichStatus),
      s = (List.range a.I.nDesc).map (fun x => (x, g a.I a.qual a.body x)) →
      t = (List.range a.I.nDesc).map (fun x => (x, g a.I a.qual a.body x)) → s = t :=
  fun a => eqForm_functional (fun a : WhichAsk =>
    (List.range a.I.nDesc).map (fun x => (x, g a.I a.qual a.body x))) a

/-- The packaged setting's correctness field is definitionally `WhichCorrect`. -/
example : Setting.which.Correct = WhichCorrect := rfl
