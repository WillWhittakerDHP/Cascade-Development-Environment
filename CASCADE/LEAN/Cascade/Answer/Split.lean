import Cascade.Answer.Setting
import Form.OpenGlue.Local

/-!
# Cascade.Answer.Split — a route question over a presentation, asked through a split of its holders

A question `⟨R, split, S, T, ℓ⟩` (`SplitAsk`) asks whether some leaf of a referent of `S` reaches some
leaf of a referent of `T` by `1 … ℓ` connections, over **every completion** of the presentation `R`;
its correct answer is the declarative verdict `R.qVerdict .tt (.atom (.route S T ℓ))` (`SplitCorrect`,
functional: no presupposition, so *inapplicable* never occurs).  The split names the holders to be
read locally; it does not change the answer, only where the work lies.

**Validation** (`validateSplit`): a presentation that is not well declared is malformed; an endpoint
that is not a declared referent is out of scope.

**Two routes, tried in order.**
* `split/inside` (`splitInsideRoute`) runs `Form.Pres.Open.Split.askLocal`: the global guard, then the
  top's inside piece with the top's outside interface summary, and, for resolved presentations, the
  bottom's.  Its class (`Form.Pres.Open.Split.classB`): endpoints declared and of settled existence, and
  no holder below an endpoint declared outside the split.  It declines an endpoint of unsettled
  existence (`Form.Pres.Open.Split.askLocal_unsettled`); such questions go to `split/whole`, which
  answers them in this setting's presupposition-free reading.  Every answer is correct
  (`splitInside_agree`, from `Form.Pres.Open.Split.askLocal_sound`); on its class, for resolved
  presentations, it always answers (`splitInside_answers`); it declines at run time a presentation
  that is not resolved when *yes* is possible (*no* then needs alternatives).
* `split/whole` (`splitWholeRoute`) ignores the split and decides the route atom over the whole
  presentation by `Form.Pres.askQ` (satisfiability over its resolved alternatives).  Every answer is
  correct (`splitWhole_agree`, from `Form.Pres.askQ_eq`), and it answers every validated question
  (`splitWhole_answers`).  It is not a reference search: it is the exact procedure of Boolean questions
  over presentations, applied without the split.

*No admissible situation* is an answer of both routes, from the global guard.  The setting is the value
`Setting.split`: identifiers `SplitRoute`, no resource policy.  Its account
(`Setting.Account.split`) has four classes: validation refusals; questions in the class of the inside
route over resolved presentations (answered by `split/inside`, which never declines there); questions in
that class over unresolved presentations, and questions outside it — an endpoint above an outside holder,
or an endpoint of unsettled existence (both answered by `split/whole`, which never declines on validated
questions, `splitWhole_answersAt`).  So every validated question is answered (`split_answers`).
-/

namespace Cascade.Answer
open Cascade

/-- A route question over a presentation, with a split of its holders. -/
structure SplitAsk where
  R : Form.Pres
  split : Form.Pres.Open.Split
  S : List Nat
  T : List Nat
  ℓ : Nat

/-- The correct answer: the declarative verdict of the route atom over all completions. -/
def SplitCorrect (q : SplitAsk) (v : Verdict) : Prop :=
  v = q.R.qVerdict .tt (.atom (.route q.S q.T q.ℓ))

theorem splitCorrect_functional :
    ∀ q v w, SplitCorrect q v → SplitCorrect q w → v = w := by
  intro q v w h1 h2; rw [h1, h2]

/-- Setting-level validation: malformed presentations and undeclared endpoints. -/
def validateSplit (q : SplitAsk) : Option Decline :=
  if !q.R.wellDeclared then some (.malformed Form.Pres.msgMalformed)
  else if !(q.S ++ q.T).all (fun x => decide (x ∈ q.R.refs)) then
    some (.outOfScope Form.Pres.Open.Split.msgUndeclared)
  else none

theorem validateSplit_none {q : SplitAsk} (h : validateSplit q = none) :
    q.R.wellDeclared = true ∧ (q.S ++ q.T).all (fun x => decide (x ∈ q.R.refs)) = true := by
  unfold validateSplit at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      simp only [Bool.not_eq_true', Bool.not_eq_false] at h1 h2
      exact ⟨h1, h2⟩

/-- The routes of the split setting. -/
inductive SplitRoute where
  /-- the inside piece with the outside interface summary, at the top and the bottom -/
  | inside
  /-- the whole presentation, without the split -/
  | whole
  deriving DecidableEq, Repr, Inhabited

/-! ## The inside route -/

/-- The class test of the inside route. -/
def splitInsideCls (q : SplitAsk) : Bool := q.split.classB q.R q.S q.T

/-- The reason a non-verdict outcome gives. -/
def splitInsideDecline : Form.Pres.Out → Decline
  | .unsupported why => .unsupported why
  | .refused b => .resource "local route" b
  | _ => .unsupported "no verdict"

/-- The procedure of the inside route. -/
def splitInsideExec (q : SplitAsk) : RouteOut Verdict :=
  match (q.split.askLocal q.R q.S q.T q.ℓ).verdict? with
  | some v => .answer v
  | none => .decline (splitInsideDecline (q.split.askLocal q.R q.S q.T q.ℓ))

theorem splitInside_agree (q : SplitAsk) (v : Verdict) (_ : splitInsideCls q = true)
    (h : splitInsideExec q = .answer v) : SplitCorrect q v := by
  unfold splitInsideExec at h
  split at h
  · rename_i v' hv
    simp only [RouteOut.answer.injEq] at h
    subst h
    exact q.split.askLocal_sound q.R hv
  · cases h

/-- **On its class, for resolved presentations, the inside route answers.** -/
theorem splitInside_answers (q : SplitAsk) (hc : splitInsideCls q = true)
    (hr : q.R.resolved = true) : ∃ v, splitInsideExec q = .answer v := by
  obtain ⟨v, hv⟩ := q.split.askLocal_answers q.R hc hr q.ℓ
  exact ⟨v, by unfold splitInsideExec; rw [hv]⟩

/-- **The inside route.** -/
def splitInsideRoute : Route SplitRoute SplitAsk Verdict SplitCorrect where
  id := .inside
  Pre := fun q => splitInsideCls q = true
  cls := splitInsideCls
  cls_sound := fun _ h => h
  exec := splitInsideExec
  agree := splitInside_agree

/-! ## The whole-presentation route -/

/-- The class test of the whole-presentation route: well declared, endpoints declared. -/
def splitWholeCls (q : SplitAsk) : Bool :=
  q.R.wellDeclared && q.R.namesDeclared .tt && q.R.namesDeclared (.atom (.route q.S q.T q.ℓ))

/-- The procedure of the whole-presentation route. -/
def splitWholeExec (q : SplitAsk) : RouteOut Verdict :=
  match q.R.askQ .tt (.atom (.route q.S q.T q.ℓ)) with
  | some v => .answer v
  | none => .decline (.malformed "presentation not well declared, or an endpoint undeclared")

theorem splitWhole_agree (q : SplitAsk) (v : Verdict) (hp : splitWholeCls q = true)
    (h : splitWholeExec q = .answer v) : SplitCorrect q v := by
  simp only [splitWholeCls, Bool.and_eq_true] at hp
  unfold splitWholeExec at h
  rw [Form.Pres.askQ_eq q.R hp.1.1 hp.1.2 hp.2] at h
  simp only [RouteOut.answer.injEq] at h
  exact h.symm

/-- Validated questions pass the class test of the whole-presentation route. -/
theorem splitWholeCls_of_valid {q : SplitAsk} (h : validateSplit q = none) : splitWholeCls q = true := by
  obtain ⟨hw, hd⟩ := validateSplit_none h
  simpa [splitWholeCls, hw, Form.Pres.namesDeclared, Form.Lf.atoms, Form.Atom.names] using hd

/-- **The whole-presentation route answers every validated question.** -/
theorem splitWhole_answers (q : SplitAsk) (hp : splitWholeCls q = true) :
    ∃ v, splitWholeExec q = .answer v := by
  simp only [splitWholeCls, Bool.and_eq_true] at hp
  unfold splitWholeExec
  rw [Form.Pres.askQ_eq q.R hp.1.1 hp.1.2 hp.2]
  exact ⟨_, rfl⟩

/-- **The whole-presentation route.** -/
def splitWholeRoute : Route SplitRoute SplitAsk Verdict SplitCorrect where
  id := .whole
  Pre := fun q => splitWholeCls q = true
  cls := splitWholeCls
  cls_sound := fun _ h => h
  exec := splitWholeExec
  agree := splitWhole_agree

/-! ## The setting -/

/-- What is documented of each route of the split setting. -/
def SplitRoute.info : SplitRoute → RouteInfo
  | .inside =>
    { label := "split/inside"
      question := "route question over every completion of a presentation, read through a split of its holders"
      routeDecl := ``Cascade.Answer.splitInsideRoute
      agreement := ``Cascade.Answer.splitInside_agree
      classTest := "well declared; endpoints declared and of settled existence; no holder below an endpoint declared outside the split (Form.Pres.Open.Split.classB)"
      procedure := "Form.Pres.Open.Split.askLocal: the global guard, then the top's inside piece with the outside interface summary, and for resolved presentations the bottom's (no allowance)"
      declines := "an unresolved presentation where yes is possible (never on its class for resolved presentations: splitInside_answers)" }
  | .whole =>
    { label := "split/whole"
      question := "the same route question, decided over the whole presentation without the split"
      routeDecl := ``Cascade.Answer.splitWholeRoute
      agreement := ``Cascade.Answer.splitWhole_agree
      classTest := "well declared; endpoints declared"
      procedure := "Form.Pres.askQ: satisfiability of the route atom over the resolved alternatives of the whole presentation (no allowance)"
      declines := "never on validated questions (splitWhole_answers)" }

/-- The label of a route, as printed in replies and tables. -/
def SplitRoute.label (r : SplitRoute) : String := (SplitRoute.info r).label

/-- The routes of the setting, in order. -/
def splitRoutes : List (Route SplitRoute SplitAsk Verdict SplitCorrect) := [splitInsideRoute, splitWholeRoute]

/-- **The split setting**: route questions over every completion of a presentation, asked through a
split of its holders. -/
@[reducible] def Setting.split : Setting where
  name := "route question through a split"
  Q := SplitAsk
  A := Verdict
  Correct := SplitCorrect
  Id := SplitRoute
  routes := [.inside, .whole]
  routes_complete := fun r => by cases r <;> decide
  info := SplitRoute.info
  Policy := Unit
  default := ()
  validate := validateSplit
  registry := fun _ => splitRoutes
  distinct := fun _ => ids_nodup_of_eq (l := [.inside, .whole]) rfl (by decide)

theorem split_functional : Setting.split.Functional := splitCorrect_functional

/-! ## The account -/

/-- The kind of a validated split question: in the inside route's class over a resolved presentation,
in its class over an unresolved one, or outside its class. -/
inductive SplitKind where
  | resolved
  | unresolved
  | outside
  deriving DecidableEq, Repr

def splitKind (q : SplitAsk) : SplitKind :=
  if splitInsideCls q then (if q.R.resolved then .resolved else .unresolved) else .outside

theorem splitWhole_answersAt {q : SplitAsk} (hv : validateSplit q = none) :
    Setting.split.AnswersAt () .whole q := by
  have hc := splitWholeCls_of_valid hv
  refine ⟨hv, splitWholeRoute, by simp [Setting.split, splitRoutes], rfl, hc, fun d hd => ?_⟩
  obtain ⟨v, hv'⟩ := splitWhole_answers q hc
  change splitWholeExec q = _ at hd
  rw [hv'] at hd; cases hd

/-- **The account of the split setting.** -/
def Setting.Account.split : Setting.split.Account where
  Class := Option SplitKind
  classes := [none, some .resolved, some .unresolved, some .outside]
  complete := fun c => by rcases c with _ | _ | _ | _ <;> decide
  classify := Setting.split.classifyValid splitKind
  label
    | none => "split: refused by validation"
    | some .resolved => "split: endpoints inside the split, resolved presentation"
    | some .unresolved => "split: endpoints inside the split, unresolved presentation"
    | some .outside => "split: an endpoint above a holder outside the split, or of unsettled existence"
  claim
    | none => .invalid fun _ h => Setting.classifyValid_none h
    | some .resolved => .answers .inside fun _ q hq => by
      obtain ⟨hv, hk⟩ := Setting.classifyValid_some hq
      have hc : splitInsideCls q = true := by
        unfold splitKind at hk; split at hk
        · assumption
        · cases hk
      have hr : q.R.resolved = true := by
        unfold splitKind at hk; simp only [hc, ite_true] at hk; split at hk
        · assumption
        · cases hk
      refine ⟨hv, splitInsideRoute, by simp [Setting.split, splitRoutes], rfl, hc, fun d hd => ?_⟩
      obtain ⟨v, hv'⟩ := splitInside_answers q hc hr
      change splitInsideExec q = _ at hd
      rw [hv'] at hd; cases hd
    | some .unresolved => .answers .whole fun _ q hq => splitWhole_answersAt (Setting.classifyValid_some hq).1
    | some .outside => .answers .whole fun _ q hq => splitWhole_answersAt (Setting.classifyValid_some hq).1

/-- **Every validated question of the split setting is answered**: the whole-presentation route
answers wherever the inside route does not. -/
theorem split_answers {q : SplitAsk} (hv : validateSplit q = none) :
    ∃ v r, askIn Setting.split q = .answered v r := by
  have hc := splitWholeCls_of_valid hv
  obtain ⟨w, hw⟩ := splitWhole_answers q hc
  have e : askIn Setting.split q = dispatch validateSplit splitRoutes q := rfl
  rw [e]
  unfold dispatch
  rw [hv]
  simp only [splitRoutes, tryRoutes]
  have hw' : splitWholeRoute.exec q = .answer w := hw
  split
  · split
    · exact ⟨_, _, rfl⟩
    · simp only [hw', show splitWholeRoute.cls q = true from hc, ite_true]; exact ⟨_, _, rfl⟩
  · simp only [hw', show splitWholeRoute.cls q = true from hc, ite_true]; exact ⟨_, _, rfl⟩

end Cascade.Answer
