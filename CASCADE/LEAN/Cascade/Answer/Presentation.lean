import Cascade.Answer.Setting
import Form.Witness

/-!
# Cascade.Answer.Presentation — a Boolean question over an open presentation

A Boolean question `⟨pre, body⟩` over an open partial presentation `P` has the verdict
`P.qVerdict pre body` over **every completion** of the presentation (`PresentationCorrect`).  The
route `presentationBooleanRoute` wraps `Form.Pres.askQ`, proved by `Form.Pres.askQ_eq`.  Validation
refuses a presentation that is not well declared and a question naming an undeclared name, so on
validated questions the route always answers (`presentationBoolean_answers`).  The procedure
enumerates the resolved alternatives of the presentation; it has no allowance parameter, and its
cost is bounded only by the size of that enumeration (`Form.Pres.resolveAlts_length`).

The setting is the value `Setting.presentation`: route identifiers `PresentationRoute`, no resource
policy (`Unit`), the one route `presentation/boolean`.  Its account (`Setting.Account.presentation`) has
two classes: the questions validation refuses, and every other question, answered by the route,
which never declines there.
-/

namespace Cascade.Answer
open Cascade

structure PresentationAsk where
  P : Form.Pres
  presup : Form.Lf
  body : Form.Lf

def PresentationCorrect (a : PresentationAsk) (v : Verdict) : Prop := v = a.P.qVerdict a.presup a.body

theorem presentationCorrect_functional :
    ∀ a v w, PresentationCorrect a v → PresentationCorrect a w → v = w := by
  intro a v w h1 h2; rw [h1, h2]

def presentationOK (a : PresentationAsk) : Bool :=
  a.P.wellDeclared && a.P.namesDeclared a.presup && a.P.namesDeclared a.body

def presentationExec (a : PresentationAsk) : RouteOut Verdict :=
  match a.P.askQ a.presup a.body with
  | some v => .answer v
  | none => .decline (.malformed "presentation not well declared, or a name in the question undeclared")

theorem presentationBoolean_agree (a : PresentationAsk) (v : Verdict) (hp : presentationOK a = true)
    (h : presentationExec a = .answer v) : PresentationCorrect a v := by
  simp only [presentationOK, Bool.and_eq_true] at hp
  unfold presentationExec at h
  rw [Form.Pres.askQ_eq a.P hp.1.1 hp.1.2 hp.2] at h
  simp only [RouteOut.answer.injEq] at h
  exact h.symm

theorem presentationBoolean_answers (a : PresentationAsk) (hp : presentationOK a = true) :
    ∃ v, presentationExec a = .answer v := by
  simp only [presentationOK, Bool.and_eq_true] at hp
  unfold presentationExec
  rw [Form.Pres.askQ_eq a.P hp.1.1 hp.1.2 hp.2]
  exact ⟨_, rfl⟩

def validatePresentation (a : PresentationAsk) : Option Decline :=
  if presentationOK a then none
  else some (.malformed "presentation not well declared, or a name in the question undeclared")

/-- The routes of the presentation setting. -/
inductive PresentationRoute where
  /-- satisfiability over the resolved alternatives of the presentation -/
  | boolean
  deriving DecidableEq, Repr, Inhabited

/-- **The presentation route.** -/
def presentationBooleanRoute : Route PresentationRoute PresentationAsk Verdict PresentationCorrect where
  id := .boolean
  Pre := fun a => presentationOK a = true
  cls := presentationOK
  cls_sound := fun _ h => h
  exec := presentationExec
  agree := presentationBoolean_agree

/-- What is documented of each presentation route. -/
def PresentationRoute.info : PresentationRoute → RouteInfo
  | .boolean =>
    { label := "presentation/boolean"
      question := "Boolean question over every completion of an open presentation"
      routeDecl := ``Cascade.Answer.presentationBooleanRoute
      agreement := ``Cascade.Answer.presentationBoolean_agree
      classTest := "well declared; every name of the question declared"
      procedure := "Form.Pres.askQ: satisfiability over the resolved alternatives (no allowance)"
      declines := "never on validated questions (presentationBoolean_answers)" }

/-- The label of a route, as printed in replies and tables. -/
def PresentationRoute.label (r : PresentationRoute) : String := (PresentationRoute.info r).label

/-- **The presentation setting**: Boolean questions over every completion of an open presentation. -/
@[reducible] def Setting.presentation : Setting where
  name := "presentation"
  Q := PresentationAsk
  A := Verdict
  Correct := PresentationCorrect
  Id := PresentationRoute
  routes := [.boolean]
  routes_complete := fun r => by cases r; decide
  info := PresentationRoute.info
  Policy := Unit
  default := ()
  validate := validatePresentation
  registry := fun _ => [presentationBooleanRoute]
  distinct := fun _ => ids_nodup_of_eq rfl (by decide)

theorem presentation_functional : Setting.presentation.Functional := presentationCorrect_functional

/-- **The account of the presentation setting.** -/
def Setting.Account.presentation : Setting.presentation.Account where
  Class := Option Unit
  classes := [none, some ()]
  complete
    | none => by decide
    | some () => by decide
  classify := Setting.presentation.classifyValid fun _ => ()
  label
    | none => "presentation: refused by validation"
    | some () => "presentation, Boolean"
  claim
    | none => .invalid fun _ h => Setting.classifyValid_none h
    | some () => .answers .boolean fun _ q hq => by
      have hv := (Setting.classifyValid_some hq).1
      have hp : presentationOK q = true := by
        by_contra hne
        simp [validatePresentation, hne] at hv
      refine ⟨hv, presentationBooleanRoute, List.mem_singleton_self _, rfl, hp, fun d hd => ?_⟩
      obtain ⟨v, hv'⟩ := presentationBoolean_answers q hp
      change presentationExec q = _ at hd
      rw [hv'] at hd; cases hd

end Cascade.Answer
