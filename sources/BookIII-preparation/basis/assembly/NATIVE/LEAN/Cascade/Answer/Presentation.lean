import Cascade.Answer.Contract
import Cascade.Answer.RouteId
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

/-- **The presentation route.** -/
def presentationBooleanRoute : Route RouteId PresentationAsk Verdict PresentationCorrect where
  id := .presentationBoolean
  Pre := fun a => presentationOK a = true
  cls := presentationOK
  cls_sound := fun _ h => h
  exec := presentationExec
  agree := presentationBoolean_agree

end Cascade.Answer
