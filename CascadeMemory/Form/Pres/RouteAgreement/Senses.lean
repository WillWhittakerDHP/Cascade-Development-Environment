import Cascade.Answer.Contract
import Form.Distance
import Form.Generated
import Cascade.Language.Identifications
import Cascade.Assembly

/-!
# Three senses of "route agreement"

* Sense A, `Cascade.Answer.Route.agree`: one procedure is sound for `Correct` under `Pre`.  It is a property of a single
  route.  Two routes that have it can answer one question differently when `Correct` is not functional, and then the
  order of a registry decides which answer a dispatcher gives (`dispatch_answer_depends_on_order`), though not whether
  it answers (`Cascade.Answer.dispatch_answered_perm`).  With a functional `Correct` all answers agree
  (`Cascade.Answer.answers_agree`).  A route that has sense A need not answer at all (`senseA_not_answers`).
* Sense B, `Cascade.Agreement.Agree (Form.Pres.routeObs P) G H`: two completions answer every bounded route question
  alike.  It is an equivalence between completions (`Cascade.Agreement.agree_equivalence`), and it lets one completion
  stand for the other in any bounded route question (`Form.Pres.agree_route_iff`).  It gives neither homomorphic
  equivalence (`Cascade.Language.Completions.Middle.route_agree_not_homEq`) nor the generated identification
  (`Form.Pres.TwoLoops.route_agree_not_generated`).
* Sense C, `Cascade.Assembly.route_agree`: a listed computation agrees with `Cascade.Listed.eval` on the joint list, up
  to `Cascade.Listed.Agree`.  It is total and exact against the listed evaluator and has no hypothesis.

The decision procedure for sense B is itself a route with sense A (`routeAgreeRoute`).
-/

open Cascade.Answer

namespace Cascade.Form.Pres.RouteAgreement

/-! ## Sense A does not give agreement between two routes when `Correct` is not functional -/

/-- A non-functional correctness relation: any answer at most the question is correct. -/
def LeC (q a : Nat) : Prop := a ≤ q

def r0 : Route Unit Nat Nat LeC where
  id := ()
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun _ => .answer 0
  agree := fun q a _ h => by cases h; exact Nat.zero_le q

def rSelf : Route Unit Nat Nat LeC where
  id := ()
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun q => .answer q
  agree := fun q a _ h => by cases h; exact Nat.le_refl q

theorem dispatch_answer_depends_on_order :
    dispatch (fun _ => none) [r0, rSelf] 1 = .answered 0 () ∧
      dispatch (fun _ => none) [rSelf, r0] 1 = .answered 1 () := ⟨rfl, rfl⟩

/-! ## Sense A does not give that the route answers -/

/-- A route that always declines has sense A vacuously. -/
def rDecline : Route Unit Nat Nat (fun _ _ => False) where
  id := ()
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun _ => .decline (.outsideClass "never answers")
  agree := fun _ _ _ h => by cases h

theorem senseA_not_answers : ∀ q a, rDecline.exec q ≠ .answer a := by
  intro q a h; cases h

/-! ## The decision procedure for sense B is a route with sense A -/

/-- Questions: pairs of structures for a fixed presentation. Correct answer: `b = true` iff the
two route-agree (sense B). -/
def RouteAgreeCorrect (P : Form.Pres) (q : Form.Comp × Form.Comp) (b : Bool) : Prop :=
  (b = true ↔ Cascade.Agreement.Agree (Form.Pres.routeObs P) q.1 q.2)

/-- `Form.Pres.routeAgree?` as a certified route: its sense-A "route agreement" field is exactly
the correctness of the sense-B decider (`routeAgree?_eq_some`). -/
def routeAgreeRoute (P : Form.Pres) : Route Unit (Form.Comp × Form.Comp) Bool (RouteAgreeCorrect P) where
  id := ()
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun q => match P.routeAgree? q.1 q.2 with
    | some b => .answer b
    | none => .decline (.outsideClass "containment unsound or not completions")
  agree := fun q a _ h => by
    split at h
    · next b hb =>
      cases h
      exact ((Form.Pres.routeAgree?_eq_some (P := P)).1 hb).2.2.2
    · cases h

end Cascade.Form.Pres.RouteAgreement
