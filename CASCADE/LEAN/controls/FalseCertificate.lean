import Cascade.Answer.Setting

/-! Adverse control (must fail to elaborate): a route that answers "even" for every number.  The field
`Route.agree` cannot be supplied: on `1` the answer is wrong.  The same fact, as a theorem, is
`ParitySetting.no_false_certificate` (`tests/ParitySetting.lean`). -/

open Cascade.Answer

def alwaysEven : Route Unit Nat Bool (fun n b => b = (n % 2 == 0)) where
  id := ()
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun _ => .answer true
  agree := fun n b _ h => by
    simp only [RouteOut.answer.injEq] at h
    subst h
    omega
