import Cascade.Answer.Setting

/-! Adverse control (must fail to elaborate): a route whose class test is true outside its
preconditions.  The field `Route.cls_sound` cannot be supplied: the class test passes on `1`, which is
not even.  The same fact, as a theorem, is `ParitySetting.no_eligibility_outside_pre`
(`tests/ParitySetting.lean`). -/

open Cascade.Answer

def overEager : Route Unit Nat Bool (fun n b => b = (n % 2 == 0)) where
  id := ()
  Pre := fun n => n % 2 = 0
  cls := fun _ => true
  cls_sound := fun n _ => by omega
  exec := fun _ => .answer true
  agree := fun n b hp h => by
    simp only [RouteOut.answer.injEq] at h
    subst h
    simp [hp]
