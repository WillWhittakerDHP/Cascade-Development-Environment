import Cascade.Answer.Setting

/-! Adverse control (must fail to elaborate): an account that claims as *answered* the class of a route
that declines every question at an allowance.  The claim `Setting.Claim.answers` cannot be supplied:
it requires the route never to decline (`Setting.AnswersAt`).  The class can only be claimed covered
(`Setting.Claim.covers`), which promises an answer or a stop at an allowance; the same facts, as
theorems, are `ParitySetting.never_not_answered` and `ParitySetting.never_not_above`
(`tests/ParitySetting.lean`). -/

open Cascade.Answer

inductive NR where
  | r0
  deriving DecidableEq, Repr

def neverRoute : Route NR Nat Bool (fun n b => b = decide (n % 2 = 0)) where
  id := .r0
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun _ => .decline (.resource "nothing" 0)
  agree := fun _ _ _ h => by cases h

@[reducible] def parityNever : Setting where
  name := "parity, never answered"
  Q := Nat
  A := Bool
  Correct := fun n b => b = decide (n % 2 = 0)
  Id := NR
  routes := [.r0]
  routes_complete := fun r => by cases r; decide
  info := fun _ =>
    { label := "", question := "", routeDecl := .anonymous, agreement := .anonymous
      classTest := "", procedure := "", declines := "" }
  Policy := Unit
  default := ()
  validate := fun _ => none
  registry := fun _ => [neverRoute]
  distinct := fun _ => by decide

def parityNever.account : parityNever.Account where
  Class := Unit
  classes := [()]
  complete := fun u => by cases u; decide
  classify := fun _ => ()
  label := fun _ => "every question"
  claim := fun _ => .answers .r0 fun _ q _ =>
    ⟨rfl, neverRoute, List.mem_singleton_self _, rfl, rfl, fun d hd => by cases hd; rfl⟩
