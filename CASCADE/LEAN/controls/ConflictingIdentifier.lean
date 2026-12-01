import Cascade.Answer.Setting

/-! Adverse control (must fail to elaborate): a setting whose registry holds two routes that share an
identifier.  The field `Setting.distinct` cannot be supplied: `[.a, .a]` has a repetition.  The same
fact, as a theorem, is `ParitySetting.conflicting_identifier` (`tests/ParitySetting.lean`). -/

open Cascade.Answer

inductive R where
  | a
  | b
  deriving DecidableEq, Repr

def first : Route R Nat Bool (fun _ _ => True) where
  id := .a
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun _ => .answer true
  agree := fun _ _ _ _ => trivial

def second : Route R Nat Bool (fun _ _ => True) :=
  { first with exec := fun _ => .answer false, agree := fun _ _ _ _ => trivial }

def conflicting : Setting where
  name := "conflicting"
  Q := Nat
  A := Bool
  Correct := fun _ _ => True
  Id := R
  routes := [.a, .b]
  routes_complete := fun r => by cases r <;> decide
  info := fun _ =>
    { label := "", question := "", routeDecl := .anonymous, agreement := .anonymous
      classTest := "", procedure := "", declines := "" }
  Policy := Unit
  default := ()
  validate := fun _ => none
  registry := fun _ => [first, second]
  distinct := fun _ => ids_nodup_of_eq (l := [.a, .a]) rfl (by decide)
