import Mathlib

/-!
# Expected and not found: four readings and what separates them

A thing was looked for at one place and not seen.  It may be there and concealed, be elsewhere, exist nowhere though it
was called for, or never have been called for.  All four readings are open after the search (`all_readings_open`).
Three further observations bear on this: each pair of readings is separated by at least one of them, and for each
observation some pair is separated by it alone (`separates_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inspection.Reach.NegativeSearch

/-- `place` is `none` if the thing does not exist, and otherwise says whether it is where the search was made.
`calledFor` says whether the expectation had its ground: a plan or a rule did call for the thing. -/
structure Situation where
  place : Option Bool
  concealed : Bool
  calledFor : Bool
  deriving DecidableEq, Fintype

/-- The search found nothing. -/
def Unseen (s : Situation) : Prop := ¬ (s.place = some true ∧ s.concealed = false)
  deriving Decidable

/-- It is there and concealed, is elsewhere, does not exist though called for, or was never called for. -/
inductive Reading | concealed | elsewhere | nonexistent | mistaken
  deriving DecidableEq

/-- How a situation accounts for a search that found nothing.  A thing that exists elsewhere counts as elsewhere,
whether or not it was called for. -/
def reading (s : Situation) : Reading :=
  match s.place, s.calledFor with
  | some true, _ => .concealed
  | some false, _ => .elsewhere
  | none, true => .nonexistent
  | none, false => .mistaken

/-- Open up the place searched, search everywhere else, or check what the expectation rested on.  The first two are
taken to find the thing whenever it is there. -/
inductive Observation | openUp | searchElsewhere | checkGround

/-- Whether the observation finds the thing, or finds that it was called for. -/
def result : Observation → Situation → Bool
  | .openUp, s => s.place = some true
  | .searchElsewhere, s => s.place = some false
  | .checkGround, s => s.calledFor

/-- After the failed search, `o` never gives the same result under the two readings. -/
def Separates (o : Observation) (a b : Reading) : Prop :=
  ∀ s t, Unseen s → Unseen t → reading s = a → reading t = b → result o s ≠ result o t
  deriving Decidable

theorem all_readings_open (a : Reading) : ∃ s, Unseen s ∧ reading s = a := by
  cases a <;> decide

theorem separates_iff (o : Observation) (a b : Reading) :
    Separates o a b ↔ a ≠ b ∧ match o with
      | .openUp => a = .concealed ∨ b = .concealed
      | .searchElsewhere => a = .elsewhere ∨ b = .elsewhere
      | .checkGround => a ∈ [.nonexistent, .mistaken] ∧ b ∈ [.nonexistent, .mistaken] := by
  cases o <;> cases a <;> cases b <;> simp <;> decide

end Cascade.Inspection.Reach.NegativeSearch
