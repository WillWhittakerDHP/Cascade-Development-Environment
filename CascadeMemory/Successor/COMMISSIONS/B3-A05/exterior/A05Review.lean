import COMMISSIONS.«B3-A05».exterior.Redundant

/-!
Independent review probes for B3-A05 at exact return 3559da1cc73d3a95e9812e4c0c7be7614f429560.
Temporary review evidence; not a modification of the return or of locked N-r2.

The first construction changes only the observation scope: the detector is exact for the
fixture route, rather than for every route entering the room. All part meanings, organization,
whole criterion, successful-charge law, and inquiry definitions are imported from the return.
-/

namespace B3A05Review

open Cascade.Answer Cascade.Family B3A05.Redundant
open B3A05 (Depth Outside Plug Sewer Vent)

def fixtureRouteGas (x : Inside) : Bool :=
  (x.sewer == .charged) && passes .trap x && passes .check x

def fixtureLawful (m : Inside × Outside) : Bool :=
  (m.2.odor == fixtureRouteGas m.1) && (!m.2.test || m.1.sewer == .charged)

def fixtureFamily : Set (Inside × Outside) := {m | fixtureLawful m = true}

instance (m : Inside × Outside) : Decidable (m ∈ fixtureFamily) :=
  inferInstanceAs (Decidable (fixtureLawful m = true))

/-- A perfectly detected fixture-route negative, even with a successful test, leaves
room-wide isolation open. The cleanout is not observed by this detector. -/
theorem exact_local_negative_whole_open :
    Field.Underdetermined (restrict fixtureFamily (ev true false))
      (isolates orgOut ∘ Prod.fst) :=
  ⟨(xs 2 .closes .seated .clear .charged, ⟨true, false⟩), by decide,
    (xs 2 .closes .loose .clear .charged, ⟨true, false⟩), by decide, by decide⟩

/-- In the return's original global readout these two situations are distinguished.
Thus the coverage counterexample challenges a narrower interpretation of the sensor,
not the correctness of the return's proved statement. -/
theorem original_readout_includes_cleanout :
    gasAtFixture orgOut (xs 2 .closes .seated .clear .charged) = false ∧
      gasAtFixture orgOut (xs 2 .closes .loose .clear .charged) = true := by decide

/-- The trap tolerance is one sufficient condition for later isolation, not a necessary
one. Under the return's valve/plug persistence, observing a closing valve gives later
isolation even for a completely dry trap. -/
theorem closing_valve_without_tolerance :
    Field.Determined
      (restrict (ΓLater orgOut) (fun m => evL true false m ∧ m.1.1.check = .closes))
      (isolatesLater orgOut) true ∧
    ∃ m ∈ restrict (ΓLater orgOut) (fun m => evL true false m ∧ m.1.1.check = .closes),
      trapOK m.1.1 = false := by
  have w : ((xs 0 .closes .seated .clear .charged, (0 : Depth)), (⟨true, false⟩ : Outside)) ∈
      restrict (ΓLater orgOut) (fun m => evL true false m ∧ m.1.1.check = .closes) := by decide
  refine ⟨⟨⟨_, w⟩, ?_⟩, ⟨_, w, by decide⟩⟩
  rintro ⟨⟨x, d⟩, y⟩ hm
  revert x d y hm
  decide

/-- Exact robust-isolation criterion for the return's permitted one-step depth losses.
This is a small review consequence, not a proposed universal dynamics theorem. -/
theorem robust_future_iff (x : Inside) :
    (∀ d : Depth, d.val ≤ x.depth.val → x.depth.val ≤ d.val + 1 →
      isolates orgOut { x with depth := d } = true) ↔
      (x.plug = .seated ∧ (x.check = .closes ∨ 2 ≤ x.depth.val)) := by
  revert x
  decide

/-- A current whole value can forget a distinction needed by a later whole question:
depths 1 and 2 with a stuck valve both isolate now, but their later answer fields differ. -/
theorem same_current_whole_different_future_fields :
    isolates orgOut (xs 1 .stuck .seated .clear .charged) = true ∧
    isolates orgOut (xs 2 .stuck .seated .clear .charged) = true ∧
    Field.Underdetermined
      (restrict (ΓLater orgOut)
        (fun m => m.1.1 = xs 1 .stuck .seated .clear .charged ∧ evL true false m))
      (isolatesLater orgOut) ∧
    Field.Determined
      (restrict (ΓLater orgOut)
        (fun m => m.1.1 = xs 2 .stuck .seated .clear .charged ∧ evL true false m))
      (isolatesLater orgOut) true := by
  refine ⟨by decide, by decide,
    ⟨((xs 1 .stuck .seated .clear .charged, 0), ⟨true, false⟩), by decide,
      ((xs 1 .stuck .seated .clear .charged, 1), ⟨true, false⟩), by decide, by decide⟩,
    ⟨⟨((xs 2 .stuck .seated .clear .charged, 1), ⟨true, false⟩), by decide⟩, ?_⟩⟩
  rintro ⟨⟨x, d⟩, y⟩ hm
  revert x d y hm
  decide

end B3A05Review

#print axioms B3A05Review.exact_local_negative_whole_open
#print axioms B3A05Review.closing_valve_without_tolerance
#print axioms B3A05Review.robust_future_iff
#print axioms B3A05Review.same_current_whole_different_future_fields
