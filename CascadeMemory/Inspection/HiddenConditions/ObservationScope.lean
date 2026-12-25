import CascadeMemory.Inspection.HiddenConditions.SealAndCheckValve

/-!
# A detector exact for one route

The model of `Inspection/HiddenConditions/SealAndCheckValve.lean` with a narrower observation scope: the detector is
exact for the fixture route, rather than for every route entering the room.

* A test with no odor at this detector leaves room-wide isolation open, since the cleanout is not observed
  (`exact_local_negative_whole_open`); the room-wide readout `gasAtFixture` tells apart two charged insides with a
  sealed trap and a closing valve that differ only in the plug (`original_readout_includes_cleanout`).
* In the model of a later occasion of that file, where the valve and the plug persist and the trap loses at most one
  unit, a test with no odor and a closing valve settle later isolation even with a dry trap, so the trap tolerance is
  sufficient and not necessary for it (`closing_valve_without_tolerance`).  `robust_future_iff` gives the insides that
  isolate after every permitted loss.
* Two insides that both isolate can differ in their later answers (`same_current_whole_different_future_fields`).
-/

namespace Cascade.Inspection.HiddenConditions.ObservationScope

open Cascade.Answer Cascade.Family SealAndCheckValve
open Drain (Depth Outside Plug Sewer Vent)

/-- Gas passing the trap and check valve, the only route this detector reads. -/
def fixtureRouteGas (x : Inside) : Bool :=
  (x.sewer == .charged) && passes .trap x && passes .check x

def fixtureLawful (m : Inside × Outside) : Bool :=
  (m.2.odor == fixtureRouteGas m.1) && (!m.2.test || m.1.sewer == .charged)

def fixtureFamily : Set (Inside × Outside) := {m | fixtureLawful m = true}

instance (m : Inside × Outside) : Decidable (m ∈ fixtureFamily) :=
  inferInstanceAs (Decidable (fixtureLawful m = true))

theorem exact_local_negative_whole_open :
    Field.Underdetermined (restrict fixtureFamily (ev true false))
      (isolates orgOut ∘ Prod.fst) :=
  ⟨(xs 2 .closes .seated .clear .charged, ⟨true, false⟩), by decide,
    (xs 2 .closes .loose .clear .charged, ⟨true, false⟩), by decide, by decide⟩

theorem original_readout_includes_cleanout :
    gasAtFixture orgOut (xs 2 .closes .seated .clear .charged) = false ∧
      gasAtFixture orgOut (xs 2 .closes .loose .clear .charged) = «true» := by decide

theorem closing_valve_without_tolerance :
    Field.Determined
      (restrict (ΓLater orgOut) (fun m => evL true false m ∧ m.1.1.check = .closes))
      (isolatesLater orgOut) true ∧
    ∃ m ∈ restrict (ΓLater orgOut) (fun m => evL true false m ∧ m.1.1.check = .closes),
      trapOK m.1.1 = «false» := by
  have w : ((xs 0 .closes .seated .clear .charged, (0 : Depth)), (⟨true, false⟩ : Outside)) ∈
      restrict (ΓLater orgOut) (fun m => evL true false m ∧ m.1.1.check = .closes) := by decide
  refine ⟨⟨⟨_, w⟩, ?_⟩, ⟨_, w, by decide⟩⟩
  rintro ⟨⟨x, d⟩, y⟩ hm
  revert x d y hm
  decide

theorem robust_future_iff (x : Inside) :
    (∀ d : Depth, d.val ≤ x.depth.val → x.depth.val ≤ d.val + 1 →
      isolates orgOut { x with depth := d } = true) ↔
      (x.plug = .seated ∧ (x.check = .closes ∨ 2 ≤ x.depth.val)) := by
  revert x
  decide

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
      (isolatesLater orgOut) «true» := by
  refine ⟨by decide, by decide,
    ⟨((xs 1 .stuck .seated .clear .charged, 0), ⟨true, false⟩), by decide,
      ((xs 1 .stuck .seated .clear .charged, 1), ⟨true, false⟩), by decide, by decide⟩,
    ⟨⟨((xs 2 .stuck .seated .clear .charged, 1), ⟨true, false⟩), by decide⟩, ?_⟩⟩
  rintro ⟨⟨x, d⟩, y⟩ hm
  revert x d y hm
  decide

end Cascade.Inspection.HiddenConditions.ObservationScope
