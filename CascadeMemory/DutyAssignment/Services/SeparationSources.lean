import CascadeMemory.DutyAssignment.Services.FiniteSeparations

/-!
# Variants of the pump models

Variants of the models of `DutyAssignment/Services/FiniteSeparations.lean` in which a separation fails.

* `deliver_local_clear`, `deliver_local_meter`: "deliver" is local to the pump's window when the line is held clear by
  law, and local to a window that holds the delivery reading.
* `admit_amended_keeps_miss`: admitting only histories that meet the amended duty `D ∪ A` leaves the evidence as it was
  and the miss of `D` determined.
* `acceptance_without_determined_miss`: with a tolerance and the duty read on installed capacity, the evidence leaves
  the duty open while the amended duty is determined met.
* `drill_open_two_occasions`: a passed drill leaves readiness at the storm open when the disposition may differ between
  the two occasions.
-/

set_option autoImplicit false

/-! ## Families and windows on which "deliver" is local -/

namespace Cascade.DutyAssignment.Services.PumpDuties.Obstructed
open Cascade.Answer Cascade.Family Cascade.DutyAssignment.Services.PumpDuties
open Obstructed
open Cascade.Support.Relevance (Determines)

/-- The line held clear by law. -/
def lawClear : Set Cfg := {x | x ∈ law ∧ x 1 = false}

theorem deliver_local_clear : Determines lawClear deliver pump := by
  intro x ⟨hx, hx1⟩ y ⟨hy, hy1⟩ h
  have h0 : x 0 = y 0 := h 0 rfl
  have hx' : x 2 = (x 0 && !x 1) := hx
  have hy' : y 2 = (y 0 && !y 1) := hy
  show x 2 = y 2
  rw [hx', hy', hx1, hy1, h0]

theorem deliver_local_meter : Determines law deliver ({0, 2} : Set (Fin 3)) :=
  fun _ _ _ _ h => h 2 (by simp)

end Cascade.DutyAssignment.Services.PumpDuties.Obstructed

/-! ## A requirement on installed capacity -/

namespace Cascade.DutyAssignment.Services.PumpDuties.Readings
open Cascade.Answer Cascade.Family Cascade.DutyAssignment.Services.PumpDuties
open PumpDuties.Readings

/-- A requirement read on the installed capacity. -/
def asRequirementInstalled (h : Hist) : Option Readings.Verdict := some (if κ ≤ cap h then .met else .breached)

/-! ## Admission of the amended duty, and acceptance with the miss open -/

theorem admit_amended_keeps_miss :
    restrict (restrict exactLaw fun h => amendedMet h = true) (fun h => meas h = 1) = evidence exactLaw ∧
      Field.Determined (restrict (restrict exactLaw fun h => amendedMet h = true) (fun h => meas h = 1))
        dutyMet «false» := by
  have heq : restrict (restrict exactLaw fun h => amendedMet h = true) (fun h => meas h = 1) =
      evidence exactLaw := by
    ext h
    constructor
    · rintro ⟨⟨hl, -⟩, hm⟩; exact ⟨hl, hm⟩
    · rintro ⟨hl, hm⟩
      exact ⟨⟨hl, by simp [amendedMet, acceptedDev, hm]⟩, hm⟩
  refine ⟨heq, ?_⟩
  rw [heq]
  exact acceptance_records_miss.1

theorem acceptance_without_determined_miss :
    Field.Underdetermined (evidence tolLaw) asClaim ∧
      Field.Determined (evidence tolLaw) (fun h => asClaim h || acceptedDev h) «true» :=
  ⟨⟨actual, actual_tol, (2, 1),
      ⟨by show cap ((2, 1) : Hist) ≤ meas ((2, 1) : Hist) + 1 ∧ meas ((2, 1) : Hist) ≤ cap ((2, 1) : Hist) + 1
          decide, rfl⟩, by decide⟩,
   ⟨⟨actual, actual_tol⟩, fun h ⟨_, hm⟩ => by simp [acceptedDev, hm]⟩⟩

end Cascade.DutyAssignment.Services.PumpDuties.Readings

/-! ## A drill and a later call -/

namespace Cascade.DutyAssignment.Services.PumpDuties.Standby
open Cascade.Answer Cascade.Family Cascade.DutyAssignment.Services.PumpDuties
open Standby

/-- Pairs of the disposition at the drill and the disposition at the storm call, which may differ; the drill showed
`o`.  Readiness at the storm is `p.2 true`. -/
def drillThenStorm (o : Bool) : Set (Disp × Disp) := {p | p.1 true = o}

theorem drill_open_two_occasions : Field.Underdetermined (drillThenStorm true) (fun p => p.2 true) :=
  ⟨(id, id), rfl, (id, fun _ => false), rfl, by decide⟩

end Cascade.DutyAssignment.Services.PumpDuties.Standby
