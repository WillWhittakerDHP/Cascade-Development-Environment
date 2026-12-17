import Research.PumpDuties

/-!
# Critique of sqh5mj9m (B055 critic-1): where the separations come from

Research module, nothing adopted.  Each theorem isolates which modelling choice a separation in
`CascadeResearch.B055` rests on.
-/

set_option autoImplicit false

namespace CascadeResearch.B055.Critique

open Cascade.Answer Cascade.Family CascadeResearch.B055

/-! ## 1. Non-locality of "deliver" is a property of the family, not of the duty -/

namespace Obstructed
open CascadeResearch.B055.Obstructed

/-- The line held clear by law. -/
def lawClear : Set Cfg := {x | x ∈ law ∧ x 1 = false}

/-- **On a family where the line is never obstructed, "deliver" is local to the pump's window.**  So
`deliver_not_local` rests on obstruction varying freely in the admitted family. -/
theorem deliver_local_clear : LocalOn lawClear pump deliver := by
  intro x ⟨hx, hx1⟩ y ⟨hy, hy1⟩ h
  have h0 : x 0 = y 0 := h 0 rfl
  have hx' : x 2 = (x 0 && !x 1) := hx
  have hy' : y 2 = (y 0 && !y 1) := hy
  show x 2 = y 2
  rw [hx', hy', hx1, hy1, h0]

/-- If the delivery reading is placed in the pump's window (a flow meter on the pump), "deliver" is
trivially local to it: the bearer conclusion rests on the window `{0}` excluding `d`. -/
theorem deliver_local_meter : LocalOn law ({0, 2} : Set (Fin 3)) deliver :=
  fun _ _ _ _ h => h 2 (by simp)

end Obstructed

/-! ## 2. `flood_coordinate_never_pivotal` does not use the law -/

namespace UnderCapacity
open CascadeResearch.B055.UnderCapacity

/-- The statement holds for the universal family: no law fixing the flood coordinate is involved. -/
example (dryVal : Bool) (x : Fin 4 → Bool) (i : Fin 4) (hi : i ≠ 3) :
    ¬ B3A08.Contribution.Pivotal Set.univ {y | y 3 = dryVal} i x :=
  flood_coordinate_never_pivotal Set.univ dryVal x i hi

end UnderCapacity

/-! ## 4a. The requirement/claim gap under tolerance comes from which coordinate each reads -/

namespace Readings
open CascadeResearch.B055.Readings

/-- A requirement read on the equipment's installed capacity (rather than on the test record). -/
def asRequirementInstalled (h : Hist) : Option Verdict := some (if κ ≤ cap h then .met else .breached)

/-- **Read on installed capacity, the requirement is open under tolerance, exactly like the claim.**
So `claim_open_tol`'s separation is the separation measured-vs-installed, built into the definitions of
`asRequirement` and `asClaim`. -/
theorem requirementInstalled_open_tol :
    Field.Underdetermined (evidence tolLaw) asRequirementInstalled :=
  ⟨actual, actual_tol, (2, 1),
    ⟨by show cap ((2, 1) : Hist) ≤ meas ((2, 1) : Hist) + 1 ∧ meas ((2, 1) : Hist) ≤ cap ((2, 1) : Hist) + 1
        decide, rfl⟩, by decide⟩

/-- And the claim read on the measurement is determined false, like the requirement. -/
theorem claimMeasured_field (Γ : Set Hist) (hne : (evidence Γ).Nonempty) :
    Field (evidence Γ) (fun h => decide (κ ≤ meas h)) = {false} :=
  Field.determined_iff.1 ⟨hne, fun h ⟨_, hm⟩ => by simp [hm, κ]⟩

/-! ## 4b. Acceptance: the amendment/admission contrast varies two things at once -/

/-- **Admitting the amended duty `D ∪ A` (instead of `D`) keeps the evidence family intact and keeps the
miss determined.**  The emptying in `acceptance_as_admission` comes from admitting `D` itself, i.e. from
refusing the deviation, not from admission as such. -/
theorem admit_amended_keeps_miss :
    restrict (restrict exactLaw fun h => amendedMet h = true) (fun h => meas h = 1) = evidence exactLaw ∧
      Field.Determined (restrict (restrict exactLaw fun h => amendedMet h = true) (fun h => meas h = 1))
        dutyMet false := by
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

/-- Duty on installed capacity. -/
def dutyInstalled (h : Hist) : Bool := decide (κ ≤ cap h)

/-- **An acceptance of record need not presuppose a determined miss.**  Under measurement tolerance,
with the duty read on installed capacity, the evidence leaves "was `D` met?" open while the amended duty
`D ∪ A` is determined met: the deviation is accepted on the record without the miss being settled. -/
theorem acceptance_without_determined_miss :
    Field.Underdetermined (evidence tolLaw) dutyInstalled ∧
      Field.Determined (evidence tolLaw) (fun h => dutyInstalled h || acceptedDev h) true :=
  ⟨⟨actual, actual_tol, (2, 1),
      ⟨by show cap ((2, 1) : Hist) ≤ meas ((2, 1) : Hist) + 1 ∧ meas ((2, 1) : Hist) ≤ cap ((2, 1) : Hist) + 1
          decide, rfl⟩, by decide⟩,
   ⟨⟨actual, actual_tol⟩, fun h ⟨_, hm⟩ => by simp [acceptedDev, hm]⟩⟩

end Readings

/-! ## 3. Standby: the drill settles readiness only because the disposition is one fixed function -/

namespace Standby
open CascadeResearch.B055.Standby

/-- A two-occasion model: the drill and the storm call may meet different dispositions (wear, a
tripped breaker).  Readiness at the storm is `fStorm true`. -/
def drillThenStorm (o : Bool) : Set (Disp × Disp) := {p | p.1 true = o}

/-- **A passed drill leaves storm readiness open once the disposition may change between occasions.**
So `drill_settles` rests on the supplied premise that the drill tests the same disposition. -/
theorem drill_open_two_occasions : Field.Underdetermined (drillThenStorm true) (fun p => p.2 true) :=
  ⟨(id, id), rfl, (id, fun _ => false), rfl, by decide⟩

end Standby

end CascadeResearch.B055.Critique
