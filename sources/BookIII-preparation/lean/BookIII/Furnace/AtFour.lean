import BookIII.Records.Regressions

/-!
# BookIII.Furnace.AtFour — "the burner was on at clock 4": some side, every side, one present, an overlap

The first draft's §11 table, rows 4–7 (crosswalk rows D11f and C06), on the real furnace declarations.  At clock
`4` each of the two lawful histories visits five places (`Cascade.History.Furnace.column_relThenFire`,
`column_fireThenRel`).  Four statements about that one clock reading have four different truth conditions.

* `on_some_side` — "the burner was on at 4", on SOME side: true in both histories, although one of them fires
  for total time `0`.
* `on_every_side_false` — on EVERY side: false in both.
* `no_firing_without_call` — "on with no call", as ONE present: false at every time of every furnace history,
  because no formed present has it (`formed_not_firing_noCall`).
* `overlap_at_four` — the same two conditions as an OVERLAP of two time sets: true at `4` in both histories.
  In `relThenFire` the call was released and restored before ignition; the overlap pairs the side after
  `callOff` with the side after `ignite`.

**The common-witness requirement, through the recorder** — `two_readings_sat`, `joint_reading_unsat`: the report
"firing at 4; no call at 4" (two point readings, each with its own witness place) is satisfied by both
histories; the report "firing and no call at 4" (one reading, one present) is satisfied by no furnace history.
Different places at one time are not one common present.
-/

set_option autoImplicit false

namespace Cascade.Record.Furnace

open ASIMath ASIMath.Inquiry Cascade.Answer Cascade.Family Cascade.History
open ASIInterp.Dynamics.Furnace ASIInterp.Dynamics14.Furnace ASIInterp.Dynamics16.Furnace
open Cascade.History.Furnace

/-- "No call": the thermostat is not calling. -/
abbrev NoCall (x : Pres) : Prop := x.call = false

/-- No formed present fires without a call. -/
theorem formed_not_firing_noCall (x : Pres) : Formed x → ¬ (Firing x ∧ NoCall x) := by
  obtain ⟨c, k, b, bl, h⟩ := x
  cases c <;> cases k <;> cases b <;> cases bl <;> cases h <;> decide

theorem rel_visits_sR : relThenFire.hist.Visits 4 sR :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_refl _, by norm_num, rfl⟩)))))

theorem rel_visits_sQ : relThenFire.hist.Visits 4 sQ := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem rel_visits_s0 : relThenFire.hist.Visits 4 s0 := Or.inl ⟨by norm_num, le_refl _, rfl⟩

theorem fire_visits_sR : fireThenRel.hist.Visits 4 sR := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem fire_visits_sQ : fireThenRel.hist.Visits 4 sQ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

theorem fire_visits_s0 : fireThenRel.hist.Visits 4 s0 := Or.inl ⟨by norm_num, le_refl _, rfl⟩

/-- **Row 4.**  On some side the burner was on at `4`, in both histories — including the one whose total firing
time is `0`. -/
theorem on_some_side :
    (4 : ℝ) ∈ relThenFire.hist.timesAny Firing ∧ (4 : ℝ) ∈ fireThenRel.hist.timesAny Firing ∧
      firingTime fireThenRel = 0 :=
  ⟨⟨sR, rel_visits_sR, rfl⟩, ⟨sR, fire_visits_sR, rfl⟩, ASIMath.Duration.dur_eq fireThenRel_firing⟩

/-- **Row 5.**  On every side: false in both. -/
theorem on_every_side_false :
    (4 : ℝ) ∉ relThenFire.hist.timesAll Firing ∧ (4 : ℝ) ∉ fireThenRel.hist.timesAll Firing :=
  ⟨fun h => absurd (h s0 rel_visits_s0) (by decide), fun h => absurd (h s0 fire_visits_s0) (by decide)⟩

/-- **Row 6.**  As one present, "firing with no call" is visited at no time of any furnace history. -/
theorem no_firing_without_call {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y) (t : ℝ) :
    t ∉ h.timesAny (fun v => Firing v ∧ NoCall v) := by
  rintro ⟨v, hv, hpq⟩
  exact formed_not_firing_noCall v (Hist.visits_formed (fun _ _ _ hE => ev_formed hE) h hv) hpq

/-- **Row 7.**  As an overlap of two time sets it is true at `4`, in both histories. -/
theorem overlap_at_four :
    (4 : ℝ) ∈ relThenFire.hist.timesAny Firing ∩ relThenFire.hist.timesAny NoCall ∧
      (4 : ℝ) ∈ fireThenRel.hist.timesAny Firing ∩ fireThenRel.hist.timesAny NoCall :=
  ⟨⟨⟨sR, rel_visits_sR, rfl⟩, ⟨sQ, rel_visits_sQ, rfl⟩⟩, ⟨⟨sR, fire_visits_sR, rfl⟩, ⟨sQ, fire_visits_sQ, rfl⟩⟩⟩

/-- Two point readings at `4`: firing; no call. -/
def twoReadings : Report ℕ Op Pres := [Clause.reading Firing 4, Clause.reading NoCall 4]

/-- One point reading at `4`: firing and no call, of one present. -/
def jointReading : Report ℕ Op Pres := [Clause.reading (fun v => Firing v ∧ NoCall v) 4]

/-- **Separate readings take separate places**: both histories satisfy the two readings. -/
theorem two_readings_sat : Sat twoReadings relThenFire ∧ Sat twoReadings fireThenRel := by
  constructor
  · refine ⟨fun _ => 0, fun cl hcl => ?_⟩
    simp only [twoReadings, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · exact ⟨sR, rel_visits_sR, rfl⟩
    · exact ⟨sQ, rel_visits_sQ, rfl⟩
  · refine ⟨fun _ => 0, fun cl hcl => ?_⟩
    simp only [twoReadings, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · exact ⟨sR, fire_visits_sR, rfl⟩
    · exact ⟨sQ, fire_visits_sQ, rfl⟩

/-- **A joint reading needs one common present**: no furnace history satisfies it. -/
theorem joint_reading_unsat (h : RCase) : ¬ Sat jointReading h := by
  rintro ⟨w, hw⟩
  obtain ⟨v, hv, hpq⟩ := hw (Clause.reading (fun v => Firing v ∧ NoCall v) 4) (by simp [jointReading])
  exact no_firing_without_call h.hist 4 ⟨v, hv, hpq⟩

end Cascade.Record.Furnace
