import CascadeMemory.DutyAssignment.Services.Division
import CascadeMemory.Histories.Time.Durations

/-!
# The verdict on a duty with a deadline, by the date of the evidence

The duty is to respond before `d` if called.  The evidence fixes whether the call came and holds silence up to `c`.
A duty that never arose is not breached at any date; one that arose is undetermined before the deadline is covered
and breached from then on.  Here "arose" is read of the whole history, whose call the evidence fixes; `DatedCalls.lean`
reads it as of the date, so that a call still to come counts as not yet arisen (`dated_call_verdicts`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

open Histories.Time.Durations

theorem deadline_verdicts (called : Bool) (c d : ℕ) :
    let E : Set (Bool × Response) := {x | x.1 = called ∧ x.2 ∈ silentUpTo c}
    (NeverArose E (·.1 = true) ↔ called = false) ∧
      (Breached E (·.1 = true) (inTime d ·.2 = true) ↔ called = true ∧ d ≤ c) ∧
      (Undetermined E (·.1 = true) (inTime d ·.2 = true) ↔ called = true ∧ c < d) := by
  intro E
  have hnone : (called, none) ∈ E := ⟨rfl, by simp [silentUpTo]⟩
  have hsome : (called, some c) ∈ E := ⟨rfl, by simp [silentUpTo]⟩
  have hN : NeverArose E (·.1 = true) ↔ called = false :=
    ⟨fun h => by simpa using h _ hnone, by rintro rfl x hx; simp [hx.1]⟩
  have hB : Breached E (·.1 = true) (inTime d ·.2 = true) ↔ called = true ∧ d ≤ c := by
    refine ⟨fun h => ⟨(h _ hnone).1, by simpa [inTime] using (h _ hsome).2⟩, ?_⟩
    rintro ⟨rfl, hdc⟩ ⟨_, _ | t⟩ ⟨hx, ht⟩
    · exact ⟨hx, by simp [inTime]⟩
    · exact ⟨hx, by simpa [inTime] using hdc.trans (ht t rfl)⟩
  have hM : Met E (·.1 = true) (inTime d ·.2 = true) ↔ called = false :=
    ⟨fun h => by simpa [inTime] using h _ hnone, fun h => met_of_neverArose _ (hN.2 h)⟩
  refine ⟨hN, hB, ?_⟩
  rw [Undetermined, hN, hB, hM]
  cases called <;> simp

end Cascade.DutyAssignment.Services.Division
