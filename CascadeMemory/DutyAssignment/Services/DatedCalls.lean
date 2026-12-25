import CascadeMemory.DutyAssignment.Services.Division
import CascadeMemory.Histories.Time.Durations

/-!
# The verdict on a timed duty by the date of reading

The duty is to respond within `d` of a call that falls in the operating times `O`.  The next call comes at `s`, and no
response is seen.  The evidence at the date `c` is a complete record of what came before `c`: the call if `s < c`,
otherwise that none has come; "arisen" means arisen before `c`.  Read at `c`, the duty has not arisen until the call,
is undetermined until the deadline `s + d`, and is breached from then on; a call outside `O` gives rise to none
(`dated_call_verdicts`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

open Histories.Time.Durations

theorem dated_call_verdicts (O : Set ℕ) (s d c : ℕ) :
    let E : Set (ℕ × Response) := {x | (if s < c then x.1 = s else c ≤ x.1) ∧ x.2 ∈ silentUpTo c}
    let arisen : ℕ × Response → Prop := fun x => x.1 < c ∧ x.1 ∈ O
    let met : ℕ × Response → Prop := fun x => inTime (x.1 + d) x.2 = true
    (NeverArose E arisen ↔ s ∈ O → c ≤ s) ∧
      (Breached E arisen met ↔ s ∈ O ∧ s < c ∧ s + d ≤ c) ∧
      (Undetermined E arisen met ↔ s ∈ O ∧ s < c ∧ c < s + d) := by
  intro E arisen met
  by_cases h : s < c
  · have hE : ∀ x, x ∈ E ↔ x.1 = s ∧ x.2 ∈ silentUpTo c := fun x => by simp [E, h]
    have hn : (s, none) ∈ E := (hE _).2 ⟨rfl, by simp [silentUpTo]⟩
    have hc : (s, some c) ∈ E := (hE _).2 ⟨rfl, by simp [silentUpTo]⟩
    have hN : NeverArose E arisen ↔ s ∉ O :=
      ⟨fun H ho => H _ hn ⟨h, ho⟩, fun ho x hx hx' => ho (((hE x).1 hx).1 ▸ hx'.2)⟩
    have hB : Breached E arisen met ↔ s ∈ O ∧ s + d ≤ c := by
      refine ⟨fun H => ⟨(H _ hn).1.2, by simpa [met, inTime] using (H _ hc).2⟩, ?_⟩
      rintro ⟨ho, hd⟩ ⟨u, r⟩ hx
      obtain ⟨rfl, hr⟩ := (hE _).1 hx
      refine ⟨⟨h, ho⟩, ?_⟩
      rcases r with _ | t
      · simp [met, inTime]
      · simpa [met, inTime] using hd.trans (hr t rfl)
    have hM : Met E arisen met ↔ s ∉ O :=
      ⟨fun H ho => by simpa [met, inTime] using H _ hn ⟨h, ho⟩, fun ho => met_of_neverArose _ (hN.2 ho)⟩
    refine ⟨hN.trans ⟨fun a b => absurd b a, fun a b => absurd (a b) h.not_ge⟩, hB.trans (by tauto), ?_⟩
    rw [Undetermined, hN, hB, hM, ← not_le (a := s + d)]
    tauto
  · have hN : NeverArose E arisen := fun x hx hx' => by
      have : c ≤ x.1 := by simpa [E, h] using hx.1
      exact this.not_gt hx'.1
    have hn : (s, none) ∈ E := by simp [E, h, silentUpTo, not_lt.1 h]
    refine ⟨iff_of_true hN fun _ => not_lt.1 h, iff_of_false (fun H => hN _ hn (H _ hn).1) fun a => h a.2.1,
      iff_of_false (fun H => H.1 hN) fun a => h a.2.1⟩

end Cascade.DutyAssignment.Services.Division
