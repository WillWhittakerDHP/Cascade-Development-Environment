import CascadeMemory.Agreement.CommonQuestion.ComponentFeasibility
import CascadeMemory.Correspondence.Presentations.Transfer

/-!
# Report links and subject links as press-congruences

Equality of counts is not invariant under a press (`count_kernel_not_press_invariant`).  With the report
`(wiring, count)`, the report links and their images under a press are respected by a nonconstant question
(`tagged_report_press_closed_nonconst`), unlike those of the count alone (`report_links_press_closed_const`).

Between the two wirings, the subject correspondence (same position, answers translated by `swap12`) matches
observations (`HObs`) and commutes with a press (`HStrong`): `subject_translation`.  The report correspondence (equal
count, identity on answers) matches observations, already disagrees with a press at the next observation, and so
does not commute with a press up to later observations (`HWeak`): `report_translation`.
-/

namespace Cascade.Agreement.CommonQuestion.PressCongruence

open CommonQuestion
open Correspondence.Presentations.Transfer (HObs HStrong HWeak)

theorem count_kernel_not_press_invariant :
    ¬ ∀ a b : Wiring × Pos, count a.1 a.2 = count b.1 b.2 →
      count a.1 (press a.2) = count b.1 (press b.2) := by
  intro h
  have := h (.A, .one) (.B, .two) rfl
  simp [count, press, switches, pulses] at this

theorem tagged_report_press_closed_nonconst :
    let r : Wiring × Pos → Wiring × ℕ := fun a => (a.1, count a.1 a.2)
    let q : Wiring × Pos → Bool := fun a => decide (0 < count a.1 a.2)
    (∀ a b, r a = r b → q a = q b) ∧
      (∀ a b, r a = r b → q (a.1, press a.2) = q (b.1, press b.2)) ∧
      ¬ ∀ a b, q a = q b := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨w, s⟩ ⟨w', s'⟩ h
    cases w <;> cases s <;> cases w' <;> cases s' <;> simp_all [count, switches, pulses]
  · rintro ⟨w, s⟩ ⟨w', s'⟩ h
    cases w <;> cases s <;> cases w' <;> cases s' <;>
      simp_all [count, switches, pulses, press]
  · intro h
    have := h (.A, .off) (.A, .one)
    simp [count, switches, pulses] at this

/-- Swap 1 and 2 on counts: the answer translation between the wirings. -/
def swap12 : ℕ → ℕ
  | 1 => 2
  | 2 => 1
  | n => n

theorem subject_translation :
    HObs (fun s (_ : Unit) => count .A s) (fun s (_ : Unit) => count .B s) id swap12 id ∧
      HStrong (fun s (_ : Unit) => press s) (fun s (_ : Unit) => press s) (fun _ => [()]) id := by
  refine ⟨fun s _ => ?_, fun _ _ => rfl⟩
  cases s <;> rfl

/-- The report correspondence: the B-position with the same raw count. -/
def reportCorr : Pos → Pos
  | .off => .off
  | .one => .two
  | .two => .one

theorem report_translation :
    HObs (fun s (_ : Unit) => count .A s) (fun s (_ : Unit) => count .B s) id id reportCorr ∧
      (∃ s, count .B (reportCorr (press s)) ≠ count .B (press (reportCorr s))) ∧
      ¬ HWeak (fun s (_ : Unit) => press s) (fun s (_ : Unit) => press s) (fun s (_ : Unit) => count .B s)
        id (fun _ => [()]) reportCorr := by
  refine ⟨fun s _ => ?_, ⟨.off, by decide⟩, fun h => absurd (h .off () [] ()) (by decide)⟩
  cases s <;> rfl

end Cascade.Agreement.CommonQuestion.PressCongruence
