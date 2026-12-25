import CascadeMemory.Observation.Retention.DeclaredQuestions

/-!
# A retained record that is not a coordinate

The states are pairs of Boolean readings, and the question is whether the two readings differ.  The question itself is
the canonical record for it; neither coordinate resolves it, and it does not determine the pair
(`parity_not_coordinate`).

The record moves with the class of operations.  When both readings can only be flipped together, equal parity still
gives equal futures (`flip_keeps_parity`).  When the second reading can also be reset, only equal pairs have
equal futures (`reset_full`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention.ConsumerRelativeState

open Cascade.Observation Retention Inquiry.Revision
open Withdrawal.Ledgers.EntryLedger (runOps Fut le_fut fut_equivalence fut_mono)

/-- Two Boolean readings. -/
abbrev Coord := Bool × Bool

/-- The present question: do the readings differ? -/
def differ (s : Coord) : Bool := s.1 != s.2

theorem parity_not_coordinate :
    Restates Set.univ differ (Cascade.Agreement.view fun (_ : Unit) => differ) ∧
      ¬ Resolves Set.univ (fun s : Coord => s.1) differ ∧
      ¬ Resolves Set.univ (fun s : Coord => s.2) differ ∧
      ¬ Resolves Set.univ differ (fun s : Coord => s) := by
  refine ⟨⟨(resolves_view_iff).2 fun _ => resolves_self _, fun m _ m' _ h => ?_⟩, ?_, ?_, ?_⟩
  · exact congrFun h ()
  · intro h; have := h (true, true) trivial (true, false) trivial rfl; simp [differ] at this
  · intro h; have := h (true, true) trivial (false, true) trivial rfl; simp [differ] at this
  · intro h; have := h (true, true) trivial (false, false) trivial rfl; simp at this

/-- Operations: `true` flips both readings (keeps parity); `false` resets the second reading. -/
def act : Coord → Bool → Coord
  | (x, y), true => (!x, !y)
  | (x, _), false => (x, false)

theorem flip_keeps_parity {s s' : Coord} (h : differ s = differ s') : Fut act differ {true} s s' := by
  refine le_fut (fun s s' => differ s = differ s') (fun _ _ h => h) ?_ h
  intro s s' o ho h
  rw [Set.mem_singleton_iff] at ho; subst ho
  revert s s'; decide

theorem reset_full (s s' : Coord) : Fut act differ {true, false} s s' ↔ s = s' := by
  constructor
  · intro h
    have h0 := h [] (by simp)
    have h1 := h [false] (by simp)
    clear h
    simp only [runOps, List.foldl] at h0 h1
    revert h0 h1
    revert s s'
    decide
  · rintro rfl; exact (fut_equivalence _).1 s

end Cascade.Observation.Retention.ConsumerRelativeState
