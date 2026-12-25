import CascadeMemory.Histories.JointReturns.SharedOccurrences

/-!
# An edit of a copied value as one shared occurrence or two private ones

Two parts each hold a copy of one value, and an edit sets it.  Composed with the edit as one shared occurrence, the
copies agree in every reachable joint present; with the edit as two private occurrences, one per copy, a joint present
with one copy edited and the other not is reachable (`shared_edit_keeps_copies`).
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.Examples.SharedEdit

open Dynamics.Bisimulation (LTS)
open Dynamics.Runs (Run)

/-- A copy of the value: `false` before the edit, `true` after; every occurrence is the edit. -/
def Copy (L : Type) : LTS Bool L := ⟨fun _ _ y => y = true⟩

theorem copy_run_eq {L : Type} {z x y : Bool} {w : List L} (hx : Run (Copy L) z w x) (hy : Run (Copy L) z w y) :
    x = y := by
  induction w generalizing z with
  | nil => exact (Run.nil_iff.1 hx).symm.trans (Run.nil_iff.1 hy)
  | cons a w ih =>
    obtain ⟨_, rfl, hx⟩ := Run.cons_iff.1 hx
    obtain ⟨_, rfl, hy⟩ := Run.cons_iff.1 hy
    exact ih hx hy

theorem shared_edit_keeps_copies :
    (∀ (w : List Unit) x y, Run (sync (Copy Unit) (Copy Unit) (fun _ => True) (fun _ => True)) (false, false) w (x, y) →
        x = y) ∧
      Run (sync (Copy Bool) (Copy Bool) (· = true) (· = false)) (false, false) [true] (true, false) := by
  refine ⟨fun w x y h => ?_, (run_sync_iff _ _ _ _).2 ⟨?_, ?_⟩⟩
  · obtain ⟨hx, hy⟩ := (run_sync_iff _ _ _ _).1 h
    exact copy_run_eq hx hy
  · exact Run.single rfl
  · exact Run.nil _

end Cascade.Histories.JointReturns.Examples.SharedEdit
