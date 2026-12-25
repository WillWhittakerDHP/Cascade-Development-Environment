import CascadeMemory.Excursion.Hiding.PortTesting
import Combined.Summary

/-!
# Bounded port observations on a finite ungated part

Closing the finite table of passages with hidden intermediates under bounded weighted walks gives exactly the bounded
port observation `portBound` between visible endpoints (`portBound_iff_closed_table`).
-/
namespace Cascade.Excursion.Hiding.PortTable
open Cascade.Excursion Passage Interfaces

private theorem steps_iff_counted {R : Nat → Nat → Prop} {k s t : Nat} :
    Steps R k s t ↔ Ops.CWalk R k s t := by
  constructor
  · intro h
    induction h with
    | nil a => exact .nil a
    | cons edge _ ih => exact .cons edge ih
  · intro h
    induction h with
    | nil a => exact .nil a
    | cons edge _ ih => exact .cons edge ih

theorem portBound_iff_closed_table {n : Nat} {es : List Prep.GEdge}
    {hid : Nat → Bool} (L s t : Nat) (hs : s < n)
    (hvs : hid s = false) (hvt : hid t = false) :
    portBound (unit (Combined.ER n es)) (fun x => hid x = false) s t L ↔
      ∃ w, 1 ≤ w ∧ w ≤ L ∧ Combined.SW (Combined.summary n es hid L) w s t := by
  rw [← Combined.summary_exact L s t hs hvs hvt]
  constructor
  · rintro ⟨k, pos, bound, trav⟩
    exact ⟨k, pos, bound, steps_iff_counted.mp (steps_iff_unit.mpr (trav_walk trav))⟩
  · rintro ⟨k, pos, bound, walk⟩
    exact ⟨k, pos, bound, trav_of_walk hvs hvt pos (steps_iff_unit.mp (steps_iff_counted.mpr walk))⟩

end Cascade.Excursion.Hiding.PortTable
