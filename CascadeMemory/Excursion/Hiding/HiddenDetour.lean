import CascadeMemory.Excursion.Hiding.HiddenTables
import CascadeMemory.Standin.SummaryRounds

/-!
# A hidden detour changes the table and not the port record

Beside `0 → 1 → 2`, a detour `0 → 3 → 2` through the hidden vertex `3` changes no bounded port record on the visible
vertices, and the table of passages with hidden intermediates gains an entry from `0` to `2` for every bound of at least
two (`detour`).  So equal port records do not give equal tables; the records are equal exactly when the closures of the
tables under walks answer alike (`PortTable.portBound_iff_closed_table`).
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.HiddenTables

open Cascade.Excursion Passage Interfaces Combined

theorem detour : let es := [ge 0 1, ge 1 2]; let es' := es ++ [ge 0 3, ge 3 2]
    (∀ s t L, s ≠ 3 → t ≠ 3 →
      (portBound (unit (ER 4 es)) (· ≠ 3) s t L ↔ portBound (unit (ER 4 es')) (· ≠ 3) s t L)) ∧
      ∀ L ≥ 2, (0, 2, 2) ∈ summary 4 es' (· == 3) L ∧ ∀ w, (0, 2, w) ∉ summary 4 es (· == 3) L := by
  intro es es'
  refine ⟨fun s t L hs ht => exists_congr fun k => and_congr_right fun h1 => and_congr_right fun _ => ?_,
    fun L hL => ?_⟩
  · have map {R R' : ℕ → ℕ → Prop} (f : ℕ → ℕ) (h : ∀ a b, R a b → R' (f a) (f b)) {k a b}
        (w : WSteps (unit R) k a b) : WSteps (unit R') k (f a) (f b) := by
      induction w with
      | nil a => exact .nil _
      | cons e _ ih => exact .cons ⟨e.1, h _ _ e.2⟩ ih
    constructor <;> refine fun h => trav_of_walk hs ht h1 ?_
    · exact map id (fun a b ⟨hb, e, he, h⟩ => ⟨hb, e, List.mem_append_left _ he, h⟩) (trav_walk h)
    · have step : ∀ a b, ER 4 es' a b → ER 4 es (if a = 3 then 1 else a) (if b = 3 then 1 else b) := by
        rintro a b ⟨hb, e, he, rfl, rfl⟩
        clear hb
        revert e; unfold ER; decide
      simpa [hs, ht] using map _ step (trav_walk h)
  · rw [← Standin.Summary.summary_min, ← Standin.Summary.summary_min (es := es)]
    have : min L 4 = 2 ∨ min L 4 = 3 ∨ min L 4 = 4 := by omega
    have none : ∀ m ∈ [2, 3, 4], ∀ x ∈ summary 4 es (· == 3) m, ¬ (x.1 = 0 ∧ x.2.1 = 2) := by decide
    refine ⟨by rcases this with h | h | h <;> rw [h] <;> decide, fun w hw => none _ ?_ _ hw ⟨rfl, rfl⟩⟩
    simpa using this

end Cascade.Excursion.Hiding.HiddenTables
