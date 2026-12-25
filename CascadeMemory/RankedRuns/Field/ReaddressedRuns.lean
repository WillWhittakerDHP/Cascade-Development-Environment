import CascadeMemory.RankedRuns.Field.SharedFaults

/-!
# When the chance of re-addressing a report admits further histories

A pair of runs of parts A and B is admissible iff both are lawful and the report holds of A, or can be rejected at a
finite price, or can be re-addressed at a finite price to B and holds there (`exists_feasible_reading_iff`). With
rejection and re-addressing both on offer the question about B can keep both answers (`B_question_open`), although each
option alone settles it, oppositely (`B_question_separates`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.Field.Readdress

variable {HA HB : Type*} (lawA : HA → ℕ∞) (lawB : HB → ℕ∞) (pA : HA → Prop) (pB : HB → Prop)
  [DecidablePred pA] [DecidablePred pB]

theorem exists_feasible_reading_iff (e ra : ℕ∞) (a : HA) (b : HB) :
    (∃ s, (a, b, s) ∈ Feasible (readCost lawA lawB pA pB e ra)) ↔
      lawA a < ⊤ ∧ lawB b < ⊤ ∧ (pA a ∨ e < ⊤ ∨ ra < ⊤ ∧ pB b) := by
  constructor
  · rintro ⟨_ | _ | _, h⟩ <;> simp only [Feasible, readCost, Set.mem_ofPred_eq] at h <;>
      (try split_ifs at h) <;> simp_all
  · rintro ⟨ha, hb, h | h | ⟨h, h'⟩⟩
    · exact ⟨.asA, by simp_all [Feasible, readCost]⟩
    · exact ⟨.reject, by simp_all [Feasible, readCost]⟩
    · exact ⟨.toB, by simp_all [Feasible, readCost]⟩

theorem B_question_open :
    field (readCost lawAw θF (fun a => a = true) (fun b => b = true) 2 1) (fun x => x.2.1) = Set.univ := by
  ext b; rw [mem_field_iff_exists]; simp only [Set.mem_univ, iff_true]; revert b; decide

end Cascade.RankedRuns.Field.Readdress
