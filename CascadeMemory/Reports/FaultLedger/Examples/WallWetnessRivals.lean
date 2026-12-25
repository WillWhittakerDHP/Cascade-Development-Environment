import CascadeMemory.Answer.Field.Persistence.CostTableReaders
import CascadeMemory.Reports.FaultLedger.OrderEffects
import CascadeMemory.Reports.FaultLedger.PredecessorPrices

/-!
# Other rules with the transmission table

The penalties of the transmission rule for the deliveries `C, A, B` and `A, C, B`, at every history, are also those of a
reader that forgets which sources it has charged and keeps only the costs and the last report (`lastReportStep`), and of
prices that depend on the set of earlier reports, without labels (`exemptingPrice`, `transPen_eq_rivals`).

The transmission costs of `A, C` and `C, A` are equal and `B` separates them, so no update computes the transmission
costs from the costs before, and no update that respects shifts gives them even up to a constant
(`transmission_no_costTable_reader`).  Without that restriction some update does the latter
(`Cascade.Answer.Field.Persistence.exists_costTable_reader`).
-/

set_option autoImplicit false

namespace Cascade.Reports.FaultLedger.Examples.WallWetness

open Answer.Field.Persistence OrderEffects PredecessorPrices

/-- Charge a violated report the cost of its source, unless the last report came from that source and is violated too.
-/
def lastReportStep (s : (H → ℕ) × Option WallWetness.Report) (r : WallWetness.Report) :
    (H → ℕ) × Option WallWetness.Report :=
  (fun h => s.1 h + if r.viol h ∧ ¬ s.2.any (fun a => a.src = r.src ∧ a.viol h) then r.src.cost else 0, some r)

/-- Charge a violated report the cost of its source, except `A` read after `C` alone where `B` is violated too. -/
def exemptingPrice (S : Finset WallWetness.Report) (r : WallWetness.Report) (h : H) : ℕ :=
  if r.viol h ∧ ¬ (r = A ∧ S = {C} ∧ B.viol h) then r.src.cost else 0

theorem transPen_eq_rivals : ∀ xs ∈ [[C, A, B], [A, C, B]],
    transPen xs = (xs.foldl lastReportStep (0, none)).1 ∧ transPen xs = total exemptingPrice ∅ xs := by
  decide

theorem transmission_no_costTable_reader (d : ℕ) :
    (¬ ∃ U : (H → ℕ) → WallWetness.Report → H → ℕ, ∀ xs r, transmission d (xs ++ [r]) = U (transmission d xs) r) ∧
      ¬ ∃ (g : List WallWetness.Report → H → ℕ) (U : (H → ℕ) → WallWetness.Report → H → ℕ),
        (∀ t t' r, ShiftEq t t' → ShiftEq (U t r) (U t' r)) ∧
        (∀ xs r, g (xs ++ [r]) = U (g xs) r) ∧ ∀ xs, ShiftEq (g xs) (transmission d xs) := by
  obtain ⟨e, ne⟩ := trans_AC_CA d
  refine ⟨fun ⟨U, hU⟩ => ne ?_, fun h => ?_⟩
  · exact congrFun ((hU [A, C] B).trans (e ▸ (hU [C, A] B).symm)) DDD
  · obtain ⟨c, hc⟩ := (exists_shift_reader_iff _).1 h [A, C] [C, A] B ⟨0, by simp [e]⟩
    have h₁ := hc DDD
    have h₂ := hc WWW
    simp only [List.cons_append, List.nil_append, table_CAB d, table_ACB d] at h₁ h₂
    omega

end Cascade.Reports.FaultLedger.Examples.WallWetness
