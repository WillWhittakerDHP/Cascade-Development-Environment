import CascadeMemory.Withdrawal.Partners.Equivalence
import Mathlib.Order.Minimal

/-!
# Minimal withdrawals do not determine an antitone admission

For the antitone side `W1` the withdrawals under which an entry is admitted need not form an upper set, and the minimal
ones do not determine it: two entries have the same minimal admitting withdrawal, the empty one, and after the report is
withdrawn one is admitted and the other is not (`minimal_withdrawals_not_determine`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Partners

theorem minimal_withdrawals_not_determine :
    {D | Minimal (fun D => W1 D () false) D} = {D | Minimal (fun D => W1 D () true) D} ∧
      ¬ Monotone (fun D => W1 D () false) ∧ ¬ W1 {()} () false ∧ W1 {()} () true := by
  have h : ¬ W1 {()} () false := by simp [W1]
  refine ⟨?_, fun hm => h (hm (Set.empty_subset _) (.inr rfl)), h, .inl rfl⟩
  have min (b : Bool) (D : Set Unit) : Minimal (fun D => W1 D () b) D ↔ D = ∅ :=
    ⟨fun hD => Set.subset_empty_iff.1 (hD.2 (.inr rfl) (Set.empty_subset D)),
      fun e => e ▸ ⟨.inr rfl, fun _ _ _ => Set.empty_subset _⟩⟩
  simp only [min]

end Cascade.Withdrawal.Partners
