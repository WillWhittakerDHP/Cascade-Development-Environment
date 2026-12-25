import CascadeMemory.Histories.Records.Counterexamples
import CascadeMemory.Inquiry.Revision.Justification

/-!
# Withdrawing one of two independent reports under a fault bound

The base of the inquiry bounds the number of faulty processes by one, and each report that there is a leak holds
unless its process is faulty.  Two reports from different processes exclude "no leak" together and neither does alone;
two reports from one process never exclude it (`excludes_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Justification.Examples.FaultBounded

open Histories.Records.Counterexamples

/-- Report `t` says that there is a leak and comes from the process whose fault is `fault t`. -/
def J (fault : Fin 2 → FW → Bool) : JInquiry FW (Fin 2) := ⟨{w | oneFault w}, fun t => soundIf (fault t), fun _ => ∅⟩

theorem excludes_iff (E : Set (Fin 2)) :
    ((∀ w ∈ fam (J ![fun w => w.2.1, fun w => w.2.2]) E, w.1 ≠ false) ↔ E = Set.univ) ∧
      ¬ ∀ w ∈ fam (J fun _ w => w.2.1) E, w.1 ≠ false := by
  have hin (f) (t : Fin 2) : In (J f) E t ↔ t ∈ E :=
    ⟨fun h => by cases h with | asserted h => exact h | derived h _ => exact h.elim, .asserted⟩
  simp only [fam, Support.fam, hin]
  simp only [J, Set.mem_ofPred_eq, Fin.forall_fin_two, Set.eq_univ_iff_forall]
  by_cases h0 : (0 : Fin 2) ∈ E <;> by_cases h1 : (1 : Fin 2) ∈ E <;> simp [h0, h1, oneFault, soundIf]

end Cascade.Inquiry.Revision.Justification.Examples.FaultBounded
