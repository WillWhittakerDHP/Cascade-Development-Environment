import CascadeMemory.Observation.Retention.FiniteRecords
import CascadeMemory.Inquiry.Revision.EditRepertoires
import Mathlib.Computability.Halting

/-!
# Whether a finite record exists cannot be decided from a program

On a nonempty family closed under the admissible operations, a record that answers the present question and updates
itself can be finite exactly when the future-answer map takes finitely many values (`exists_record_iff`).  For a
finite state space given by tables the classes are computed by splitting
(`Cascade.Dynamics.Bisimulation.approx_card_eq_csr`).  For infinitely many states no algorithm decides from programs
for the operation and the report whether a finite record exists: not even when the state is a count of steps, the one
operation adds one, and only the report varies (`finite_record_undecidable`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention

open Nat.Partrec (Code)
open Withdrawal.Ledgers.EntryLedger (runOps)

/-- The count is a square and the program `c`, run on input `0`, has not halted within that count. -/
def squareWhileRunning (c : Code) (n : ℕ) : Prop := IsSquare n ∧ Code.evaln n c 0 = none

theorem squareWhileRunning_computable : ComputablePred fun p : Code × ℕ => squareWhileRunning p.1 p.2 := by
  have sq (n : ℕ) : IsSquare n ↔ n.sqrt * n.sqrt = n := by
    rw [← Nat.exists_mul_self n]; exact exists_congr fun _ => eq_comm
  refine PrimrecPred.computablePred (PrimrecPred.and ?_ ?_)
  · refine PrimrecPred.of_eq (Primrec.eq.comp (Primrec.nat_mul.comp ?_ ?_) Primrec.snd) fun p => (sq p.2).symm <;>
      exact Primrec.nat_sqrt.comp Primrec.snd
  · exact Primrec.eq.comp (Code.primrec_evaln.comp
      ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0))) (Primrec.const none)

theorem finite_record_undecidable :
    ¬ ComputablePred fun c : Code =>
      (Set.range (futMap (fun n (_ : Unit) => n + 1) (squareWhileRunning c) Set.univ)).Finite := by
  refine fun h => ComputablePred.halting_problem 0 (h.of_eq fun c => ⟨fun hf => ?_, fun hd => ?_⟩)
  · by_contra hd
    have e : squareWhileRunning c = IsSquare := funext fun n => propext <| and_iff_left <|
      Option.eq_none_iff_forall_not_mem.2 fun a ha =>
        hd (Part.dom_iff_mem.2 ⟨a, Code.evaln_sound ha⟩)
    rw [e] at hf
    exact Set.infinite_range_of_injective (fun n m h =>
      (Inquiry.Revision.no_finite_record_of_squares.2.1 n m).1 (futMap_eq_iff.1 h)) hf
  · obtain ⟨a, ha⟩ := Part.dom_iff_mem.1 hd
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 ha
    have run (w : List Unit) (n : ℕ) : n ≤ runOps (fun n _ => n + 1) n w := by
      induction w generalizing n with
      | nil => exact le_rfl
      | cons _ w ih => exact n.le_succ.trans (ih _)
    have stop (n : ℕ) (hn : k ≤ n) : ¬ squareWhileRunning c n := fun h => by
      have := Code.evaln_mono hn hk
      simp [h.2] at this
    refine ((Set.finite_Iic k).image (futMap (fun n (_ : Unit) => n + 1) (squareWhileRunning c) Set.univ)).subset
      (Set.range_subset_iff.2 fun n => ?_)
    rcases le_total n k with hn | hn
    · exact ⟨n, hn, rfl⟩
    · refine ⟨k, Set.self_mem_Iic, funext fun w =>
        propext (iff_of_false (stop _ (run _ _)) (stop _ (hn.trans (run _ _))))⟩

end Cascade.Observation.Retention
