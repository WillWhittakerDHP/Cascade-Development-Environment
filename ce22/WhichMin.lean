import Inquiry.Which
import Inquiry.Closure
/-!
# ce22/WhichMin.lean — the direct `which` answer without `Cascade.Answer` (CE-22)

Experimental Lean, investigator-23.  Imports only `Inquiry.Which` (meaning, `withWhich`, `whichQ`,
`possible_whichQ_iff`) and `Inquiry.Closure` (the relevance closure and its soundness and
completeness).  It restates the declarative status (`statusSemMin`, the same body as
`Cascade.Answer.statusSem`; `ce22/Bridge.lean` proves them equal by `rfl`) and proves that the
closure run per description with no allowance computes it.
-/

namespace CE22.Min
open Cascade

open Classical in
/-- The declarative status of description `x` (same body as `Cascade.Answer.statusSem`). -/
noncomputable def statusSemMin (I : Input) (κ p : Fml) (x : Nat) : Verdict :=
  Verdict.ofPoss ⟨decide (∃ W, Admissible I W ∧ Inquiry.WhichHolds I κ p W x),
    decide (∃ W, Admissible I W ∧ ¬ Inquiry.WhichHolds I κ p W x), false⟩

/-- The exact `which` contract (same body as `Cascade.Answer.WhichCorrect`, over unbundled data). -/
def WhichCorrectMin (I : Input) (κ p : Fml) (st : List (Nat × Verdict)) : Prop :=
  st = (List.range I.nDesc).map fun x => (x, statusSemMin I κ p x)

/-- The verdict of an outcome known to be a verdict. -/
def verdictOrNone : Outcome → Verdict
  | .verdict v => v
  | _ => .noAdmissible

/-- The relevance closure per declared description, no allowance. -/
def whichMin (I : Input) (κ p : Fml) : List (Nat × Verdict) :=
  (List.range I.nDesc).map fun x =>
    (x, verdictOrNone (Inquiry.closureRun (Inquiry.withWhich I κ p) (Inquiry.whichQ I x) none))

theorem whichMin_correct (I : Input) (κ p : Fml) (hwf : I.checkWF = true) :
    WhichCorrectMin I κ p (whichMin I κ p) := by
  have hac : (Inquiry.withWhich I κ p).org.H.acyclicCheck = true := by
    have e : (Inquiry.withWhich I κ p).org = I.org := rfl
    rw [e]; exact checkWF_acyclic hwf
  unfold WhichCorrectMin whichMin
  apply List.map_congr_left
  intro x hx
  have hx' : x < I.nDesc := List.mem_range.mp hx
  simp only [Prod.mk.injEq, true_and]
  rw [Inquiry.closureRun_complete _ _ hac, verdictOrNone, semanticAnswer, statusSemMin, possSem]
  congr 1
  congr 1
  · exact decide_eq_decide.mpr (by rw [Inquiry.possible_whichQ_iff I κ p hwf hx']; simp)
  · exact decide_eq_decide.mpr (by rw [Inquiry.possible_whichQ_iff I κ p hwf hx']; simp)
  · apply @decide_eq_false _ (Classical.propDecidable _)
    rw [Inquiry.possible_whichQ_iff I κ p hwf hx']; simp

end CE22.Min
