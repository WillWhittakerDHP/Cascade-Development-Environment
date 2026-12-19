import Inquiry.Closure

/-!
# CE-22 low-import variant (experimenter-2)

Imports `Inquiry.Closure` only (31 repository modules).  The library's contract
`Cascade.Answer.WhichCorrect` is not in scope here, so the semantic target is restated
(`statusSem'`), verbatim from `Cascade.Answer.statusSem`; `CE22/WhichBridge.lean` proves the two equal
by `rfl` (and needs `Cascade.Answer.Which`).
-/

namespace CE22.Low
open Cascade

open Classical in
/-- Restatement of `Cascade.Answer.statusSem`. -/
noncomputable def statusSem' (I : Input) (κ p : Fml) (x : Nat) : Verdict :=
  Verdict.ofPoss ⟨decide (∃ W, Admissible I W ∧ Inquiry.WhichHolds I κ p W x),
    decide (∃ W, Admissible I W ∧ ¬ Inquiry.WhichHolds I κ p W x), false⟩

/-- One closure search per declared description; no allowance. -/
def status (I : Input) (κ p : Fml) (x : Nat) : Outcome :=
  Inquiry.closureRun (Inquiry.withWhich I κ p) (Inquiry.whichQ I x) none

def step (I : Input) (κ p : Fml) (x : Nat) : Except Nat (Nat × Verdict) :=
  match status I κ p x with
  | .verdict v => .ok (x, v)
  | _ => .error x

/-- The operation: the verdict list, or the first description whose search did not give a verdict. -/
def lowWhich (I : Input) (κ p : Fml) : Except Nat (List (Nat × Verdict)) :=
  (List.range I.nDesc).mapM (step I κ p)

theorem acyclic_of_wf {I : Input} (κ p : Fml) (hwf : I.checkWF = true) :
    (Inquiry.withWhich I κ p).org.H.acyclicCheck = true := by
  have e : (Inquiry.withWhich I κ p).org = I.org := rfl
  rw [e]
  unfold Input.checkWF Org.wellFormed at hwf
  simp only [Bool.and_eq_true] at hwf
  exact hwf.1.1.1.1.1.1

theorem status_verdict {I : Input} {κ p : Fml} (hwf : I.checkWF = true) {x : Nat} (hx : x < I.nDesc)
    {v : Verdict} (hv : status I κ p x = .verdict v) : v = statusSem' I κ p x := by
  rw [Inquiry.closureRun_sound _ _ _ (acyclic_of_wf κ p hwf) hv, semanticAnswer, statusSem', possSem]
  congr 1
  congr 1
  · exact decide_eq_decide.mpr (by rw [Inquiry.possible_whichQ_iff I κ p hwf hx]; simp)
  · exact decide_eq_decide.mpr (by rw [Inquiry.possible_whichQ_iff I κ p hwf hx]; simp)
  · apply @decide_eq_false _ (Classical.propDecidable _)
    rw [Inquiry.possible_whichQ_iff I κ p hwf hx]; simp

theorem mapM_ok {α β ε : Type} (f : α → Except ε β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = .ok (g x)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a List.mem_cons_self,
      mapM_ok f g l (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

/-- **Totality and soundness at once.** -/
theorem lowWhich_eq {I : Input} {κ p : Fml} (hwf : I.checkWF = true) :
    lowWhich I κ p = .ok ((List.range I.nDesc).map fun x => (x, statusSem' I κ p x)) := by
  apply mapM_ok
  intro x hx
  have hx' := List.mem_range.mp hx
  have h := Inquiry.closureRun_complete (Inquiry.withWhich I κ p) (Inquiry.whichQ I x)
    (acyclic_of_wf κ p hwf)
  have hs : status I κ p x = .verdict (semanticAnswer (Inquiry.withWhich I κ p) (Inquiry.whichQ I x)) := h
  unfold step
  rw [hs, ← status_verdict hwf hx' hs]

end CE22.Low
