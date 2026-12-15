import Cascade.Answer.Which
/-!
# ce22/WhichDirect.lean — a `which` entry for an application that builds its own inputs (CE-22)

Experimental Lean, investigator-23.  Imports `Cascade.Answer.Which` only (not `Cascade.Ask`,
not `Cascade.Checked`).

1. `whichStatus_agree_wf` — the agreement of the question-directed `which/status` route with the
   exact contract `WhichCorrect`, **without** the scope hypothesis `Inquiry.whichOK`: the release's
   `Cascade.Answer.whichStatus_agree` carries `hp : checkWF ∧ whichOK` but its proof uses `hp.1` only.
2. `whichDirect` / `whichDirect_correct` — the relevance closure run per description with **no**
   state allowance; the result is the exact `which` answer for every well-formed input and every
   qualification and body (no scope check, no `Outcome` handling, no decline): one obligation,
   `I.checkWF = true`, discharged once per input.
3. `askIn_which_sound` — the generic entry at `Setting.which`, sound without `Cascade.Ask`.
-/

namespace CE22
open Cascade Cascade.Answer

/-- `which/status` agreement with only the input's well-formedness. -/
theorem whichStatus_agree_wf (n : Nat) (a : WhichAsk) (st : WhichStatus)
    (hwf : a.I.checkWF = true) (h : whichExec n a = .answer st) : WhichCorrect a st :=
  statusExec_correct a _ (fun _ _ hx hv => closureStatus_verdict a.I a.qual a.body hwf hx hv) h

/-- The relevance closure per description, no allowance: one verdict per declared description. -/
def whichDirect (I : Input) (κ p : Fml) : WhichStatus :=
  (List.range I.nDesc).map fun x => (x, verdictOf (closureStatus I κ p none x))

/-- With no allowance each closure search returns a verdict. -/
theorem closureStatus_none (I : Input) (κ p : Fml) (hwf : I.checkWF = true) (x : Nat) :
    ∃ v, closureStatus I κ p none x = .verdict v := by
  have hac : (Inquiry.withWhich I κ p).org.H.acyclicCheck = true := by
    have e : (Inquiry.withWhich I κ p).org = I.org := rfl
    rw [e]; exact checkWF_acyclic hwf
  exact ⟨_, Inquiry.closureRun_complete _ _ hac⟩

/-- **The direct `which` answer is the exact answer**, for every well-formed input, qualification
and body. -/
theorem whichDirect_correct (I : Input) (κ p : Fml) (hwf : I.checkWF = true) :
    WhichCorrect ⟨I, κ, p⟩ (whichDirect I κ p) := by
  unfold WhichCorrect whichDirect
  apply List.map_congr_left
  intro x hx
  have hx' : x < I.nDesc := List.mem_range.mp hx
  obtain ⟨v, hv⟩ := closureStatus_none I κ p hwf x
  simp only [Prod.mk.injEq, true_and]
  rw [hv]
  exact closureStatus_verdict I κ p hwf hx' hv

/-- The same over a checked input (the type of `Cascade.Checked` restated here to avoid importing
`Cascade.Ask`). -/
structure WfInput where
  input : Input
  wf : input.checkWF = true

def WfInput.which (C : WfInput) (κ p : Fml) : WhichStatus := whichDirect C.input κ p

theorem WfInput.which_correct (C : WfInput) (κ p : Fml) :
    WhichCorrect ⟨C.input, κ, p⟩ (C.which κ p) := whichDirect_correct _ _ _ C.wf

/-- The generic entry at `Setting.which` is sound without `Cascade.Ask`. -/
theorem askIn_which_sound {a : WhichAsk} {st : WhichStatus} {r : WhichRoute}
    (h : askIn Setting.which a = .answered st r) : WhichCorrect a st := askIn_sound h

end CE22
