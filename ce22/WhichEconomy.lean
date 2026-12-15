import Cascade.Answer.Which

/-!
# CE-22 — what a `which`-only application must carry

Results stated and proved for the CE-22 account (`ce22/account.md`).  Only `Cascade.Answer.Which`
is imported: not `Cascade.Ask`, so none of the other twelve settings is loaded.

* `whichExec_correct_of_wf` — the question-directed route `which/status` is correct under
  well-formedness alone; the library's `whichStatus_agree` also asks for the scope check `whichOK`,
  which its proof never uses.
* `askIn_which_of_exec` — on a validated question, when the closure route answers, the generic entry
  `askIn Setting.which` answers with the same list and names `which/status`: calling the route
  directly is a faithful replacement for the entry on that branch.
* `statusSem_yes`, `statusSem_no` — what a status component says, as a proposition.
* `possibleAnswers`, `possibleAnswers_complete`, `possibleAnswers_sound` — a correct status list
  determines exactly the descriptions that are an answer in some admissible interpretation.
* `whichJoint_correct` — the composite: status list first, then `Inquiry.whichFamily` over the
  possible answers, gives the joint answer-set family (no entry point of `Cascade.ask` serves this).
-/

namespace CE22
open Cascade Cascade.Answer

/-- **The closure route needs only well-formedness.** -/
theorem whichExec_correct_of_wf (n : Nat) (a : WhichAsk) (hwf : a.I.checkWF = true)
    {st : WhichStatus} (h : whichExec n a = .answer st) : WhichCorrect a st :=
  statusExec_correct a _ (fun _ _ hx hv => closureStatus_verdict a.I a.qual a.body hwf hx hv) h

/-- On a validated question, if the closure route answers under the default allowance, the generic
entry gives that answer and names `which/status`. -/
theorem askIn_which_of_exec (a : WhichAsk) (hwf : a.I.checkWF = true)
    (hw : Inquiry.whichOK a.I a.qual a.body = true) {st : WhichStatus}
    (h : whichExec SearchPolicy.default.states a = .answer st) :
    askIn Setting.which a = .answered st .status := by
  have hv : validateWhich a = none := by simp [validateWhich, hwf, hw]
  show dispatch validateWhich (whichRoutes SearchPolicy.default) a = _
  unfold dispatch
  rw [hv]
  simp only [whichRoutes, SearchPolicy.default, List.singleton_append, ↓reduceIte, tryRoutes]
  have hc : (whichStatusRoute 100000).cls a = true := by simp [whichStatusRoute, hwf, hw]
  simp only [hc, ↓reduceIte]
  have he : (whichStatusRoute 100000).exec a = .answer st := h
  rw [he]
  rfl

theorem ofPoss_yes (y z : Bool) : (Verdict.ofPoss ⟨y, z, false⟩).poss.has .yes = y := by
  cases y <;> cases z <;> rfl

theorem ofPoss_no (y z : Bool) : (Verdict.ofPoss ⟨y, z, false⟩).poss.has .no = z := by
  cases y <;> cases z <;> rfl

/-- The `yes` component of a status: `x` is an answer in some admissible interpretation. -/
theorem statusSem_yes (I : Input) (κ p : Fml) (x : Nat) :
    (statusSem I κ p x).poss.has .yes = true ↔ ∃ W, Admissible I W ∧ Inquiry.WhichHolds I κ p W x := by
  rw [statusSem, ofPoss_yes]; simp

/-- The `no` component of a status: `x` is not an answer in some admissible interpretation. -/
theorem statusSem_no (I : Input) (κ p : Fml) (x : Nat) :
    (statusSem I κ p x).poss.has .no = true ↔ ∃ W, Admissible I W ∧ ¬ Inquiry.WhichHolds I κ p W x := by
  rw [statusSem, ofPoss_no]; simp

/-- The descriptions a status list reports as possibly an answer. -/
def possibleAnswers (st : WhichStatus) : List Nat :=
  (st.filter fun e => e.2.poss.has .yes).map (·.1)

/-- A correct status list lists every description that is an answer in some admissible
interpretation. -/
theorem possibleAnswers_complete {a : WhichAsk} {st : WhichStatus} (h : WhichCorrect a st) :
    ∀ W x, Admissible a.I W → Inquiry.WhichHolds a.I a.qual a.body W x → x ∈ possibleAnswers st := by
  intro W x hW hx
  rw [h]
  simp only [possibleAnswers, List.mem_map, List.mem_filter, List.mem_range]
  exact ⟨(x, statusSem a.I a.qual a.body x), ⟨⟨x, hx.1, rfl⟩,
    (statusSem_yes a.I a.qual a.body x).mpr ⟨W, hW, hx⟩⟩, rfl⟩

/-- … and only such descriptions. -/
theorem possibleAnswers_sound {a : WhichAsk} {st : WhichStatus} (h : WhichCorrect a st) {x : Nat}
    (hx : x ∈ possibleAnswers st) : ∃ W, Admissible a.I W ∧ Inquiry.WhichHolds a.I a.qual a.body W x := by
  rw [h] at hx
  simp only [possibleAnswers, List.mem_map, List.mem_filter, List.mem_range] at hx
  obtain ⟨e, ⟨⟨y, -, rfl⟩, hy⟩, rfl⟩ := hx
  exact (statusSem_yes a.I a.qual a.body y).mp hy

/-- **The joint answer-set family from a correct status list.**  Enumerating `Inquiry.whichFamily`
over the possible answers read off a correct status list (any status list the entry returns) gives
exactly the answer sets of the admissible interpretations, whenever the enumeration stays under its
cap and every candidate run returns a verdict. -/
theorem whichJoint_correct (a : WhichAsk) (hwf : a.I.checkWF = true)
    (hw : Inquiry.whichOK a.I a.qual a.body = true) {st : WhichStatus} (hst : WhichCorrect a st)
    {cap : Nat} {b : Option Nat} {fam : List (List Nat × Outcome)}
    (hf : Inquiry.whichFamily a.I a.qual a.body (possibleAnswers st) cap b = some fam)
    (hall : fam.all (fun e => Inquiry.isVerdict e.2) = true) :
    (∀ e ∈ fam, (Inquiry.outPoss e.2).has .yes = true →
      ∃ W, Admissible a.I W ∧ ∀ x < a.I.nDesc, (x ∈ e.1 ↔ Inquiry.WhichHolds a.I a.qual a.body W x)) ∧
    (∀ W, Admissible a.I W → ∃ e ∈ fam, (Inquiry.outPoss e.2).has .yes = true ∧
      ∀ x < a.I.nDesc, (x ∈ e.1 ↔ Inquiry.WhichHolds a.I a.qual a.body W x)) :=
  Inquiry.whichFamily_correct a.I a.qual a.body hwf hw hf hall (possibleAnswers_complete hst)

/-- The joint answer as one route-shaped procedure: statuses by the closure route, then the family
over the possible answers.  Declines at the status stage as `whichExec` does; `none` at the family
stage means the cap was hit. -/
def whichJointExec (n cap : Nat) (a : WhichAsk) :
    RouteOut (WhichStatus × Option (List (List Nat × Outcome))) :=
  match whichExec n a with
  | .answer st => .answer (st, Inquiry.whichFamily a.I a.qual a.body (possibleAnswers st) cap (some n))
  | .decline d => .decline d

theorem whichJointExec_status (n cap : Nat) (a : WhichAsk) (hwf : a.I.checkWF = true)
    {st : WhichStatus} {fo : Option (List (List Nat × Outcome))}
    (h : whichJointExec n cap a = .answer (st, fo)) :
    WhichCorrect a st ∧ fo = Inquiry.whichFamily a.I a.qual a.body (possibleAnswers st) cap (some n) := by
  unfold whichJointExec at h
  split at h
  · rename_i st' he
    simp only [RouteOut.answer.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨whichExec_correct_of_wf n a hwf he, rfl⟩
  · cases h

end CE22
