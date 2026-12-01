import Cascade.Ask

/-!
# Checked inputs: validation once, for many questions

`Cascade.ask` checks the input on every question (`Cascade.Input.checkWF`).  A `CheckedInput`
carries the proof that one input value passed that check.  `CheckedInput.askPolar` and
`CheckedInput.askWhich` skip the entry's check of the input, check the question's scope, and then
run the same routes in the same order; they are **equal** to `Cascade.askWith` on that input
(`CheckedInput.askPolar_eq`, `CheckedInput.askWhich_eq`), so every answer, refusal and decline
reason is the same, and an invalid input is declined exactly as before (it has no `CheckedInput`).

**Validity is about one value.**  The proof field is a proof about the input itself.  An input with
another organization (`H` or `μ`), description count, candidate list, report, constraint or law is
another value: it is not a `CheckedInput` until it is checked again, and no stored Boolean stands
in for the proof.  The resource policy and the report policies are not read by the check, so one
`CheckedInput` serves every `AskPolicy`.

`CheckedOrg` carries the proof for an organization alone.  `CheckedOrg.input` assembles an input
over it and runs only the checks of the other fields (`Input.restOK`); it accepts exactly the
inputs that `checkWF` accepts (`CheckedOrg.input_eq_checked`).  Those other checks read the
organization's size — a blob named in a constraint or law must exist — so a checked organization
does not make a reorganized input valid (`restOK_reads_org`), and a change of `μ` alone can break
the organization's own check (`wellFormed_reads_μ`).

What is still evaluated per question: the routes' class tests, which are part of their contracts
— the polar routes read the organization's acyclicity, the `which` routes and the polar reference
route evaluate `checkWF` again — so a checked input saves the entry's check, not these.  These checks run in one-pass forms that the compiler substitutes for their definitions, proved equal (`Cascade.FinHigraph.acyclicCheck_eq_fast`, `Cascade.FinHigraph.disjointSource_eq_fast`, `Cascade.Org.wellFormed_eq_fast`).
-/

namespace Cascade

/-- The checks of `checkWF` other than the organization's own. -/
def Input.restOK (I : Input) : Bool :=
  I.cands.length == I.nDesc && I.reports.all (fun r => r.desc < I.nDesc) &&
    I.constraints.all (I.fmlOK I.laws.length 0) &&
    (List.range I.laws.length).all (fun i => match I.laws[i]? with
      | some lw => I.fmlOK i lw.arity lw.body
      | none => true)

theorem Input.checkWF_split (I : Input) : I.checkWF = (I.org.wellFormed && I.restOK) := by
  simp only [Input.checkWF, Input.restOK, Bool.and_assoc]
  rfl

/-- An organization together with the proof that it is well formed. -/
structure CheckedOrg where
  org : Org
  wf : org.wellFormed = true

/-- Check an organization once. -/
def Org.checked (O : Org) : Option CheckedOrg :=
  if h : O.wellFormed = true then some ⟨O, h⟩ else none

theorem Org.checked_isSome (O : Org) : O.checked.isSome = O.wellFormed := by
  unfold Org.checked
  by_cases h : O.wellFormed = true <;> simp [h]

theorem Org.checked_org {O : Org} {C : CheckedOrg} (h : O.checked = some C) : C.org = O := by
  unfold Org.checked at h
  split at h
  · cases h; rfl
  · cases h

/-- An input together with the proof that it passes `checkWF`. -/
structure CheckedInput where
  input : Input
  wf : input.checkWF = true

/-- Check an input once. -/
def Input.checked (I : Input) : Option CheckedInput :=
  if h : I.checkWF = true then some ⟨I, h⟩ else none

theorem Input.checked_isSome (I : Input) : I.checked.isSome = I.checkWF := by
  unfold Input.checked
  by_cases h : I.checkWF = true <;> simp [h]

theorem Input.checked_input {I : Input} {C : CheckedInput} (h : I.checked = some C) : C.input = I := by
  unfold Input.checked at h
  split at h
  · cases h; rfl
  · cases h

/-- **An input over a checked organization**, checking only the other fields. -/
def CheckedOrg.input (O : CheckedOrg) (nDesc : Nat) (cands : List (List (Option Nat)))
    (reports : List Report) (policy : List (Nat × Policy)) (constraints : List Fml) (laws : List Law) :
    Option CheckedInput :=
  if h : (⟨nDesc, cands, O.org, reports, policy, constraints, laws⟩ : Input).restOK = true then
    some ⟨⟨nDesc, cands, O.org, reports, policy, constraints, laws⟩, by
      rw [Input.checkWF_split]; simp only [O.wf, h, Bool.and_self]⟩
  else none

/-- **It accepts exactly the inputs that the full check accepts.** -/
theorem CheckedOrg.input_eq_checked (O : CheckedOrg) (nDesc : Nat) (cands : List (List (Option Nat)))
    (reports : List Report) (policy : List (Nat × Policy)) (constraints : List Fml) (laws : List Law) :
    O.input nDesc cands reports policy constraints laws =
      (⟨nDesc, cands, O.org, reports, policy, constraints, laws⟩ : Input).checked := by
  have hw : ∀ I : Input, I.org = O.org → (I.checkWF = true ↔ I.restOK = true) := by
    intro I hI; rw [Input.checkWF_split, hI, O.wf]; simp
  unfold CheckedOrg.input Input.checked
  by_cases h : (⟨nDesc, cands, O.org, reports, policy, constraints, laws⟩ : Input).restOK = true
  · have h' := (hw _ rfl).mpr h
    simp only [h, h', dite_true]
  · have h' : ¬ (⟨nDesc, cands, O.org, reports, policy, constraints, laws⟩ : Input).checkWF = true :=
      fun c => h ((hw _ rfl).mp c)
    simp only [h, h']

namespace CheckedInput

open Answer

/-- The validation of a polar question about a checked input: the question's scope only. -/
def validatePolar (C : CheckedInput) (q : Question) : Option Decline :=
  if C.input.checkQ q then none
  else some (.outOfScope "unbound variable, undeclared description, blob out of range, or law call out of range")

theorem validatePolar_eq (C : CheckedInput) (q : Question) :
    Answer.validatePolar ⟨C.input, q⟩ = C.validatePolar q := by
  simp [Answer.validatePolar, validatePolar, C.wf]

/-- **A polar question about a checked input.** -/
def askPolar (p : AskPolicy) (C : CheckedInput) (q : Question) : Reply :=
  .polar (dispatch (fun _ => C.validatePolar q) (Setting.polar.registry p.toSearchPolicy) ⟨C.input, q⟩)

/-- **Equal to `Cascade.askWith`.** -/
theorem askPolar_eq (p : AskPolicy) (C : CheckedInput) (q : Question) :
    C.askPolar p q = askWith p (.polar ⟨C.input, q⟩) := by
  simp only [askPolar, askWith, AskSetting.ask, Setting.askWith, dispatch]
  rw [validatePolar_eq]

/-- The validation of a `which` question about a checked input: the question's scope only. -/
def validateWhich (C : CheckedInput) (qual body : Fml) : Option Decline :=
  if Inquiry.whichOK C.input qual body then none
  else some (.outOfScope "which question: qualification or body out of scope (one bound description v 0)")

theorem validateWhich_eq (C : CheckedInput) (qual body : Fml) :
    Answer.validateWhich ⟨C.input, qual, body⟩ = C.validateWhich qual body := by
  simp [Answer.validateWhich, validateWhich, C.wf]

/-- **A `which` question about a checked input.** -/
def askWhich (p : AskPolicy) (C : CheckedInput) (qual body : Fml) : Reply :=
  .which (dispatch (fun _ => C.validateWhich qual body) (Setting.which.registry p.toSearchPolicy)
    ⟨C.input, qual, body⟩)

/-- **Equal to `Cascade.askWith`.** -/
theorem askWhich_eq (p : AskPolicy) (C : CheckedInput) (qual body : Fml) :
    C.askWhich p qual body = askWith p (.which ⟨C.input, qual, body⟩) := by
  simp only [askWhich, askWith, AskSetting.ask, Setting.askWith, dispatch]
  rw [validateWhich_eq]

end CheckedInput

/-! ### A checked organization does not validate a changed input -/

section Invalidation

/-- A whole `0` over `K` atomic parts `1 … K`; part `i` places bearer `i - 1`. -/
def flatOrg (K : Nat) : Org :=
  ⟨K + 1, ⟨fun x => if x.val = 0 then (List.range K).filterMap (fun i =>
      if h : i + 1 < K + 1 then some ⟨i + 1, h⟩ else none) else [], fun _ _ => 0, []⟩,
    fun x => if x.val = 0 then [] else [x.val - 1]⟩

/-- A constraint naming blob 5. -/
def namesBlob5 : Input := ⟨1, [[none, some 0]], flatOrg 5, [], [], [.constituent 5 (.d 0)], []⟩

/-- **The other checks read the organization**: valid over a six-blob organization, the same
fields name a blob that does not exist over a three-blob one. -/
theorem restOK_reads_org :
    namesBlob5.restOK = true ∧ namesBlob5.checkWF = true ∧
      ({ namesBlob5 with org := flatOrg 2 } : Input).restOK = false := by
  decide

/-- Two atomic blobs holding bearer 0. -/
def sharedBearer : Org := { flatOrg 2 with μ := fun _ => [0] }

/-- **Changing `μ` alone breaks the organization's check**: the flat organization is well formed,
the same containment with two atomic blobs holding one bearer is not. -/
theorem wellFormed_reads_μ : (flatOrg 2).wellFormed = true ∧ sharedBearer.wellFormed = false := by
  decide

end Invalidation

end Cascade
