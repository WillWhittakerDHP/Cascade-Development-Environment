import Cascade.Answer.Search
import Cascade.Answer.Unary
import Inquiry.Which
import Inquiry.Closure

/-!
# Cascade.Answer.Which — the exact status of a `which` question

A `which` question `which κ p` asks which declared descriptions `x` satisfy `κ ∧ p` (with the bound
description `v 0` read as `x`; `Inquiry.WhichHolds`).  Its exact answer is, for **every** declared
description in index order, the verdict of "is `x` an answer?" over the admissible family:

* `yes` is possible exactly when some admissible interpretation makes `x` an answer;
* `no` is possible exactly when some admissible interpretation does not;
* `inapplicable` is never possible (the status question has presupposition `tt`).

`statusSem I κ p x` is that verdict, defined declaratively; `WhichCorrect a st` says that `st` is
**equal** to the list `[(0, statusSem … 0), …, (nDesc - 1, statusSem … (nDesc - 1))]` — every status
component, every description and the canonical order are fixed, so the relation is functional
(`whichCorrect_functional`) and a reported `inapplicable` possibility can never satisfy it
(`whichCorrect_rejects_inapplicable`).  An empty family gives `noAdmissible` for every description,
which is an answer.

The route `whichStatusRoute n` decides each description's status question with the relevance
closure (`Inquiry.closureRun`, state allowance `n`), proved against `WhichCorrect`
(`whichStatus_agree`, each verdict by `Inquiry.closureRun_sound`).  `whichReferenceRoute n` runs
`Inquiry.whichStatus` — one reference search per description — and is the explicit
reference fallback of the setting (`whichReference_agree`); the default policy registers it after
the closure route, the strict policy does not.  The reply names the route that answered.  If a
description's search stops at the allowance, a route declines with the description, the stage and
the allowance actually given — it never returns a partial list and never turns the stop into a
verdict.

**The setting** is the value `Setting.which`: route identifiers `WhichRoute` (`which/status`,
`which/reference`), resource policy `SearchPolicy`.  Both routes apply to every validated question and
`WhichCorrect` is functional, so their order changes which route answers and the cost, never the answer.
The account (`Setting.Account.which`) classifies a validated question by whether its family is free and
whether its body is a unary reference formula under the qualification `tt`; every validated class is
covered by `which/status`, which declines only at its state allowance.
-/

namespace Cascade.Answer
open Cascade

/-- The routes of the `which` setting. -/
inductive WhichRoute where
  /-- the relevance closure per declared description -/
  | status
  /-- one reference search per declared description (fallback) -/
  | reference
  deriving DecidableEq, Repr, Inhabited

/-- A `which` question about an input. -/
structure WhichAsk where
  I : Input
  qual : Fml
  body : Fml

/-- The exact answer: one verdict per declared description, in index order. -/
abbrev WhichStatus := List (Nat × Verdict)

open Classical in
/-- The declarative status of description `x`. -/
noncomputable def statusSem (I : Input) (κ p : Fml) (x : Nat) : Verdict :=
  Verdict.ofPoss ⟨decide (∃ W, Admissible I W ∧ Inquiry.WhichHolds I κ p W x),
    decide (∃ W, Admissible I W ∧ ¬ Inquiry.WhichHolds I κ p W x), false⟩

/-- **The exact contract** of a `which` answer. -/
def WhichCorrect (a : WhichAsk) (st : WhichStatus) : Prop :=
  st = (List.range a.I.nDesc).map fun x => (x, statusSem a.I a.qual a.body x)

theorem whichCorrect_functional : ∀ a s t, WhichCorrect a s → WhichCorrect a t → s = t := by
  intro a s t h1 h2; rw [h1, h2]

theorem ofPoss_noInap (y z : Bool) : (Verdict.ofPoss ⟨y, z, false⟩).poss.has .inapplicable = false := by
  cases y <;> cases z <;> rfl

/-- `statusSem` never allows `inapplicable`. -/
theorem statusSem_inapplicable (I : Input) (κ p : Fml) (x : Nat) :
    (statusSem I κ p x).poss.has .inapplicable = false := ofPoss_noInap _ _

/-- **No bogus `inapplicable`.**  A status list in which some description is reported with an
`inapplicable` possibility is not a correct `which` answer. -/
theorem whichCorrect_rejects_inapplicable {a : WhichAsk} {st : WhichStatus} {x : Nat} {v : Verdict}
    (hm : (x, v) ∈ st) (hv : v.poss.has .inapplicable = true) : ¬ WhichCorrect a st := by
  intro h
  rw [h] at hm
  obtain ⟨y, -, hy⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at hy
  rw [← hy.2, statusSem_inapplicable] at hv
  cases hv

/-- The reference search's verdict on the status question of `x` is `statusSem`. -/
theorem status_verdict_eq (I : Input) (κ p : Fml) (hwf : I.checkWF = true)
    (hw : Inquiry.whichOK I κ p = true) {b : Option Nat} {x : Nat} (hx : x < I.nDesc) {v : Verdict}
    (hv : (Reference.runPolar (Inquiry.withWhich I κ p) (Inquiry.whichQ I x) b).1 = .verdict v) :
    v = statusSem I κ p x := by
  have hrun : Reference.run (Inquiry.withWhich I κ p) (.polar (Inquiry.whichQ I x)) b = .verdict v := by
    rw [Inquiry.run_eq_runPolar _ _ _ (Inquiry.checkWF_withWhich I κ p hwf hw)
      (Inquiry.checkQ_whichQ I κ p hx)]
    exact hv
  rw [Reference.run_sound _ _ b v hrun, semanticAnswer, statusSem, possSem]
  congr 1
  congr 1
  · exact decide_eq_decide.mpr (by rw [Inquiry.possible_whichQ_iff I κ p hwf hx]; simp)
  · exact decide_eq_decide.mpr (by rw [Inquiry.possible_whichQ_iff I κ p hwf hx]; simp)
  · apply @decide_eq_false _ (Classical.propDecidable _)
    rw [Inquiry.possible_whichQ_iff I κ p hwf hx]; simp

/-- The first description whose status search did not return a verdict, with its outcome. -/
def firstStop (st : List (Nat × Outcome)) : Option (Nat × Outcome) :=
  st.find? (fun e => !Inquiry.isVerdict e.2)

/-- A verdict-or-`noAdmissible` reading used only after every outcome is known to be a verdict. -/
def verdictOf : Outcome → Verdict
  | .verdict v => v
  | _ => .noAdmissible

/-- **The answer read off per-description outcomes**: the statuses when every search gave a
verdict, otherwise a decline naming the first description whose search stopped. -/
def statusExec (st : List (Nat × Outcome)) : RouteOut WhichStatus :=
  match firstStop st with
  | none => .answer (st.map fun e => (e.1, verdictOf e.2))
  | some (x, .exhausted k _) =>
      .decline (.resource s!"status search of description {x}" k)
  | some (x, .unsupported r) =>
      .decline (.unsupported s!"status search of description {x}: {reprStr r}")
  | some (x, .verdict _) =>
      .decline (.unsupported s!"status search of description {x}: inconsistent stop")

theorem firstStop_none {st : List (Nat × Outcome)} (h : firstStop st = none) :
    ∀ e ∈ st, Inquiry.isVerdict e.2 = true := by
  intro e he
  have := List.find?_eq_none.mp h e he
  simpa using this

/-- If every verdict of the per-description searches is the declarative status, an answer read
off them is correct. -/
theorem statusExec_correct (a : WhichAsk) (f : Nat → Outcome)
    (hf : ∀ x v, x < a.I.nDesc → f x = .verdict v → v = statusSem a.I a.qual a.body x) {st : WhichStatus}
    (h : statusExec ((List.range a.I.nDesc).map fun x => (x, f x)) = .answer st) : WhichCorrect a st := by
  unfold statusExec at h
  split at h
  · rename_i hnone
    simp only [RouteOut.answer.injEq] at h
    subst h
    have hall := firstStop_none hnone
    unfold WhichCorrect
    simp only [List.map_map]
    apply List.map_congr_left
    intro x hx
    have hxv := hall _ (List.mem_map_of_mem (f := fun x => (x, f x)) hx)
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    revert hxv
    cases ho : f x with
    | verdict v => intro _; exact hf x v (List.mem_range.mp hx) ho
    | unsupported r => simp [Inquiry.isVerdict]
    | exhausted k i => simp [Inquiry.isVerdict]
  all_goals cases h

/-- If no search reports `unsupported`, a decline is a resource stop. -/
theorem statusExec_declines (n : Nat) (f : Nat → Outcome) (hf : ∀ x r, f x ≠ .unsupported r) {d : Decline}
    (h : statusExec ((List.range n).map fun x => (x, f x)) = .decline d) : d.isSupplyOrResource = true := by
  unfold statusExec at h
  split at h
  · cases h
  · simp only [RouteOut.decline.injEq] at h; subst h; rfl
  · rename_i x r hs
    exfalso
    have hm := List.mem_of_find?_eq_some hs
    simp only [List.mem_map] at hm
    obtain ⟨y, _, hy⟩ := hm
    simp only [Prod.mk.injEq] at hy
    exact hf y r (hy.1 ▸ hy.2)
  · rename_i x v hs
    have := List.find?_some hs
    simp [Inquiry.isVerdict] at this

/-! ### The question-directed route: the relevance closure per description -/

/-- The status search of description `x` by the relevance closure. -/
def closureStatus (I : Input) (κ p : Fml) (b : Option Nat) (x : Nat) : Outcome :=
  Inquiry.closureRun (Inquiry.withWhich I κ p) (Inquiry.whichQ I x) b

/-- Every declared description with the outcome of its closure search. -/
def statusList (I : Input) (κ p : Fml) (b : Option Nat) : List (Nat × Outcome) :=
  (List.range I.nDesc).map fun x => (x, closureStatus I κ p b x)

/-- **A verdict of a closure status search is the declarative status.** -/
theorem closureStatus_verdict (I : Input) (κ p : Fml) (hwf : I.checkWF = true)
    {b : Option Nat} {x : Nat} (hx : x < I.nDesc)
    {v : Verdict} (hv : closureStatus I κ p b x = .verdict v) : v = statusSem I κ p x := by
  have hac : (Inquiry.withWhich I κ p).org.H.acyclicCheck = true := by
    have e : (Inquiry.withWhich I κ p).org = I.org := rfl
    rw [e]; exact checkWF_acyclic hwf
  rw [Inquiry.closureRun_sound _ _ b hac hv, semanticAnswer, statusSem, possSem]
  congr 1
  congr 1
  · exact decide_eq_decide.mpr (by rw [Inquiry.possible_whichQ_iff I κ p hwf hx]; simp)
  · exact decide_eq_decide.mpr (by rw [Inquiry.possible_whichQ_iff I κ p hwf hx]; simp)
  · apply @decide_eq_false _ (Classical.propDecidable _)
    rw [Inquiry.possible_whichQ_iff I κ p hwf hx]; simp

/-- The `which` procedure: the relevance closure per description, state allowance `n` each. -/
def whichExec (n : Nat) (a : WhichAsk) : RouteOut WhichStatus :=
  statusExec (statusList a.I a.qual a.body (some n))

theorem whichStatus_agree (n : Nat) (a : WhichAsk) (st : WhichStatus)
    (hp : a.I.checkWF = true ∧ Inquiry.whichOK a.I a.qual a.body = true)
    (h : whichExec n a = .answer st) : WhichCorrect a st :=
  statusExec_correct a _ (fun x _ hx hv => closureStatus_verdict a.I a.qual a.body hp.1 hx hv) h

/-- The closure search never reports `unsupported`. -/
theorem closureRun_not_unsupported (I : Input) (q : Question) (b : Option Nat) (r : Reason) :
    Inquiry.closureRun I q b ≠ .unsupported r := by
  rw [Inquiry.closureRun_eq]; exact Inquiry.closureCore_ne_unsupported _ _ _ _ _ _ r

/-- The `which` route declines only at its state allowance. -/
theorem whichStatus_declines_resource (n : Nat) (a : WhichAsk) {d : Decline}
    (h : whichExec n a = .decline d) : d.isSupplyOrResource = true :=
  statusExec_declines _ _ (fun _ r => closureRun_not_unsupported _ _ _ r) h

/-- **The `which` route** (the relevance closure per description, state allowance `n` each). -/
def whichStatusRoute (n : Nat) : Route WhichRoute WhichAsk WhichStatus WhichCorrect where
  id := .status
  Pre := fun a => a.I.checkWF = true ∧ Inquiry.whichOK a.I a.qual a.body = true
  cls := fun a => a.I.checkWF && Inquiry.whichOK a.I a.qual a.body
  cls_sound := fun a h => by simpa [Bool.and_eq_true] using h
  exec := whichExec n
  agree := whichStatus_agree n

/-! ### The reference fallback: the reference search per description -/

/-- The `which` procedure by `Inquiry.whichStatus`: one reference search per description, state
allowance `n` each. -/
def whichReferenceExec (n : Nat) (a : WhichAsk) : RouteOut WhichStatus :=
  statusExec (Inquiry.whichStatus a.I a.qual a.body (some n))

theorem whichReference_agree (n : Nat) (a : WhichAsk) (st : WhichStatus)
    (hp : a.I.checkWF = true ∧ Inquiry.whichOK a.I a.qual a.body = true)
    (h : whichReferenceExec n a = .answer st) : WhichCorrect a st :=
  statusExec_correct a _ (fun x _ hx hv => status_verdict_eq a.I a.qual a.body hp.1 hp.2 hx hv) h

/-- The reference search never reports `unsupported`. -/
theorem runPolar_not_unsupported (I : Input) (q : Question) (b : Option Nat) (r : Reason) :
    (Reference.runPolar I q b).1 ≠ .unsupported r := by
  unfold Reference.runPolar
  dsimp only
  split
  · exact Reference.finishRun_not_unsupported _ _ _ r
  · exact Reference.finishRun_not_unsupported _ _ _ r

/-- The reference `which` route declines only at its state allowance. -/
theorem whichReference_declines_resource (n : Nat) (a : WhichAsk) {d : Decline}
    (h : whichReferenceExec n a = .decline d) : d.isSupplyOrResource = true :=
  statusExec_declines _ _ (fun _ r => runPolar_not_unsupported _ _ _ r) h

/-- **The reference `which` route**, an explicit fallback (removed by the strict policy). -/
def whichReferenceRoute (n : Nat) : Route WhichRoute WhichAsk WhichStatus WhichCorrect where
  id := .reference
  Pre := fun a => a.I.checkWF = true ∧ Inquiry.whichOK a.I a.qual a.body = true
  cls := fun a => a.I.checkWF && Inquiry.whichOK a.I a.qual a.body
  cls_sound := fun a h => by simpa [Bool.and_eq_true] using h
  exec := whichReferenceExec n
  agree := whichReference_agree n

def validateWhich (a : WhichAsk) : Option Decline :=
  if a.I.checkWF then
    if Inquiry.whichOK a.I a.qual a.body then none
    else some (.outOfScope "which question: qualification or body out of scope (one bound description v 0)")
  else some (.malformed "input not well formed (Cascade.Input.checkWF)")

/-! ## The setting -/

/-- What is documented of each `which` route. -/
def WhichRoute.info : WhichRoute → RouteInfo
  | .status =>
    { label := "which/status"
      question := "which: the exact status of every declared description"
      routeDecl := ``Cascade.Answer.whichStatusRoute
      agreement := ``Cascade.Answer.whichStatus_agree
      classTest := "well formed; which-scope check"
      procedure := "Cascade.Answer.statusList: the relevance closure per description (state allowance each)"
      declines := "state allowance only, naming the description and the allowance (whichStatus_declines_resource)" }
  | .reference =>
    { label := "which/reference"
      question := "which: every validated which question (reference fallback)"
      routeDecl := ``Cascade.Answer.whichReferenceRoute
      agreement := ``Cascade.Answer.whichReference_agree
      classTest := "well formed; which-scope check"
      procedure := "Inquiry.whichStatus: one reference search per description (state allowance each)"
      declines := "state allowance only, naming the description and the allowance (whichReference_declines_resource)"
      fallback := true }

/-- The label of a route, as printed in replies and tables. -/
def WhichRoute.label (r : WhichRoute) : String := (WhichRoute.info r).label

/-- **The `which` registry under a policy**: the status route, then the reference route if the policy
keeps the fallback. -/
def whichRoutes (p : SearchPolicy) : List (Route WhichRoute WhichAsk WhichStatus WhichCorrect) :=
  [whichStatusRoute p.states] ++ (if p.fallback then [whichReferenceRoute p.states] else [])

theorem whichRoutes_ids (p : SearchPolicy) :
    (whichRoutes p).map (·.id) = [.status] ++ (if p.fallback then [.reference] else []) := by
  rcases p with ⟨_, _, _, _ | _, _⟩ <;> rfl

/-- **The `which` setting**: the exact status of every declared description. -/
@[reducible] def Setting.which : Setting where
  name := "which"
  Q := WhichAsk
  A := WhichStatus
  Correct := WhichCorrect
  Id := WhichRoute
  routes := [.status, .reference]
  routes_complete := fun r => by cases r <;> decide
  info := WhichRoute.info
  Policy := SearchPolicy
  default := SearchPolicy.default
  validate := validateWhich
  registry := whichRoutes
  distinct := fun p => by
    rw [whichRoutes_ids]
    cases p.fallback <;> decide

theorem which_functional : Setting.which.Functional := whichCorrect_functional

/-- The strict policy registers no reference fallback among the `which` routes. -/
theorem which_strict_directed :
    (Setting.which.registry SearchPolicy.strict).all (fun rt => !(Setting.which.info rt.id).fallback) = true := by
  decide

/-- **The account of the `which` setting.** -/
def Setting.Account.which : Setting.which.Account where
  Class := Option (Bool × Bool)
  classes := [none, some (true, true), some (true, false), some (false, true), some (false, false)]
  complete := fun c => by
    rcases c with _ | ⟨f, u⟩
    · decide
    · cases f <;> cases u <;> decide
  classify := Setting.which.classifyValid fun a => (freeFamily a.I, a.qual matches .tt && uf a.body)
  label
    | none => "which: refused by validation"
    | some (f, u) => s!"which, {if f then "free" else "coupled"} family, {if u then "unary reference body" else "other body"}"
  claim
    | none => .invalid fun _ h => Setting.classifyValid_none h
    | some _ => .covers .status (fun p a h => by
      obtain ⟨hv, -⟩ := Setting.classifyValid_some h
      have hwf : a.I.checkWF = true := by
        by_contra hne; simp [validateWhich, hne] at hv
      have hw : Inquiry.whichOK a.I a.qual a.body = true := by
        by_contra hne; simp [validateWhich, hwf, hne] at hv
      exact ⟨hv, whichStatusRoute p.states, List.mem_append_left _ (List.mem_singleton_self _), rfl,
        by simp [whichStatusRoute, hwf, hw], fun d hd => whichStatus_declines_resource _ a hd⟩) none

end Cascade.Answer
