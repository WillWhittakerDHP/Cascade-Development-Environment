import Cascade.Answer.Polar
import Combined.Public
import Prep.Validate

/-!
# Cascade.Answer.Request — requests whose relation slots have supplied meanings

A request `r` over an input `I`, with a catalogue `S` of supplied link meanings, has the verdict
`Prep.rSemanticAnswer σ I r` for **every** slot interpretation `σ` that extends the catalogue
(`RequestCorrect`).  Every catalogue has such an interpretation (`canonicalσ_extends`), so the
relation is not vacuous and admits one answer per request (`requestCorrect_functional`).

**Validation** (`validateRequest`) refuses a malformed input and a request whose own vocabulary —
its skeleton and its slot arguments (`Prep.requestValid`) — is out of scope, before any route runs and
without consulting the catalogue.  It refuses only requests that preparation blocks
(`Prep.prepare_blocked_of_invalid`), so no request with a prepared meaning is refused by it.  After
validation, a blocked preparation concerns the supplied meanings alone
(`Prep.prepare_blocked_supply`), and every route reports it as a missing meaning
(`Decline.missingMeaning`) — never as a verdict, and in particular never as `underdetermined`.

| route | class test | procedure | agreement |
|---|---|---|---|
| `requestDirectRoute B` | the request has the direct shape (`Ops.shapeOf`) | `Combined.Public.publicT` with counted-work allowance `B`; outside its certified class it declines, naming the class test | `requestDirect_agree` (`Combined.Public.publicT_answered`) |
| `preparedClosureRoute n` | every request | `preparedClosureRun`: preparation, then the relevance closure `Inquiry.closureRun` on the prepared question, state allowance `n` for each of its two searches | `preparedClosure_agree` (`preparedClosureRun_sound`: `Inquiry.closureRun_sound` and `Prep.prepare_fidelity`) |
| `requestPreparedRoute n` | every request | `Combined.Public.generalT`: preparation, then the reference search with state allowance `n` | `requestPrepared_agree` (`Combined.Public.generalT_sound`) |

The prepared route is the setting's reference fallback; the strict policy omits it.  The prepared
closure declines only for a missing meaning or at its state allowance, on every request
(`preparedClosure_declines_supply`); with no allowance it always answers a request whose
preparation is ready (`preparedClosureRun_complete`).  An empty admissible family is the verdict
`noAdmissible`, and a presupposition that fails in some admissible interpretation makes
`inapplicable` a possible answer: both are answers, never refusals.

**The setting** is the value `Setting.request`: route identifiers `RequestRoute`, resource policy
`SearchPolicy` (the direct route reads the counted-work allowance, the other two the state allowance).
The class of the direct route is contained in the classes of the other two, which apply to every
request; `RequestCorrect` is functional, so the order changes which route answers and the cost, never the
answer.  The account (`Setting.Account.request`) has three classes — validation refusals, requests of the
direct shape, other requests — and every validated request is covered by `request/prepared-closure`.
-/

namespace Cascade.Answer
open Cascade

/-- The routes of the request setting. -/
inductive RequestRoute where
  /-- the admitted, counted direct route -/
  | direct
  /-- preparation, then the relevance closure of the prepared question -/
  | preparedClosure
  /-- preparation, then the reference search (fallback) -/
  | prepared
  deriving DecidableEq, Repr, Inhabited

structure RequestAsk where
  S : Prep.Catalogue
  I : Input
  r : Prep.Request

def RequestCorrect (a : RequestAsk) (v : Verdict) : Prop :=
  ∀ σ, Prep.ExtendsAt σ a.S a.I → v = Prep.rSemanticAnswer σ a.I a.r

/-- An extending slot interpretation of every catalogue. -/
def canonicalσ (S : Prep.Catalogue) : Prep.SlotInterp := fun n =>
  match Prep.lookup S n with
  | some s => s.Sem
  | none => fun _ _ _ => False

theorem canonicalσ_extends (S : Prep.Catalogue) (I : Input) : Prep.ExtendsAt (canonicalσ S) S I := by
  intro n s h W args
  simp [canonicalσ, h]

theorem requestCorrect_functional : ∀ a v w, RequestCorrect a v → RequestCorrect a w → v = w := by
  intro a v w h1 h2
  rw [h1 _ (canonicalσ_extends a.S a.I), h2 _ (canonicalσ_extends a.S a.I)]

/-! ## Validation -/

/-- **Validation of a request**: the input is well formed (decided by the polynomial
`Combined.Public.wfC`, equal to `Cascade.Input.checkWF`: `Combined.Public.wfC_val`), and the request's
own vocabulary is in scope.  The catalogue is not consulted. -/
def validateRequest (a : RequestAsk) : Option Decline :=
  if (Combined.Public.wfC a.I (Ops.tabC a.I.org).val).val then
    if (Prep.argNeeds a.I 0 a.r.presup ++ Prep.argNeeds a.I 0 a.r.body).isEmpty &&
        a.I.checkQ a.r.skeleton then none
    else some (.outOfScope "the request's own vocabulary (its skeleton or a slot argument) uses an unbound variable, an undeclared description, a blob out of range or a law call out of range")
  else some (.malformed "input not well formed (Cascade.Input.checkWF)")

/-- Validation passes exactly on valid requests (`Prep.requestValid`). -/
theorem validateRequest_eq_none_iff (a : RequestAsk) :
    validateRequest a = none ↔ Prep.requestValid a.I a.r = true := by
  unfold validateRequest Prep.requestValid
  rw [Combined.Public.wfC_val]
  cases a.I.checkWF <;> simp [and_assoc]

/-- **Validation refuses only requests that preparation blocks.** -/
theorem validateRequest_blocked {a : RequestAsk} {d : Decline} (h : validateRequest a = some d) :
    ∃ ns, Prep.prepare a.S a.I a.r = .blocked ns := by
  apply Prep.prepare_blocked_of_invalid
  cases hv : Prep.requestValid a.I a.r with
  | false => rfl
  | true => rw [(validateRequest_eq_none_iff a).mpr hv] at h; cases h

/-! ## The direct route -/

def requestDirectExec (B : Nat) (a : RequestAsk) : RouteOut Verdict :=
  match (Combined.Public.publicT a.S a.I a.r B).val with
  | .answered v _ _ => .answer v
  | .blocked ns => .decline (.missingMeaning s!"Prep.prepare blocked: {reprStr ns}")
  | .outsideDirect _ why _ => .decline (.outsideClass why)
  | .resourceRefused stage _ A _ => .decline (.resource stage A)

theorem requestDirect_agree (B : Nat) (a : RequestAsk) (v : Verdict) (_ : True)
    (h : requestDirectExec B a = .answer v) : RequestCorrect a v := by
  unfold requestDirectExec at h
  split at h
  · rename_i v' pl C hv
    simp only [RouteOut.answer.injEq] at h; subst h
    exact (Combined.Public.publicT_answered hv).1
  all_goals cases h

/-- **The direct request route** (counted-work allowance `B`). -/
def requestDirectRoute (B : Nat) : Route RequestRoute RequestAsk Verdict RequestCorrect where
  id := .direct
  Pre := fun _ => True
  cls := fun a => (Ops.shapeOf a.S a.r).isSome
  cls_sound := fun _ _ => trivial
  exec := requestDirectExec B
  agree := requestDirect_agree B

/-! ## Any request: preparation, then the relevance closure -/

/-- **Prepare, then the relevance closure.**  Preparation is decided by `Combined.Public.prepareW`
(equal to `Prep.prepare`, with the polynomial well-formedness check); the prepared question is
answered by `Inquiry.closureRun`. -/
def preparedClosureRun (S : Prep.Catalogue) (I : Input) (r : Prep.Request) (b : Option Nat) :
    Combined.Public.GenOut :=
  match Combined.Public.prepareW S I r with
  | .ready q => .general (Inquiry.closureRun I q b)
  | .blocked ns => .blocked ns

theorem preparedClosureRun_eq (S : Prep.Catalogue) (I : Input) (r : Prep.Request) (b : Option Nat) :
    preparedClosureRun S I r b = match Prep.prepare S I r with
      | .ready q => .general (Inquiry.closureRun I q b)
      | .blocked ns => .blocked ns := by
  unfold preparedClosureRun
  rw [Combined.Public.prepareW_eq]

/-- **Soundness.**  Every verdict is the request's semantic answer under every interpretation that
extends the catalogue. -/
theorem preparedClosureRun_sound {S : Prep.Catalogue} {I : Input} {r : Prep.Request}
    {b : Option Nat} {v : Verdict} (h : preparedClosureRun S I r b = .general (.verdict v))
    (σ : Prep.SlotInterp) (hσ : Prep.ExtendsAt σ S I) : v = Prep.rSemanticAnswer σ I r := by
  rw [preparedClosureRun_eq] at h
  split at h
  · rename_i q hq
    obtain ⟨hwf, -⟩ := Prep.prepare_ready_checks hq
    simp only [Combined.Public.GenOut.general.injEq] at h
    rw [Inquiry.closureRun_sound I q b (checkWF_acyclic hwf) h, Prep.prepare_fidelity hq σ hσ]
  · cases h

/-- **Completeness.**  With no allowance a ready preparation always yields the verdict. -/
theorem preparedClosureRun_complete {S : Prep.Catalogue} {I : Input} {r : Prep.Request}
    {q : Question} (hq : Prep.prepare S I r = .ready q) (σ : Prep.SlotInterp)
    (hσ : Prep.ExtendsAt σ S I) :
    preparedClosureRun S I r none = .general (.verdict (Prep.rSemanticAnswer σ I r)) := by
  obtain ⟨hwf, -⟩ := Prep.prepare_ready_checks hq
  rw [preparedClosureRun_eq, hq]
  simp only [Combined.Public.GenOut.general.injEq]
  rw [Inquiry.closureRun_complete I q (checkWF_acyclic hwf), Prep.prepare_fidelity hq σ hσ]

/-- **Allowance.**  On a ready preparation the outcome is the verdict or `exhausted`. -/
theorem preparedClosureRun_cases {S : Prep.Catalogue} {I : Input} {r : Prep.Request}
    {q : Question} (hq : Prep.prepare S I r = .ready q) (σ : Prep.SlotInterp)
    (hσ : Prep.ExtendsAt σ S I) (b : Option Nat) :
    preparedClosureRun S I r b = .general (.verdict (Prep.rSemanticAnswer σ I r)) ∨
      ∃ k i, preparedClosureRun S I r b = .general (.exhausted k i) := by
  obtain ⟨hwf, -⟩ := Prep.prepare_ready_checks hq
  rw [preparedClosureRun_eq, hq]
  dsimp only
  rcases Inquiry.closureRun_cases I q (checkWF_acyclic hwf) b with e | ⟨k, i, e⟩
  · left; rw [e, Prep.prepare_fidelity hq σ hσ]
  · right; exact ⟨k, i, by rw [e]⟩

/-- **A blocked preparation stays blocked**, with preparation's needs: a missing meaning is never
turned into a verdict. -/
theorem preparedClosureRun_blocked (S : Prep.Catalogue) (I : Input) (r : Prep.Request)
    (b : Option Nat) (ns : List Prep.PNeed) :
    preparedClosureRun S I r b = .blocked ns ↔ Prep.prepare S I r = .blocked ns := by
  rw [preparedClosureRun_eq]
  split <;> rename_i h <;> simp [h]

def preparedClosureExec (n : Nat) (a : RequestAsk) : RouteOut Verdict :=
  match preparedClosureRun a.S a.I a.r (some n) with
  | .general o => ofOutcome "closure search on the prepared question (answer block or separated guard)" o
  | .blocked ns => .decline (.missingMeaning s!"Prep.prepare blocked: {reprStr ns}")

theorem preparedClosure_agree (n : Nat) (a : RequestAsk) (v : Verdict) (_ : True)
    (h : preparedClosureExec n a = .answer v) : RequestCorrect a v := by
  unfold preparedClosureExec at h
  split at h
  · rename_i o ho
    rw [ofOutcome_answer h] at ho
    exact fun σ hσ => preparedClosureRun_sound ho σ hσ
  · cases h

/-- **The prepared closure declines only for a missing meaning or at its allowance**, on every
request. -/
theorem preparedClosure_declines_supply (n : Nat) (a : RequestAsk) {d : Decline}
    (h : preparedClosureExec n a = .decline d) : d.isSupplyOrResource = true := by
  unfold preparedClosureExec at h
  split at h
  · rename_i o ho
    rw [preparedClosureRun_eq] at ho
    split at ho
    · rename_i q hq
      obtain ⟨hwf, -⟩ := Prep.prepare_ready_checks hq
      simp only [Combined.Public.GenOut.general.injEq] at ho
      rcases Inquiry.closureRun_cases a.I q (checkWF_acyclic hwf) (some n) with e | ⟨k, i, e⟩ <;>
        rw [← ho, e] at h <;> simp only [ofOutcome, RouteOut.decline.injEq, reduceCtorEq] at h
      subst h; rfl
    · cases ho
  · simp only [RouteOut.decline.injEq] at h; subst h; rfl

/-- **The prepared-closure request route** (state allowance `n` for each of its two searches). -/
def preparedClosureRoute (n : Nat) : Route RequestRoute RequestAsk Verdict RequestCorrect where
  id := .preparedClosure
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := preparedClosureExec n
  agree := preparedClosure_agree n

/-! ## The reference fallback -/

def requestPreparedExec (n : Nat) (a : RequestAsk) : RouteOut Verdict :=
  match Combined.Public.generalT a.S a.I a.r (some n) with
  | .general o => ofOutcome "reference search on the prepared question" o
  | .blocked ns => .decline (.missingMeaning s!"Prep.prepare blocked: {reprStr ns}")

theorem requestPrepared_agree (n : Nat) (a : RequestAsk) (v : Verdict) (_ : True)
    (h : requestPreparedExec n a = .answer v) : RequestCorrect a v := by
  unfold requestPreparedExec at h
  split at h
  · rename_i o ho
    rw [ofOutcome_answer h] at ho
    exact fun σ hσ => Combined.Public.generalT_sound ho σ hσ
  · cases h

/-- **The prepared request route** (state allowance `n`; the setting's reference fallback). -/
def requestPreparedRoute (n : Nat) : Route RequestRoute RequestAsk Verdict RequestCorrect where
  id := .prepared
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := requestPreparedExec n
  agree := requestPrepared_agree n

/-! ## The setting -/

/-- What is documented of each request route. -/
def RequestRoute.info : RequestRoute → RouteInfo
  | .direct =>
    { label := "request/direct"
      question := "request with supplied link meanings, of the direct shape"
      routeDecl := ``Cascade.Answer.requestDirectRoute
      agreement := ``Cascade.Answer.requestDirect_agree
      classTest := "direct shape (Ops.shapeOf)"
      procedure := "Combined.Public.publicT with the counted-work allowance"
      declines := "missing meaning (blocked), outside its certified class, or the work allowance" }
  | .preparedClosure =>
    { label := "request/prepared-closure"
      question := "request with supplied link meanings, any shape"
      routeDecl := ``Cascade.Answer.preparedClosureRoute
      agreement := ``Cascade.Answer.preparedClosure_agree
      classTest := "every request"
      procedure := "Cascade.Answer.preparedClosureRun: preparation (Combined.Public.prepareW), then Inquiry.closureRun on the prepared question; state allowance for each of its two searches"
      declines := "missing or defective supplied meaning (blocked), or the state allowance (preparedClosure_declines_supply)" }
  | .prepared =>
    { label := "request/prepared"
      question := "request with supplied link meanings, any shape (reference fallback)"
      routeDecl := ``Cascade.Answer.requestPreparedRoute
      agreement := ``Cascade.Answer.requestPrepared_agree
      classTest := "every request"
      procedure := "Combined.Public.generalT: preparation, then the reference search (state allowance)"
      declines := "missing meaning (blocked) or the state allowance"
      fallback := true }

/-- The label of a route, as printed in replies and tables. -/
def RequestRoute.label (r : RequestRoute) : String := (RequestRoute.info r).label

/-- **The request registry under a policy**: the direct route, the prepared closure, then the
prepared reference route if the policy keeps the fallback. -/
def requestRoutes (p : SearchPolicy) : List (Route RequestRoute RequestAsk Verdict RequestCorrect) :=
  [requestDirectRoute p.work, preparedClosureRoute p.states] ++
    (if p.fallback then [requestPreparedRoute p.states] else [])

theorem requestRoutes_ids (p : SearchPolicy) :
    (requestRoutes p).map (·.id) = [.direct, .preparedClosure] ++ (if p.fallback then [.prepared] else []) := by
  rcases p with ⟨_, _, _, _ | _, _⟩ <;> rfl

/-- **The request setting**: requests whose relation slots have supplied meanings. -/
@[reducible] def Setting.request : Setting where
  name := "request"
  Q := RequestAsk
  A := Verdict
  Correct := RequestCorrect
  Id := RequestRoute
  routes := [.direct, .preparedClosure, .prepared]
  routes_complete := fun r => by cases r <;> decide
  info := RequestRoute.info
  Policy := SearchPolicy
  default := SearchPolicy.default
  validate := validateRequest
  registry := requestRoutes
  distinct := fun p => by
    rw [requestRoutes_ids]
    cases p.fallback <;> decide

theorem request_functional : Setting.request.Functional := requestCorrect_functional

/-- The strict policy registers no reference fallback among the request routes. -/
theorem request_strict_directed :
    (Setting.request.registry SearchPolicy.strict).all (fun rt => !(Setting.request.info rt.id).fallback) = true := by
  decide

/-- **The account of the request setting.** -/
def Setting.Account.request : Setting.request.Account where
  Class := Option Bool
  classes := [none, some true, some false]
  complete := fun c => by rcases c with _ | _ | _ <;> decide
  classify := Setting.request.classifyValid fun a => (Ops.shapeOf a.S a.r).isSome
  label
    | none => "request: refused by validation"
    | some d => s!"request: {if d then "direct shape" else "other shape"}"
  claim
    | none => .invalid fun _ h => Setting.classifyValid_none h
    | some _ => .covers .preparedClosure (fun p a h =>
      ⟨(Setting.classifyValid_some h).1, preparedClosureRoute p.states,
        List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), rfl, rfl,
        fun d hd => preparedClosure_declines_supply _ a hd⟩) none

end Cascade.Answer
