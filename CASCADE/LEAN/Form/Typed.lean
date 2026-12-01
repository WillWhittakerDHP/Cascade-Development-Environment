import Form.Types

/-!
# Form.Typed — type hypotheses over partially known bearers: specialization, role evidence,
classification assessment, conformance, the four explanations, and generalization

Type interpretations (`Interp`, holding every `TypeSpec`) and classification facts (`ClassFact`)
are **supplied** data; no equipment taxonomy or norm is asserted.

## Three things kept apart (`Account`)

* `obs` — the **observation presentation**: observed bearers, containment, scope and evidence;
* `hyps` — **classification hypotheses** (`Hyp`): bearer `c` is proposed to be of the interpreted
  type named `t`, with the type's role slots bound to referent names.  A hypothesis carries **no
  type content of its own**: roles, criteria and requirements are read from the supplied
  interpretation, so a hypothesis cannot weaken the criteria that would refute it;
* `cls` — **classification evidence** (`ClassFact`), e.g. a nameplate.

## Checked operations

* The **type-specific view** (`Hyp.viewC`) exposes unobserved role referents as open parts of the
  bearer with unsettled existence — only when the bearer's interior is open (`exposeC`).  For a
  point or a closed whole it is refused: adding a member would be an interior revision, not an
  unfolding.  When it exists, the view adds no observation (`viewC_fieldA`).
* **Role adoption** (`Pres.adopt`) brings the role referent into the observations either as an
  **observed part** of the bearer (`inside = true`: the containment is supplied as observation;
  checked exposure) or as a **fresh top-level referent** (`inside = false`: containment is not
  claimed; `introduce`, a pure unfolding `fieldA_introduce_eq`).  The type's mereology is never
  imported silently; it does not survive withdrawal unless it was itself observed.
* **Classification assessment** (`assessType`) checks well-formedness and consistency of the
  observations first (`emptyFamily`), evaluates classification criteria three-valuedly (a
  criterion that cannot be evaluated is `unassessed`, never "not failed"), and never reads the
  account's hypotheses (`assessType_hyps`).
* **Misclassification** is `viable` only with a witness: a supplied competing hypothesis — another
  interpreted type that the interpretation declares **incompatible** (`Interp.excl`), not a
  generalization either way — of which the bearer may be an instance (`clsPossible`: its
  classification criteria jointly possible, its evidence not refuting it; conformance to its
  requirements is not required) (`explMisclassified_viable`; `excluded` is
  `explMisclassified_excluded`).  A possible alternative classification without a declared
  incompatibility is reported as such (`msgAltOnly`), not as misclassification.

## Joint witnesses, propagated statuses and bearer admission

* **Typed nonconformance needs one type-consistent witness** (`explNonconforming_viable`): a single
  completion of the view in which the type's necessary classification criteria all hold **and**
  the selected conformance requirement fails, under classification evidence that does not refute
  the type (`supported` or `unresolved`).  It is decided by `Pres.viabNoGiven`; a combination the
  extremal completions cannot decide is `unassessed`, never `viable`.  The positive counterpart
  (`explUnobserved`) likewise asks, under the same classification gate, for one completion in which
  the criteria and the requirement hold together (exact, `viabJoint`; a role referent of unsettled
  existence may be realized by that witness, whereas nonconformance requires settled endpoints).  The
  marginal question — whether the requirement alone may fail — is the separate procedure
  `reqMayFail` / `Pres.viabNo`, at its own scope.
* **Classification statuses are propagated** by every explanation that is about the hypothesized
  type (`explNonconforming_inconsistent`, `explNonconforming_unassessed`,
  `explUnobserved_inconsistent`): inconsistent or unassessed classification never becomes a viable
  explanation, and a refuted type makes conformance explanations inapplicable.  Contradictory
  evidence about a variant — both ways, or positive evidence against criteria that cannot hold — is
  `unassessed`, not `ruledOut` or `excluded`.  An interpretation that declares a supplied pair both
  incompatible and a generalization is reported (`msgContradictoryInterp`), not silently dropped.
* **Bearer admission** (independent of exposing roles): a hypothesis about an undeclared bearer may
  be recorded in an account (`specialize` does not check), but it receives **no view, adoption or
  verdict**: `viewC` and `adopt` refuse it, and `assessType`, `assessConf`, `reqMayFail`,
  `clsPossible`, `explConformingAlt`, `explUnobserved`, `explNonconforming` report it `inapplicable`
  (`viewC_bearer`, `assessType_bearer`).  **Existence policy:** a classification verdict presupposes
  the bearer, so a declared bearer whose existence is unsettled is `unassessed` until existence
  evidence is supplied.  A declared **point** may be typed when no undeclared role referent must be
  exposed: an open interior is required only for exposure.
* Generalization checks (`Interp.genB`) are **direct** declarations only; no transitive closure of
  the supplied generalizations is constructed in this layer (the joint family of `Form.Joint`
  uses the closure, `JInput.genStar`).

## The progression (exercised in `Form.TypedDemo`)

specialize → view (role unsettled; its requirement `unassessed`) → role evidence → role question
admissible → requirement assessed (violating instance stays represented) → classification assessed →
explanations → classification evidence → replace / withdraw / generalize (observations survive).
-/

namespace Form

/-- What a requirement endpoint names: the bearer, one of the type's role slots, or an external
declared referent. -/
inductive Term where
  | bearer
  | role (slot : Nat)
  | ext (x : Nat)
  deriving Repr, DecidableEq

/-- A role-level requirement (a bounded route question over terms). -/
structure RReq where
  label : String
  src : List Term
  dst : List Term
  bound : Nat
  deriving Repr, DecidableEq

/-- A supplied structural type interpretation.  `criteria` are classification-defining structural
features (necessary for membership under the supplied interpretation); `reqs` are conformance
requirements on an instance.  Optional or typical structure is neither. -/
structure TypeSpec where
  name : String
  slots : List Nat
  criteria : List RReq
  reqs : List RReq
  deriving Repr

/-- Supplied classification evidence: bearer `bearer` is (`holds`) or is not of type `type`. -/
structure ClassFact where
  bearer : Nat
  type : String
  holds : Bool
  deriving Repr, DecidableEq

/-- The supplied interpretation of the type vocabulary. -/
structure Interp where
  specs : List TypeSpec
  /-- pairs of mutually exclusive types -/
  exclusive : List (String × String)
  /-- `(sub, super, slot map sub ↦ super)`: `super` is a supplied generalization of `sub` -/
  generalizes : List (String × String × List (Nat × Nat))
  deriving Repr

def Interp.spec (I : Interp) (t : String) : Option TypeSpec := I.specs.find? (fun T => T.name == t)

def Interp.excl (I : Interp) (a b : String) : Bool :=
  I.exclusive.any (fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a))

/-- `super` generalizes `sub` in the interpretation (directly). -/
def Interp.genB (I : Interp) (sub super : String) : Bool :=
  I.generalizes.any (fun g => g.1 == sub && g.2.1 == super)

def Interp.genMap (I : Interp) (sub super : String) : Option (List (Nat × Nat)) :=
  (I.generalizes.find? (fun g => g.1 == sub && g.2.1 == super)).map (fun g => g.2.2)

/-- A classification hypothesis: bearer, interpreted type name, role-slot bindings. -/
structure Hyp where
  bearer : Nat
  type : String
  /-- role slot ↦ referent name -/
  bind : List (Nat × Nat)
  deriving Repr, DecidableEq

/-- A candidate account: observations, hypotheses and classification evidence, kept apart. -/
structure Account where
  obs : Pres
  hyps : List Hyp
  cls : List ClassFact

namespace Hyp
variable (h : Hyp)

def refOf (s : Nat) : Option Nat := (h.bind.find? (fun q => q.1 == s)).map Prod.snd

/-- The referent a term names under this hypothesis. -/
def inst : Term → Option Nat
  | .bearer => some h.bearer
  | .role s => h.refOf s
  | .ext x => some x

def instList (ts : List Term) : Option (List Nat) := ts.mapM h.inst

/-- Instantiate a role-level requirement (fails if a slot is unbound). -/
def instReq (r : RReq) : Option Req :=
  match h.instList r.src, h.instList r.dst with
  | some s, some d => some ⟨r.label, s, d, r.bound⟩
  | _, _ => none

/-- The referents bound to the interpreted type's role slots. -/
def roleRefs (I : Interp) : List Nat :=
  match I.spec h.type with
  | none => []
  | some T => T.slots.filterMap h.refOf

/-- Role referents not yet declared in `P`. -/
def newRoles (I : Interp) (P : Pres) : List Nat :=
  ((h.roleRefs I).filter (fun x => !decide (x ∈ P.refs))).dedup

/-- **The checked type-specific view**: unobserved role referents exposed as open parts of the
bearer, existence unsettled.  Refused (`none`) when the type is not in the interpretation, when
the bearer is not a declared referent (bearer admission, checked whether or not roles are exposed),
and, when some role referent is not yet declared, unless the bearer is declared with an open
interior (`exposeC`).  A role referent already declared is not re-exposed; a declared point with no
undeclared role referent has the observations themselves as its view.  Computed, never stored. -/
def viewC (I : Interp) (P : Pres) : Option Pres :=
  if (I.spec h.type).isNone then none else
  if !decide (h.bearer ∈ P.refs) then none else
  let nr := h.newRoles I P
  if nr.isEmpty then some P else P.exposeC h.bearer nr true false

end Hyp

/-- **A view adds no observation**: every observation question (over referents of `P`) has the
same answer field in the view. -/
theorem viewC_fieldA {I : Interp} {P V : Pres} {h : Hyp} (hv : h.viewC I P = some V)
    {S U : List Nat} (hS : ∀ x ∈ S, x ∈ P.refs) (hU : ∀ y ∈ U, y ∈ P.refs) (ℓ : Nat) :
    V.fieldA S U ℓ = P.fieldA S U ℓ := by
  unfold Hyp.viewC at hv
  split at hv
  · cases hv
  · split at hv
    · cases hv
    · simp only at hv
      split at hv
      · simp only [Option.some.injEq] at hv; subst hv; rfl
      · exact Pres.exposeC_fieldA hv hS hU ℓ

/-- **Bearer admission**: a view exists only for a declared bearer. -/
theorem viewC_bearer {I : Interp} {P V : Pres} {h : Hyp} (hv : h.viewC I P = some V) :
    h.bearer ∈ P.refs := by
  unfold Hyp.viewC at hv
  split at hv
  · cases hv
  · split at hv
    · cases hv
    · rename_i hb; simpa using hb

/-- Why a view-based assessment is not made. -/
def msgNoView : String :=
  "no view: the type is not in the supplied interpretation, the bearer is not a declared referent, \
  or a role referent must be exposed and the bearer is not declared with an open interior \
  (exposing it would be an interior revision)"

/-- A hypothesis about an undeclared bearer is not admitted. -/
def msgUndeclaredBearer : String :=
  "the bearer is not a declared referent of the observations: a hypothesis about it is not admitted"

/-- Existence policy: a classification verdict presupposes the bearer. -/
def msgUnsettledBearer : String :=
  "the bearer's existence is unsettled: a classification verdict presupposes the bearer \
  (supply existence evidence: establish / normalize)"

def msgClsInconsistent : String :=
  "the classification evidence is inconsistent under the interpretation"

def msgNotReq : String :=
  "the requirement is not a conformance requirement of the hypothesised type"

namespace Account
variable (A : Account)

/-- Generic → typed: introduce a classification hypothesis. -/
def specialize (h : Hyp) : Account := { A with hyps := A.hyps ++ [h] }

/-- Withdraw hypothesis `i` (typed → generic); refused for an index that names no hypothesis. -/
def withdraw (i : Nat) : Option Account :=
  if i < A.hyps.length then some { A with hyps := A.hyps.eraseIdx i } else none

/-- Replace hypothesis `i` by a competing one; refused for an index that names no hypothesis. -/
def replace (i : Nat) (h : Hyp) : Option Account :=
  if i < A.hyps.length then some { A with hyps := A.hyps.set i h } else none

/-- Add classification evidence. -/
def addFact (f : ClassFact) : Account := { A with cls := A.cls ++ [f] }

theorem specialize_obs (h : Hyp) : (A.specialize h).obs = A.obs := rfl

theorem withdraw_obs {i : Nat} {A' : Account} (hw : A.withdraw i = some A') :
    A'.obs = A.obs ∧ A'.cls = A.cls := by
  unfold withdraw at hw; split at hw
  · simp only [Option.some.injEq] at hw; subst hw; exact ⟨rfl, rfl⟩
  · cases hw

theorem replace_obs {i : Nat} {h : Hyp} {A' : Account} (hr : A.replace i h = some A') :
    A'.obs = A.obs ∧ A'.cls = A.cls := by
  unfold replace at hr; split at hr
  · simp only [Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl⟩
  · cases hr

end Account

/-! ## Role evidence -/

/-- A piece of evidence about the observed situation. -/
inductive Ev where
  | present (e : Edge)
  | absent (e : Edge)
  | exists_ (x : Nat)
  deriving Repr, DecidableEq

def Pres.applyEv (P : Pres) : Ev → Pres
  | .present e => P.observePresent e
  | .absent e => P.observeAbsent e
  | .exists_ x => P.establish x

/-- **Adopt** the referent of role slot `s` into the observations: unchanged if already declared;
otherwise as an observed part of the bearer (`inside`, checked exposure) or as a fresh top-level
referent (containment not claimed).  Refused (`none`) when the bearer is not a declared referent
(bearer admission), when the slot is unbound, or when the check fails. -/
def Pres.adopt (P : Pres) (h : Hyp) (s : Nat) (inside : Bool) : Option Pres :=
  if !decide (h.bearer ∈ P.refs) then none else
  match h.refOf s with
  | none => none
  | some x =>
    if x ∈ P.refs then some P
    else if inside then P.exposeC h.bearer [x] true false
    else if P.introB x then some (P.introduce x) else none

/-- **Adoption is a pure unfolding** of the observations. -/
theorem adopt_fieldA {P Q : Pres} {h : Hyp} {s : Nat} {inside : Bool} (ha : P.adopt h s inside = some Q)
    {S U : List Nat} (hS : ∀ y ∈ S, y ∈ P.refs) (hU : ∀ y ∈ U, y ∈ P.refs) (ℓ : Nat) :
    Q.fieldA S U ℓ = P.fieldA S U ℓ := by
  unfold Pres.adopt at ha
  split at ha
  · cases ha
  split at ha
  · cases ha
  · split at ha
    · simp only [Option.some.injEq] at ha; subst ha; rfl
    · split at ha
      · exact Pres.exposeC_fieldA ha hS hU ℓ
      · split at ha
        · rename_i hb; simp only [Option.some.injEq] at ha; subst ha
          exact Pres.fieldA_introduce_eq hb hS hU ℓ
        · cases ha

/-- Adopt the role referent, apply the supplied evidence, record entailed existence.  The role
*label* stays with the hypothesis. -/
def Pres.observeRole (P : Pres) (h : Hyp) (s : Nat) (inside : Bool) (evs : List Ev) : Option Pres :=
  (P.adopt h s inside).map (fun Q => (evs.foldl Pres.applyEv Q).normalize)

def Account.observeRole (A : Account) (i s : Nat) (inside : Bool) (evs : List Ev) : Option Account :=
  match A.hyps[i]? with
  | none => none
  | some h => (A.obs.observeRole h s inside evs).map (fun P => { A with obs := P })

/-- Each evidence step is a restriction of the completion family. -/
theorem applyEv_sub {P : Pres} (ev : Ev) {G : Comp} (hx : ∀ x, ev = .exists_ x → x ∈ P.refs)
    (hG : (P.applyEv ev).Completes G) : P.Completes G := by
  cases ev with
  | present e => exact Pres.observePresent_sub hG
  | absent e => exact Pres.observeAbsent_sub hG
  | exists_ x => exact ((Pres.establish_iff (hx x rfl)).1 hG).1

/-! ## Classification assessment: an explicit evidence policy

`assessType` is a **specified decision policy** over two kinds of supplied input: classification
facts (`ClassFact`) and the evaluated status of the type's **necessary** classification criteria.
It is **not** the evaluation of a completion-level type-membership predicate: no predicate in this
development says that a bearer *is* of a type in a completion, and supplied classification facts do
not restrict `Pres.Completes`.  Facts are read as **conclusive**: there is no reliability model and
no weighing of testimony (contrast the core's three report policies, `Cascade.Policy`).

**Admission checks**, in order: the type is in the interpretation (else `inapplicable`); the
observations are well declared (else `unassessed`); the bearer is declared (else `inapplicable`);
the observations admit a completion (else `emptyFamily`); the bearer's existence is settled (else
`unassessed`).

**Decision table** (`clsPolicy`).  `sup`: some fact supports the type; `ref`: some fact refutes it (a
negative fact for it, or a positive fact for a type the interpretation declares incompatible).
The criterion status is `critAll`'s, where **not failed** covers satisfied *and* unresolved
criteria, and **unassessed** means some criterion could not be evaluated (none failed).

| criteria | `sup` | `ref` | status |
|---|---|---|---|
| fails | yes | any | `inconsistent` |
| fails | no | any | `refuted failedCriterion` |
| unassessed | yes | yes | `inconsistent` |
| unassessed | no | yes | `refuted facts` |
| unassessed | any | no | `unassessed` (the criterion's reason) |
| not failed | yes | yes | `inconsistent` |
| not failed | no | yes | `refuted facts` |
| not failed | yes | no | `supported` |
| not failed | no | no | `unresolved` |

The same policy is stated rule by rule, without reference to the evaluator, as the relation
`ClsPolicy`, and the table is proved to be exactly that relation (`clsPolicy_iff`); the assessment
after admission is the table (`assessType_policy`).  **Necessary criteria are not sufficient
conditions for membership**: `supported` can coexist with a completion in which a necessary
criterion fails, and all criteria can hold while a negative fact refutes the type
(`Form.ContractChecks`).  The contract theorems characterize the policy's *inputs*; they do not
assert that the bearer is, or is not, of the type. -/

/-- The status of a classification hypothesis under the classification evidence policy. -/
inductive TStatus where
  /-- supplied facts support the type, none refutes it, and no necessary criterion has failed -/
  | supported
  /-- refuted under the policy, on the recorded basis -/
  | refuted (basis : ClsBasis)
  /-- no fact either way, and no necessary criterion has failed -/
  | unresolved
  | inapplicable (why : String)
  /-- the supplied evidence conflicts under the policy -/
  | inconsistent
  | emptyFamily
  | unassessed (why : String)
  deriving Repr, DecidableEq

/-- Classification facts supporting `h`. -/
def supportsB (cls : List ClassFact) (h : Hyp) : Bool :=
  cls.any (fun f => f.bearer == h.bearer && f.type == h.type && f.holds)

/-- Classification facts refuting `h` under the interpretation (a negative fact, or a positive
fact for an exclusive type). -/
def refutesB (I : Interp) (cls : List ClassFact) (h : Hyp) : Bool :=
  cls.any (fun f => f.bearer == h.bearer &&
    ((f.type == h.type && !f.holds) || (f.holds && I.excl f.type h.type)))

/-- Three-valued status of the classification criteria. -/
inductive CStatus where
  | fails
  | notFailed
  | unassessed (why : String)
  deriving Repr, DecidableEq

/-- One criterion, three-valued: an established mismatch fails; satisfied or unresolved has not
failed; anything not evaluated is `unassessed` (never "not failed"). -/
def critOne (I : Interp) (P : Pres) (h : Hyp) (fuel budget : Nat) (r : RReq) : CStatus :=
  match h.instReq r with
  | none => .unassessed "a role slot of a criterion is unbound"
  | some q => match h.viewC I P with
    | none => .unassessed msgNoView
    | some V => match V.assessReq fuel budget q with
      | .mismatch => .fails
      | .satisfied => .notFailed
      | .unresolved => .notFailed
      | .refused => .unassessed "node budget exhausted while assessing a criterion"
      | .unassessed why => .unassessed why
      | .inapplicable why => .unassessed why
      | .malformed => .unassessed "malformed view"
      | .inconsistent => .unassessed "inconsistent view"

def critAll (I : Interp) (P : Pres) (h : Hyp) (fuel budget : Nat) (rs : List RReq) : CStatus :=
  let cs := rs.map (critOne I P h fuel budget)
  if cs.any (· == .fails) then .fails
  else match cs.find? (fun c => c != .notFailed) with
    | some c => c
    | none => .notFailed

/-- **A failed criterion fails in every completion of the view**: the
criterion's instantiated requirement is an established mismatch — the view's family is nonempty
and no completion of it meets the criterion. -/
theorem critOne_fails {I : Interp} {P : Pres} {h : Hyp} {fuel budget : Nat} {r : RReq}
    (hc : critOne I P h fuel budget r = .fails) :
    ∃ q V, h.instReq r = some q ∧ h.viewC I P = some V ∧
      (∃ G, V.Completes G) ∧ ∀ G, V.Completes G → ¬ V.Ans G q.src q.dst q.bound := by
  unfold critOne at hc
  split at hc; · cases hc
  rename_i q hq
  split at hc; · cases hc
  rename_i V hV
  split at hc
  · rename_i hm; exact ⟨q, V, hq, hV, Pres.assess_mismatch_represented hm⟩
  all_goals cases hc

/-- `critAll` fails only through a failed criterion of the list. -/
theorem critAll_fails {I : Interp} {P : Pres} {h : Hyp} {fuel budget : Nat} {rs : List RReq}
    (hc : critAll I P h fuel budget rs = .fails) : ∃ r ∈ rs, critOne I P h fuel budget r = .fails := by
  unfold critAll at hc
  simp only at hc
  split at hc
  · rename_i hany
    simp only [List.any_eq_true, List.mem_map, beq_iff_eq] at hany
    obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := hany
    exact ⟨r, hr, e⟩
  · rename_i hany
    split at hc
    · rename_i c hfind
      subst hc
      exfalso; apply hany
      rw [List.any_eq_true]
      exact ⟨_, List.mem_of_find?_eq_some hfind, by simp⟩
    · cases hc

/-- **The classification policy, as a decision table** (see the section header).  Inputs: whether
supplied facts support the type (`sup`), whether supplied facts refute it (`ref`), and the
three-valued status of its necessary criteria. -/
def clsPolicy (sup ref : Bool) : CStatus → TStatus
  | .fails => if sup then .inconsistent else .refuted .failedCriterion
  | .unassessed why => if ref then (if sup then .inconsistent else .refuted .facts) else .unassessed why
  | .notFailed =>
    if sup && ref then .inconsistent
    else if ref then .refuted .facts
    else if sup then .supported
    else .unresolved

/-- **The classification policy, stated declaratively**: one rule per
case, intelligible without `assessType` or `clsPolicy`.  `ClsPolicy sup ref c s` says that, with
support present iff `sup`, refutation present iff `ref` and criterion status `c`, the policy
assigns status `s`. -/
inductive ClsPolicy : Bool → Bool → CStatus → TStatus → Prop where
  /-- positive evidence for a type one of whose necessary criteria fails is inconsistent -/
  | failSupported (ref : Bool) : ClsPolicy true ref .fails .inconsistent
  /-- a failed necessary criterion refutes the type when no fact supports it -/
  | failRefutes (ref : Bool) : ClsPolicy false ref .fails (.refuted .failedCriterion)
  /-- with a criterion unassessed, supporting and refuting facts together are inconsistent -/
  | openConflict (why : String) : ClsPolicy true true (.unassessed why) .inconsistent
  /-- with a criterion unassessed, a refuting fact without support refutes the type -/
  | openRefuted (why : String) : ClsPolicy false true (.unassessed why) (.refuted .facts)
  /-- with a criterion unassessed and no refuting fact, the status is unassessed, for the
  criterion's reason (support alone does not override an unevaluated necessary criterion) -/
  | openUnassessed (sup : Bool) (why : String) :
      ClsPolicy sup false (.unassessed why) (.unassessed why)
  /-- no criterion failed: supporting and refuting facts together are inconsistent -/
  | conflict : ClsPolicy true true .notFailed .inconsistent
  /-- no criterion failed: a refuting fact without support refutes the type -/
  | refutedByFacts : ClsPolicy false true .notFailed (.refuted .facts)
  /-- no criterion failed: a supporting fact without refutation supports the type -/
  | supportedByFacts : ClsPolicy true false .notFailed .supported
  /-- no criterion failed and no fact either way: unresolved -/
  | noFacts : ClsPolicy false false .notFailed .unresolved

/-- **The table is exactly the declarative policy.** -/
theorem clsPolicy_iff (sup ref : Bool) (c : CStatus) (s : TStatus) :
    ClsPolicy sup ref c s ↔ clsPolicy sup ref c = s := by
  constructor
  · intro h; cases h <;> simp [clsPolicy]
  · intro h; subst h
    cases c <;> cases sup <;> cases ref <;> simp only [clsPolicy, Bool.and_self, Bool.and_false,
      Bool.and_true, Bool.false_and, if_true, if_false, Bool.false_eq_true] <;> constructor

/-- The policy is functional: one status per input. -/
theorem ClsPolicy.unique {sup ref : Bool} {c : CStatus} {s s' : TStatus}
    (h : ClsPolicy sup ref c s) (h' : ClsPolicy sup ref c s') : s = s' := by
  rw [clsPolicy_iff] at h h'; rw [← h, ← h']

theorem clsPolicy_supported {sup ref : Bool} {c : CStatus} :
    clsPolicy sup ref c = .supported ↔ sup = true ∧ ref = false ∧ c = .notFailed := by
  cases c <;> cases sup <;> cases ref <;> simp [clsPolicy]

theorem clsPolicy_unresolved {sup ref : Bool} {c : CStatus} :
    clsPolicy sup ref c = .unresolved ↔ sup = false ∧ ref = false ∧ c = .notFailed := by
  cases c <;> cases sup <;> cases ref <;> simp [clsPolicy]

theorem clsPolicy_refuted {sup ref : Bool} {c : CStatus} {b : ClsBasis} :
    clsPolicy sup ref c = .refuted b ↔
      sup = false ∧ ((b = .facts ∧ ref = true ∧ c ≠ .fails) ∨ (b = .failedCriterion ∧ c = .fails)) := by
  cases c <;> cases sup <;> cases ref <;> cases b <;> simp [clsPolicy]

theorem clsPolicy_inconsistent {sup ref : Bool} {c : CStatus} :
    clsPolicy sup ref c = .inconsistent ↔ sup = true ∧ (c = .fails ∨ ref = true) := by
  cases c <;> cases sup <;> cases ref <;> simp [clsPolicy]

theorem clsPolicy_unassessed {sup ref : Bool} {c : CStatus} {why : String} :
    clsPolicy sup ref c = .unassessed why ↔ ref = false ∧ c = .unassessed why := by
  cases c <;> cases sup <;> cases ref <;> simp [clsPolicy, eq_comm]

/-- **Is the type warranted for the bearer, under the classification evidence policy?**  Reads the
interpretation (including the type's necessary criteria), the classification evidence and the
observations — never the account's hypotheses.  After the admission checks (section header) the
result is the decision table `clsPolicy` (`assessType_policy`).  Bearer admission: an undeclared
bearer is `inapplicable`; a declared bearer of unsettled existence is `unassessed` (existence
policy, module header). -/
def assessType (I : Interp) (A : Account) (h : Hyp) (fuel budget : Nat) : TStatus :=
  match I.spec h.type with
  | none => .inapplicable "the type is not in the supplied interpretation"
  | some T =>
    if !A.obs.wellDeclared then .unassessed "malformed observations"
    else if !decide (h.bearer ∈ A.obs.refs) then .inapplicable msgUndeclaredBearer
    else if !(A.obs.presOK && A.obs.knownOK) then .emptyFamily
    else if decide (h.bearer ∈ A.obs.unsettled) then .unassessed msgUnsettledBearer
    else clsPolicy (supportsB A.cls h) (refutesB I A.cls h) (critAll I A.obs h fuel budget T.criteria)

/-- **An assumed hypothesis cannot certify itself**: the assessment does not depend on which
hypotheses the account holds, and the criteria are the interpretation's, not the hypothesis's. -/
theorem assessType_hyps (I : Interp) (A : Account) (hs : List Hyp) (h : Hyp) (fuel budget : Nat) :
    assessType I { A with hyps := hs } h fuel budget = assessType I A h fuel budget := rfl

/-- **After admission, the assessment is the declarative policy.** -/
theorem assessType_policy {I : Interp} {A : Account} {h : Hyp} {fuel budget : Nat} {T : TypeSpec}
    (hT : I.spec h.type = some T) (hw : A.obs.wellDeclared = true) (hb : h.bearer ∈ A.obs.refs)
    (hne : (A.obs.presOK && A.obs.knownOK) = true) (hu : h.bearer ∉ A.obs.unsettled) :
    ClsPolicy (supportsB A.cls h) (refutesB I A.cls h) (critAll I A.obs h fuel budget T.criteria)
      (assessType I A h fuel budget) := by
  rw [clsPolicy_iff]
  unfold assessType
  simp [hT, hw, hb, hne, hu]

/-- Every policy status (`supported`, `refuted`, `unresolved`, `inconsistent`) passes the admission
checks and is the table's value on the supplied inputs. -/
theorem assessType_admitted {I : Interp} {A : Account} {h : Hyp} {fuel budget : Nat} {s : TStatus}
    (hs : assessType I A h fuel budget = s)
    (hk : s = .supported ∨ s = .unresolved ∨ s = .inconsistent ∨ ∃ b, s = .refuted b) :
    A.obs.wellDeclared = true ∧ h.bearer ∈ A.obs.refs ∧ (A.obs.presOK && A.obs.knownOK) = true ∧
      h.bearer ∉ A.obs.unsettled ∧ ∃ T, I.spec h.type = some T ∧
        clsPolicy (supportsB A.cls h) (refutesB I A.cls h) (critAll I A.obs h fuel budget T.criteria) = s := by
  unfold assessType at hs
  split at hs
  · subst hs; rcases hk with h1 | h1 | h1 | ⟨_, h1⟩ <;> cases h1
  rename_i T hT
  split at hs
  · subst hs; rcases hk with h1 | h1 | h1 | ⟨_, h1⟩ <;> cases h1
  rename_i hw
  split at hs
  · subst hs; rcases hk with h1 | h1 | h1 | ⟨_, h1⟩ <;> cases h1
  rename_i hb
  split at hs
  · subst hs; rcases hk with h1 | h1 | h1 | ⟨_, h1⟩ <;> cases h1
  rename_i hne
  split at hs
  · subst hs; rcases hk with h1 | h1 | h1 | ⟨_, h1⟩ <;> cases h1
  rename_i hu
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hw
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hb
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hne
  simp only [decide_eq_true_eq] at hu
  exact ⟨hw, hb, hne, hu, T, hT, hs⟩

/-- **A compatible classification verdict is admitted**: `supported` or `unresolved` requires
well-formed observations, a declared bearer of settled existence, classification evidence that does
not refute the type, and criteria none of which has failed. -/
theorem assessType_admits {I : Interp} {A : Account} {h : Hyp} {fuel budget : Nat}
    (hr : assessType I A h fuel budget = .supported ∨ assessType I A h fuel budget = .unresolved) :
    A.obs.wellDeclared = true ∧ h.bearer ∈ A.obs.refs ∧ h.bearer ∉ A.obs.unsettled ∧
      refutesB I A.cls h = false ∧ ∃ T, I.spec h.type = some T ∧
        critAll I A.obs h fuel budget T.criteria = .notFailed := by
  rcases hr with hr | hr
  · obtain ⟨hw, hb, -, hu, T, hT, hp⟩ := assessType_admitted hr (Or.inl rfl)
    obtain ⟨-, hrf, hc⟩ := clsPolicy_supported.1 hp
    exact ⟨hw, hb, hu, hrf, T, hT, hc⟩
  · obtain ⟨hw, hb, -, hu, T, hT, hp⟩ := assessType_admitted hr (Or.inr (Or.inl rfl))
    obtain ⟨-, hrf, hc⟩ := clsPolicy_unresolved.1 hp
    exact ⟨hw, hb, hu, hrf, T, hT, hc⟩

/-- **What `supported` means under the policy**: a supporting fact, no refuting fact, no failed
necessary criterion.  It does not mean that the criteria hold, nor that the bearer is of the type. -/
theorem assessType_supported {I : Interp} {A : Account} {h : Hyp} {fuel budget : Nat}
    (hr : assessType I A h fuel budget = .supported) :
    supportsB A.cls h = true ∧ refutesB I A.cls h = false ∧ (∃ T, I.spec h.type = some T ∧
      critAll I A.obs h fuel budget T.criteria = .notFailed) := by
  obtain ⟨-, -, -, -, T, hT, hp⟩ := assessType_admitted hr (Or.inl rfl)
  obtain ⟨hs, hrf, hc⟩ := clsPolicy_supported.1 hp
  exact ⟨hs, hrf, T, hT, hc⟩

/-- **Bearer admission**: an undeclared bearer receives no classification verdict. -/
theorem assessType_bearer {I : Interp} {A : Account} {h : Hyp} {fuel budget : Nat} {T : TypeSpec}
    (hT : I.spec h.type = some T) (hw : A.obs.wellDeclared = true) (hb : h.bearer ∉ A.obs.refs) :
    assessType I A h fuel budget = .inapplicable msgUndeclaredBearer := by
  unfold assessType
  simp [hT, hw, hb]

/-- **What `refuted` means under the policy, with its basis**: no supporting fact, and either a
refuting fact with no failed criterion (`facts`), or a failed necessary criterion (`failedCriterion`). -/
theorem assessType_refuted {I : Interp} {A : Account} {h : Hyp} {fuel budget : Nat} {b : ClsBasis}
    (hr : assessType I A h fuel budget = .refuted b) :
    supportsB A.cls h = false ∧ ∃ T, I.spec h.type = some T ∧
      ((b = .facts ∧ refutesB I A.cls h = true ∧ critAll I A.obs h fuel budget T.criteria ≠ .fails) ∨
       (b = .failedCriterion ∧ critAll I A.obs h fuel budget T.criteria = .fails)) := by
  obtain ⟨-, -, -, -, T, hT, hp⟩ := assessType_admitted hr (Or.inr (Or.inr (Or.inr ⟨b, rfl⟩)))
  obtain ⟨hs, hb⟩ := clsPolicy_refuted.1 hp
  exact ⟨hs, T, hT, hb⟩

/-- **A refutation on the basis `failedCriterion` is structural for that criterion**: some necessary
criterion of the type, instantiated through the hypothesis, fails in every completion of the view
(and the view's family is nonempty).  This is the completion content of the basis; it is still not a
statement that the bearer is not of the type (no membership predicate exists). -/
theorem assessType_refuted_failedCriterion {I : Interp} {A : Account} {h : Hyp} {fuel budget : Nat}
    (hr : assessType I A h fuel budget = .refuted .failedCriterion) :
    ∃ T, I.spec h.type = some T ∧ ∃ r ∈ T.criteria, ∃ q V, h.instReq r = some q ∧
      h.viewC I A.obs = some V ∧ (∃ G, V.Completes G) ∧ ∀ G, V.Completes G → ¬ V.Ans G q.src q.dst q.bound := by
  obtain ⟨-, T, hT, hb⟩ := assessType_refuted hr
  rcases hb with ⟨hb, -⟩ | ⟨-, hc⟩
  · cases hb
  · obtain ⟨r, hr', hc1⟩ := critAll_fails hc
    exact ⟨T, hT, r, hr', critOne_fails hc1⟩

/-! ## Conformance and the four explanations

Semantic targets.  For a
hypothesis `h` ("bearer `b` is of type `T`") with view `V`, instantiated criteria `cs` and
instantiated requirement `q` of `T`.  *Policy-gated* means: the classification evidence policy
(`assessType`) returns `supported` or `unresolved` for `h`.

| row | `viable` means | negative outcome means |
|---|---|---|
| unobserved | policy-gated, and one completion of `V` satisfies every criterion **and** `q` | `excluded`: policy-gated, the family is nonempty, and no such completion exists |
| conforming alternative `v` (same bearer, another type) | the bearer may be a `v` (`clsPossible`: `v`'s criteria jointly possible, no refuting fact) and one completion of `v`'s view satisfies `v`'s criteria and requirements jointly | `excluded`: no such completion, or `v`'s criteria are jointly impossible; `ruledOut`: a supplied fact refutes `v`'s type; otherwise `unassessed` / `inapplicable` / `emptyFamily` |
| misclassified | a supplied competitor — a type **declared incompatible** with `T` — has a joint criteria witness and no refuting fact (`clsPossible`) | `established b`: the policy refutes `T` on basis `b`; `ruledOut`: the policy supports `T`, or the supplied competitors are exhausted with at least one rejected by evidence; `excluded`: every supplied competitor (a nonempty list) has no joint criteria witness |
| nonconforming | policy-gated, and **one** completion of `V` satisfies every criterion **and fails** `q` | `excluded`: policy-gated, the family is nonempty, and no such completion exists |

Rows carry only the alternative's type name: two supplied hypotheses of one type with different
role bindings give two rows with the same label, and a supplied direct generalization of the focal
type is also emitted (its viability shows only that the more general classification can be
conformed to).

The conforming-alternative row is **not** the stronger, requirement-specific explanation "the
bearer is a legitimate variant of `T`, so `q` legitimately does not apply": it is tested against
`v`'s own supplied criteria and requirements, does not read `q` (`explain_conformingAlt_indep`),
and proves no membership in `v`'s type.  That stronger interpretation is **not provided**; a
consumer who wants it would have to supply additional structure (a variant relation, a common
family, a correspondence between requirements) with its own semantics.

None of the witness theorems proves that the bearer belongs to a type: there is no completion-level
membership predicate.  Anything not decided is `unassessed`, `inapplicable` or `emptyFamily`;
inconsistent classification evidence is never turned into a positive explanation. -/

/-- Conformance of a role-level requirement, instantiated through the hypothesis, on its view. -/
def assessConf (I : Interp) (P : Pres) (h : Hyp) (fuel budget : Nat) (r : RReq) : Assess :=
  if !decide (h.bearer ∈ P.refs) then .inapplicable msgUndeclaredBearer else
  match h.instReq r with
  | none => .inapplicable "a role slot of the requirement is unbound in this hypothesis"
  | some q => match h.viewC I P with
    | none => .unassessed msgNoView
    | some V => V.assessReq fuel budget q

/-- The rows of an explanation table.  `conformingAlt t` is a **conforming alternative
classification** of the focal bearer as type `t`. -/
inductive Expl where
  | unobserved
  | conformingAlt (name : String)
  | misclassified
  | nonconforming
  deriving Repr, DecidableEq

/-- **Unobserved**: the instance of the type may conform — the classification evidence does not
refute the type (`supported` / `unresolved`), and one completion of the view satisfies the type's
classification criteria **and** the requirement (exact; the top completion is the joint witness,
`viabJoint`).  Refuted classification makes the explanation inapplicable; inconsistent or
unassessed classification is propagated.  **Endpoint existence:**
a role referent of unsettled existence may be realized by the witness completion (possibility
includes existence); the negative question `explNonconforming` instead requires settled endpoints,
so that a failure is never mere non-existence of the role. -/
def explUnobserved (I : Interp) (A : Account) (h : Hyp) (r : RReq) (fuel budget : Nat) : Viab :=
  match I.spec h.type with
  | none => .inapplicable "the type is not in the supplied interpretation"
  | some T =>
    if !decide (r ∈ T.reqs) then .inapplicable msgNotReq
    else match assessType I A h fuel budget with
    | .refuted _ => .inapplicable "the type hypothesis is refuted: conformance to it does not apply"
    | .inapplicable why => .inapplicable why
    | .emptyFamily => .emptyFamily
    | .inconsistent => .unassessed msgClsInconsistent
    | .unassessed why => .unassessed why
    | .supported | .unresolved =>
      match h.instReq r with
      | none => .inapplicable "unbound role slot"
      | some q => match T.criteria.mapM h.instReq with
        | none => .unassessed "a role slot of a classification criterion is unbound"
        | some cs => match h.viewC I A.obs with
          | none => .unassessed msgNoView
          | some V => V.viabJoint (cs ++ [q])

/-- **Can the bearer be of type `v.type`?** (classification possibility): the evidence does not
refute the type, and one completion of `v`'s view satisfies all
of the type's classification criteria jointly — conformance to its requirements is **not** asked.
Contradictory evidence (both ways, or positive evidence against criteria that cannot hold) is
`unassessed`, not `ruledOut` or `excluded`; an undeclared bearer is `inapplicable`; a declared
bearer of unsettled existence is `unassessed`. -/
def clsPossible (I : Interp) (A : Account) (v : Hyp) : Viab :=
  match I.spec v.type with
  | none => .inapplicable "the type is not in the supplied interpretation"
  | some T =>
    if !A.obs.wellDeclared then .unassessed "malformed observations"
    else if !decide (v.bearer ∈ A.obs.refs) then .inapplicable msgUndeclaredBearer
    else if !(A.obs.presOK && A.obs.knownOK) then .emptyFamily
    else if decide (v.bearer ∈ A.obs.unsettled) then .unassessed msgUnsettledBearer
    else if refutesB I A.cls v && supportsB A.cls v then .unassessed msgClsInconsistent
    else if refutesB I A.cls v then .ruledOut "classification evidence refutes this type"
    else match T.criteria.mapM v.instReq with
      | none => .unassessed "a role slot of a classification criterion is unbound"
      | some cs => match v.viewC I A.obs with
        | none => .unassessed msgNoView
        | some V =>
          if V.viabJoint cs == .excluded && supportsB A.cls v then .unassessed msgClsInconsistent
          else V.viabJoint cs

/-- **Conforming alternative classification** of `v`'s bearer as `v.type`: the bearer may be of that type (`clsPossible`) **and** the
type's classification criteria and conformance requirements can all hold **jointly** (one
completion of `v`'s view witnesses all).  It is tested against `v`'s **own** supplied criteria and
requirements and reads no focal hypothesis, focal requirement, fuel or budget.  A hypothesis that
may be of its type only as a nonconforming instance is `excluded` here — and is still a possible
classification for misclassification.  This is not a requirement-specific legitimacy guarantee and
not a proof that the bearer is of `v.type` (module section "Conformance and the four
explanations"). -/
def explConformingAlt (I : Interp) (A : Account) (v : Hyp) : Viab :=
  match clsPossible I A v with
  | .viable => match I.spec v.type with
    | none => .inapplicable "the type is not in the supplied interpretation"
    | some T => match (T.criteria ++ T.reqs).mapM v.instReq with
      | none => .inapplicable "unbound role slot in the variant"
      | some qs => match v.viewC I A.obs with
        | none => .unassessed msgNoView
        | some V => V.viabJoint qs
  | x => x

/-- The supplied hypotheses that genuinely **compete** with `h`: same bearer, another type that the
interpretation declares **incompatible** with `h`'s type (`Interp.excl`), and neither a (direct)
generalization of the other. -/
def competitors (I : Interp) (h : Hyp) (vs : List Hyp) : List Hyp :=
  vs.filter (fun v => v.bearer == h.bearer && v.type != h.type && I.excl h.type v.type &&
    !I.genB h.type v.type && !I.genB v.type h.type)

/-- Supplied **alternative** classifications of the same bearer for which no incompatibility with
`h`'s type is supplied: their viability shows that another classification is possible, not that
`h` is mistaken. -/
def alternatives (I : Interp) (h : Hyp) (vs : List Hyp) : List Hyp :=
  vs.filter (fun v => v.bearer == h.bearer && v.type != h.type && !I.excl h.type v.type)

/-- A supplied hypothesis whose type the interpretation declares **both** incompatible with `h`'s
type and a (direct) generalization of it, or the reverse: the interpretation is contradictory for
this pair.

**Scope of this check.** It is a local test of the supplied pairs, consulted only in the
`unresolved` branch of `explMisclassified`: when the classification is `supported`, `refuted`,
`inconsistent`, `inapplicable`, `emptyFamily` or `unassessed`, that status is reported first and
this test is not run.  Generalization is read directly (`Interp.genB`), not transitively.  There is
no global interpretation-consistency validator in this development; a consumer that needs one must
supply or check it. -/
def contradictoryFor (I : Interp) (h : Hyp) (vs : List Hyp) : Bool :=
  vs.any (fun v => v.bearer == h.bearer && v.type != h.type && I.excl h.type v.type &&
    (I.genB h.type v.type || I.genB v.type h.type))

theorem mem_competitors {I : Interp} {h v : Hyp} {vs : List Hyp} (hv : v ∈ competitors I h vs) :
    v ∈ vs ∧ v.bearer = h.bearer ∧ v.type ≠ h.type ∧ I.excl h.type v.type = true ∧
      I.genB h.type v.type = false ∧ I.genB v.type h.type = false := by
  simp only [competitors, List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at hv
  obtain ⟨hm, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩ := hv
  exact ⟨hm, h1, h2, h3, h4, h5⟩

def msgAltOnly : String :=
  "a supplied alternative classification is witnessed viable, but no supplied exclusion makes it \
  incompatible with this type: another classification is possible; misclassification is not shown"

def msgNoCompetitor : String :=
  "no supplied competing hypothesis (a type declared incompatible) is witnessed as a possible classification"

def msgContradictoryInterp : String :=
  "the interpretation declares a supplied type both incompatible with this type and a generalization of it"

/-- The policy supports the focal type: misclassification is rejected **under the classification
evidence policy**, not shown structurally impossible. -/
def msgMisSupported : String :=
  "misclassification rejected under the classification evidence policy: supplied facts support the \
  type and no necessary criterion has failed (not a structural impossibility; necessary criteria \
  are not sufficient for membership)"

/-- The supplied competitors are exhausted using structural exclusions and at least one evidence
rejection. -/
def msgMisExhausted : String :=
  "no supplied competitor remains: each is structurally impossible as a classification or refuted \
  by classification evidence, at least one by evidence (exhaustion of the supplied list under the \
  policy and the structural checks, not a structural exclusion)"

/-- The misclassification outcome when the classification policy leaves the focal type
`unresolved` (see `explMisclassified`). -/
def misOnUnresolved (I : Interp) (A : Account) (h : Hyp) (variants : List Hyp) : Viab :=
  if contradictoryFor I h variants then .unassessed msgContradictoryInterp else
  if ((competitors I h variants).map (clsPossible I A)).any (· == .viable) then .viable
  else if !(competitors I h variants).isEmpty &&
      ((competitors I h variants).map (clsPossible I A)).all (· == .excluded) then .excluded
  else if !(competitors I h variants).isEmpty &&
      ((competitors I h variants).map (clsPossible I A)).all (fun x => x == .excluded || x.isRuledOut) then
    .ruledOut msgMisExhausted
  else if (alternatives I h variants).any (fun v => clsPossible I A v == .viable) then
    .unassessed msgAltOnly
  else .unassessed msgNoCompetitor

/-- **Misclassified** (structural and evidence-policy outcomes distinguished):

* `established basis` when the policy refutes the type, with the policy's basis (supplied facts, or
  a necessary criterion failing in every completion) — an evidence-policy outcome;
* `ruledOut msgMisSupported` when the policy supports the type — an evidence-policy rejection,
  never `excluded`;
* when the policy leaves the type `unresolved`: `viable` only with a witness — a supplied
  competitor (a type declared incompatible) with a joint criteria witness and no refuting fact
  (`clsPossible`; conformance is not required); `excluded` (structural) only when the supplied
  competitor list is nonempty and **every** competitor has no joint criteria witness;
  `ruledOut msgMisExhausted` when the list is exhausted by structural exclusions together with at
  least one evidence rejection; otherwise `unassessed` (`msgAltOnly` when only a compatible
  alternative is witnessed, `msgNoCompetitor` when no competitor is witnessed, including the empty
  list).

Every outcome is relative to the **supplied** list: no outcome excludes every possible alternative
type.  Within the `unresolved` branch only, a supplied pair that the interpretation declares both
incompatible and a direct generalization is reported `unassessed msgContradictoryInterp`
(`contradictoryFor`); no global interpretation-consistency check is made. -/
def explMisclassified (I : Interp) (A : Account) (h : Hyp) (variants : List Hyp) (fuel budget : Nat) : Viab :=
  match assessType I A h fuel budget with
  | .refuted b => .established b
  | .supported => .ruledOut msgMisSupported
  | .inconsistent => .unassessed msgClsInconsistent
  | .inapplicable why => .inapplicable why
  | .emptyFamily => .emptyFamily
  | .unassessed why => .unassessed why
  | .unresolved => misOnUnresolved I A h variants

/-- **Nonconforming** (the typed explanation): the classification evidence does not refute the
type, and **one** completion of the view satisfies every classification criterion of the type and
fails the selected conformance requirement (`Pres.viabNoGiven`; `explNonconforming_viable`).
Inconsistent or unassessed classification is propagated, never turned into `viable`. -/
def explNonconforming (I : Interp) (A : Account) (h : Hyp) (r : RReq) (fuel budget : Nat) : Viab :=
  match I.spec h.type with
  | none => .inapplicable "the type is not in the supplied interpretation"
  | some T =>
    if !decide (r ∈ T.reqs) then .inapplicable msgNotReq
    else match assessType I A h fuel budget with
    | .refuted _ => .inapplicable "the type hypothesis is refuted: conformance to it does not apply"
    | .inapplicable why => .inapplicable why
    | .emptyFamily => .emptyFamily
    | .inconsistent => .unassessed msgClsInconsistent
    | .unassessed why => .unassessed why
    | .supported | .unresolved =>
      match h.instReq r with
      | none => .inapplicable "unbound role slot"
      | some q => match T.criteria.mapM h.instReq with
        | none => .unassessed "a role slot of a classification criterion is unbound"
        | some cs => match h.viewC I A.obs with
          | none => .unassessed msgNoView
          | some V => V.viabNoGiven fuel budget cs q

/-- **Raw requirement failure** (a marginal question; *not* a typed explanation): can the
instantiated requirement fail in some completion of the view?  It reads neither the type's
classification criteria nor the classification evidence; contrast `explNonconforming`, which asks
for one completion in which the criteria hold and the requirement fails. -/
def reqMayFail (I : Interp) (P : Pres) (h : Hyp) (r : RReq) (fuel budget : Nat) : Viab :=
  if !decide (h.bearer ∈ P.refs) then .inapplicable msgUndeclaredBearer else
  match h.instReq r with
  | none => .inapplicable "unbound role slot"
  | some q => match h.viewC I P with
    | none => .unassessed msgNoView
    | some V => V.viabNo fuel budget q

/-- The supplied hypotheses on which the public alternative rows of `explain` are computed: the
**same bearer** as `h` and a **different type**.  Declared incompatibility
is deliberately not consulted: a type declared incompatible with `h`'s type can conform under its
own requirements (this row) and also witness possible misclassification (`competitors`); the two
rows answer different questions, and their outcomes need not exclude each other. -/
def sameBearerAlts (h : Hyp) (vs : List Hyp) : List Hyp :=
  vs.filter (fun v => v.bearer == h.bearer && v.type != h.type)

theorem mem_sameBearerAlts {h v : Hyp} {vs : List Hyp} :
    v ∈ sameBearerAlts h vs ↔ v ∈ vs ∧ v.bearer = h.bearer ∧ v.type ≠ h.type := by
  simp [sameBearerAlts]

/-- The conforming-alternative rows of the explanation table.  Their inputs are the account, the
bearer and type of `h`, and the supplied list: no requirement, fuel or budget. -/
def altRowsOf (I : Interp) (A : Account) (h : Hyp) (vs : List Hyp) : List (Expl × Viab) :=
  (sameBearerAlts h vs).map (fun v => (.conformingAlt v.type, explConformingAlt I A v))

/-- **The explanation table** for hypothesis `h` and requirement `r` in doubt: the unobserved row,
one conforming-alternative row per supplied hypothesis about the **same bearer** with **another
type**, the misclassification row and the nonconformance row. -/
def explain (I : Interp) (A : Account) (h : Hyp) (r : RReq) (variants : List Hyp)
    (fuel budget : Nat) : List (Expl × Viab) :=
  [(.unobserved, explUnobserved I A h r fuel budget)] ++
  altRowsOf I A h variants ++
  [(.misclassified, explMisclassified I A h variants fuel budget),
   (.nonconforming, explNonconforming I A h r fuel budget)]

/-- **A viable unobserved explanation**: the classification is not refuted (`supported` or
`unresolved`, which presupposes a declared bearer of settled existence — the bearer policy of
`assessType`), and one completion of the view satisfies every instantiated criterion and the
requirement.  This is a **positive** witness: a role referent of unsettled existence may be
realized in that completion (possibility includes existence).  Settled role endpoints are required
only by the negative explanation `explNonconforming`. -/
theorem explUnobserved_viable {I : Interp} {A : Account} {h : Hyp} {r : RReq} {fuel budget : Nat}
    (hv : explUnobserved I A h r fuel budget = .viable) :
    ∃ T q cs V, I.spec h.type = some T ∧ r ∈ T.reqs ∧ h.instReq r = some q ∧
      T.criteria.mapM h.instReq = some cs ∧ h.viewC I A.obs = some V ∧
      (assessType I A h fuel budget = .supported ∨ assessType I A h fuel budget = .unresolved) ∧
      ∃ G, V.Completes G ∧ (∀ c ∈ cs, V.Ans G c.src c.dst c.bound) ∧ V.Ans G q.src q.dst q.bound := by
  unfold explUnobserved at hv
  split at hv; · cases hv
  rename_i T hT
  split at hv; · cases hv
  rename_i hr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hr
  split at hv <;> try cases hv
  all_goals
    rename_i hst
    split at hv; · cases hv
    rename_i q hq
    split at hv; · cases hv
    rename_i cs hcs
    split at hv; · cases hv
    rename_i V hV
    have hst' : assessType I A h fuel budget = .supported ∨ assessType I A h fuel budget = .unresolved := by
      simp [hst]
    obtain ⟨G, hG, hall⟩ := Pres.viabJoint_viable hv
    exact ⟨T, q, cs, V, hT, hr, hq, hcs, hV, hst', G, hG, fun c hc => hall c (List.mem_append_left _ hc),
      hall q (List.mem_append_right _ (List.mem_singleton_self _))⟩

theorem explUnobserved_excluded {I : Interp} {A : Account} {h : Hyp} {r : RReq} {fuel budget : Nat}
    (hv : explUnobserved I A h r fuel budget = .excluded) :
    ∃ T q cs V, I.spec h.type = some T ∧ r ∈ T.reqs ∧ h.instReq r = some q ∧
      T.criteria.mapM h.instReq = some cs ∧ h.viewC I A.obs = some V ∧
      (assessType I A h fuel budget = .supported ∨ assessType I A h fuel budget = .unresolved) ∧
      (∃ G, V.Completes G) ∧
      ¬ ∃ G, V.Completes G ∧ (∀ c ∈ cs, V.Ans G c.src c.dst c.bound) ∧ V.Ans G q.src q.dst q.bound := by
  unfold explUnobserved at hv
  split at hv; · cases hv
  rename_i T hT
  split at hv; · cases hv
  rename_i hr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hr
  split at hv <;> try cases hv
  all_goals
    rename_i hst
    split at hv; · cases hv
    rename_i q hq
    split at hv; · cases hv
    rename_i cs hcs
    split at hv; · cases hv
    rename_i V hV
    have hst' : assessType I A h fuel budget = .supported ∨ assessType I A h fuel budget = .unresolved := by
      simp [hst]
    obtain ⟨hne, hn⟩ := Pres.viabJoint_excluded hv
    refine ⟨T, q, cs, V, hT, hr, hq, hcs, hV, hst', hne, fun ⟨G, hG, hc, hq'⟩ => hn ⟨G, hG, fun x hx => ?_⟩⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact hc x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact hq'

/-- **Inconsistent classification is propagated** by the unobserved explanation too. -/
theorem explUnobserved_inconsistent {I : Interp} {A : Account} {h : Hyp} {r : RReq}
    {fuel budget : Nat} {T : TypeSpec} (hT : I.spec h.type = some T) (hr : r ∈ T.reqs)
    (hi : assessType I A h fuel budget = .inconsistent) :
    explUnobserved I A h r fuel budget = .unassessed msgClsInconsistent := by
  unfold explUnobserved
  simp [hT, hr, hi]

/-- **A possible classification has a witness**: non-refuting evidence and one completion of the
view satisfying every instantiated classification criterion. -/
theorem clsPossible_viable {I : Interp} {A : Account} {v : Hyp} (hv : clsPossible I A v = .viable) :
    v.bearer ∈ A.obs.refs ∧ refutesB I A.cls v = false ∧ ∃ T cs V, I.spec v.type = some T ∧
      T.criteria.mapM v.instReq = some cs ∧ v.viewC I A.obs = some V ∧
      ∃ G, V.Completes G ∧ ∀ c ∈ cs, V.Ans G c.src c.dst c.bound := by
  unfold clsPossible at hv
  split at hv; · cases hv
  rename_i T hT
  split at hv; · cases hv
  split at hv; · cases hv
  rename_i hb
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hb
  split at hv; · cases hv
  split at hv; · cases hv
  split at hv; · cases hv
  split at hv; · cases hv
  rename_i hr
  simp only [Bool.not_eq_true] at hr
  split at hv; · cases hv
  rename_i cs hcs
  split at hv; · cases hv
  rename_i V hV
  split at hv
  · cases hv
  · exact ⟨hb, hr, T, cs, V, hT, hcs, hV, Pres.viabJoint_viable hv⟩

/-- **An impossible classification**: the family is nonempty and no completion of the view satisfies
the type's criteria jointly (and the evidence does not support the type). -/
theorem clsPossible_excluded {I : Interp} {A : Account} {v : Hyp} (hv : clsPossible I A v = .excluded) :
    ∃ T cs V, I.spec v.type = some T ∧ T.criteria.mapM v.instReq = some cs ∧ v.viewC I A.obs = some V ∧
      (∃ G, V.Completes G) ∧ ¬ ∃ G, V.Completes G ∧ ∀ c ∈ cs, V.Ans G c.src c.dst c.bound := by
  unfold clsPossible at hv
  split at hv; · cases hv
  rename_i T hT
  split at hv; · cases hv
  split at hv; · cases hv
  split at hv; · cases hv
  split at hv; · cases hv
  split at hv; · cases hv
  split at hv; · cases hv
  split at hv; · cases hv
  rename_i cs hcs
  split at hv; · cases hv
  rename_i V hV
  split at hv
  · cases hv
  · exact ⟨T, cs, V, hT, hcs, hV, Pres.viabJoint_excluded hv⟩

/-- **A viable conforming alternative has one joint witness** for `v`'s own criteria and
requirements, on `v`'s view, with no refuting fact for `v`.  It says nothing about any focal requirement and does not prove that the
bearer is of `v.type`. -/
theorem explConformingAlt_viable {I : Interp} {A : Account} {v : Hyp}
    (hv : explConformingAlt I A v = .viable) :
    v.bearer ∈ A.obs.refs ∧ refutesB I A.cls v = false ∧ ∃ T qs V, I.spec v.type = some T ∧
      (T.criteria ++ T.reqs).mapM v.instReq = some qs ∧ v.viewC I A.obs = some V ∧
      ∃ G, V.Completes G ∧ ∀ q ∈ qs, V.Ans G q.src q.dst q.bound := by
  unfold explConformingAlt at hv
  split at hv
  · rename_i hc
    obtain ⟨hb, hr, -⟩ := clsPossible_viable hc
    split at hv; · cases hv
    rename_i T hT
    split at hv; · cases hv
    rename_i qs hq
    split at hv; · cases hv
    rename_i V hV
    exact ⟨hb, hr, T, qs, V, hT, hq, hV, Pres.viabJoint_viable hv⟩
  · rename_i _ hne
    exact absurd hv hne

/-! ### The alternative rows of the explanation table -/

theorem mem_altRowsOf {I : Interp} {A : Account} {h : Hyp} {vs : List Hyp} {n : String} {x : Viab} :
    (Expl.conformingAlt n, x) ∈ altRowsOf I A h vs ↔
      ∃ v ∈ vs, v.bearer = h.bearer ∧ v.type ≠ h.type ∧ v.type = n ∧ x = explConformingAlt I A v := by
  simp only [altRowsOf, List.mem_map, Prod.mk.injEq, Expl.conformingAlt.injEq, mem_sameBearerAlts]
  constructor
  · rintro ⟨v, ⟨hv, hb, ht⟩, rfl, rfl⟩; exact ⟨v, hv, hb, ht, rfl, rfl⟩
  · rintro ⟨v, hv, hb, ht, rfl, rfl⟩; exact ⟨v, ⟨hv, hb, ht⟩, rfl, rfl⟩

/-- The conforming-alternative rows of `explain` are exactly `altRowsOf`. -/
theorem explain_conformingAlt_iff {I : Interp} {A : Account} {h : Hyp} {r : RReq} {vs : List Hyp}
    {fuel budget : Nat} {n : String} {x : Viab} :
    (Expl.conformingAlt n, x) ∈ explain I A h r vs fuel budget ↔
      (Expl.conformingAlt n, x) ∈ altRowsOf I A h vs := by
  simp [explain]

/-- **Every emitted alternative row concerns the focal bearer and another type**, and its status
is that hypothesis's conforming-alternative status.  An other-bearer hypothesis and the focal type
itself are never emitted as alternative rows. -/
theorem explain_conformingAlt {I : Interp} {A : Account} {h : Hyp} {r : RReq} {vs : List Hyp}
    {fuel budget : Nat} {n : String} {x : Viab}
    (hm : (Expl.conformingAlt n, x) ∈ explain I A h r vs fuel budget) :
    ∃ v ∈ vs, v.bearer = h.bearer ∧ v.type ≠ h.type ∧ v.type = n ∧ x = explConformingAlt I A v :=
  mem_altRowsOf.1 (explain_conformingAlt_iff.1 hm)

/-- **A viable emitted alternative row**: a supplied hypothesis about the focal bearer, of another
type, with no refuting fact, and one completion of its view meeting that type's own criteria and
requirements jointly.  No statement about the focal requirement `r` is made. -/
theorem explain_conformingAlt_viable {I : Interp} {A : Account} {h : Hyp} {r : RReq} {vs : List Hyp}
    {fuel budget : Nat} {n : String}
    (hm : (Expl.conformingAlt n, Viab.viable) ∈ explain I A h r vs fuel budget) :
    ∃ v ∈ vs, v.bearer = h.bearer ∧ v.type ≠ h.type ∧ v.type = n ∧ h.bearer ∈ A.obs.refs ∧
      refutesB I A.cls v = false ∧ ∃ T qs V, I.spec v.type = some T ∧
        (T.criteria ++ T.reqs).mapM v.instReq = some qs ∧ v.viewC I A.obs = some V ∧
        ∃ G, V.Completes G ∧ ∀ q ∈ qs, V.Ans G q.src q.dst q.bound := by
  obtain ⟨v, hv, hb, ht, hn, hx⟩ := explain_conformingAlt hm
  obtain ⟨hbr, hrf, rest⟩ := explConformingAlt_viable hx.symm
  exact ⟨v, hv, hb, ht, hn, hb ▸ hbr, hrf, rest⟩

/-- **The alternative rows do not read the focal requirement**, the focal hypothesis's role
bindings, its classification status, fuel or budget: two calls that agree on the account, the
focal bearer and type, and the supplied list emit the same alternative rows. -/
theorem explain_conformingAlt_indep {I : Interp} {A : Account} {h h' : Hyp} {r r' : RReq}
    {vs : List Hyp} {fuel budget fuel' budget' : Nat} (hb : h'.bearer = h.bearer) (ht : h'.type = h.type)
    {n : String} {x : Viab} :
    (Expl.conformingAlt n, x) ∈ explain I A h r vs fuel budget ↔
      (Expl.conformingAlt n, x) ∈ explain I A h' r' vs fuel' budget' := by
  rw [explain_conformingAlt_iff, explain_conformingAlt_iff, mem_altRowsOf, mem_altRowsOf, hb, ht]

/-! ### Misclassification outcomes -/

/-- The seven branches of `explMisclassified`, by classification-policy status. -/
theorem explMisclassified_cases (I : Interp) (A : Account) (h : Hyp) (vs : List Hyp) (fuel budget : Nat) :
    (∃ b, assessType I A h fuel budget = .refuted b ∧ explMisclassified I A h vs fuel budget = .established b) ∨
    (assessType I A h fuel budget = .supported ∧
      explMisclassified I A h vs fuel budget = .ruledOut msgMisSupported) ∨
    (assessType I A h fuel budget = .unresolved ∧
      explMisclassified I A h vs fuel budget = misOnUnresolved I A h vs) ∨
    (assessType I A h fuel budget = .inconsistent ∧
      explMisclassified I A h vs fuel budget = .unassessed msgClsInconsistent) ∨
    (∃ w, assessType I A h fuel budget = .inapplicable w ∧
      explMisclassified I A h vs fuel budget = .inapplicable w) ∨
    (assessType I A h fuel budget = .emptyFamily ∧ explMisclassified I A h vs fuel budget = .emptyFamily) ∨
    (∃ w, assessType I A h fuel budget = .unassessed w ∧
      explMisclassified I A h vs fuel budget = .unassessed w) := by
  unfold explMisclassified
  cases assessType I A h fuel budget <;> simp

theorem misOnUnresolved_viable {I : Interp} {A : Account} {h : Hyp} {vs : List Hyp}
    (hv : misOnUnresolved I A h vs = .viable) :
    ∃ v ∈ competitors I h vs, v.bearer = h.bearer ∧ I.excl h.type v.type = true ∧
      clsPossible I A v = .viable := by
  unfold misOnUnresolved at hv
  split_ifs at hv with h1 h2
  · simp only [List.any_eq_true, List.mem_map, beq_iff_eq] at h2
    obtain ⟨_, ⟨v, hv', rfl⟩, e⟩ := h2
    obtain ⟨-, hb, -, hx, -, -⟩ := mem_competitors hv'
    exact ⟨v, hv', hb, hx, e⟩

theorem misOnUnresolved_excluded {I : Interp} {A : Account} {h : Hyp} {vs : List Hyp}
    (hv : misOnUnresolved I A h vs = .excluded) :
    competitors I h vs ≠ [] ∧ ∀ v ∈ competitors I h vs, clsPossible I A v = .excluded := by
  unfold misOnUnresolved at hv
  split_ifs at hv with h1 h2 h3
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
      List.mem_map, beq_iff_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h3
    exact h3

theorem misOnUnresolved_ruledOut {I : Interp} {A : Account} {h : Hyp} {vs : List Hyp} {why : String}
    (hv : misOnUnresolved I A h vs = .ruledOut why) :
    why = msgMisExhausted ∧ competitors I h vs ≠ [] ∧
      (∀ v ∈ competitors I h vs, clsPossible I A v = .excluded ∨ ∃ w, clsPossible I A v = .ruledOut w) ∧
      ∃ v ∈ competitors I h vs, ∃ w, clsPossible I A v = .ruledOut w := by
  unfold misOnUnresolved at hv
  split_ifs at hv with h1 h2 h3 h4
  cases hv
  have hne : competitors I h vs ≠ [] := by
    intro he; simp [he] at h4
  have hall : ∀ v ∈ competitors I h vs,
      clsPossible I A v = .excluded ∨ ∃ w, clsPossible I A v = .ruledOut w := by
    intro v hv
    have h4' : (!(competitors I h vs).isEmpty) = true ∧
        ((competitors I h vs).map (clsPossible I A)).all (fun x => x == .excluded || x.isRuledOut) = true := by
      simpa only [Bool.and_eq_true] using h4
    have := (List.all_eq_true.1 h4'.2) _ (List.mem_map.2 ⟨v, hv, rfl⟩)
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with e | e
    · exact Or.inl e
    · right; revert e; cases clsPossible I A v <;> simp [Viab.isRuledOut]
  refine ⟨rfl, hne, hall, ?_⟩
  -- not every competitor is excluded (else the structural branch applies): one is an evidence rejection
  by_contra hno
  apply h3
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    List.mem_map, beq_iff_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨hne, fun v hv => ?_⟩
  rcases hall v hv with e | ⟨w, e⟩
  · exact e
  · exact absurd ⟨v, hv, w, e⟩ hno

/-- **Misclassification is viable only with a witnessed, declared-incompatible competitor of which
the bearer may be an instance** (joint criteria witness, no refuting fact for the competitor). -/
theorem explMisclassified_viable {I : Interp} {A : Account} {h : Hyp} {vs : List Hyp} {fuel budget : Nat}
    (hv : explMisclassified I A h vs fuel budget = .viable) :
    ∃ v ∈ competitors I h vs, v.bearer = h.bearer ∧ I.excl h.type v.type = true ∧
      clsPossible I A v = .viable := by
  rcases explMisclassified_cases I A h vs fuel budget with
    ⟨b, -, he⟩ | ⟨-, he⟩ | ⟨-, he⟩ | ⟨-, he⟩ | ⟨w, -, he⟩ | ⟨-, he⟩ | ⟨w, -, he⟩ <;> rw [he] at hv
  all_goals first | cases hv | exact misOnUnresolved_viable hv

/-- **What a (structurally) excluded misclassification gives**: the policy
leaves the focal type unresolved, the supplied competitor list is nonempty, and **every** supplied
competitor is impossible as a classification — no completion of its view meets its criteria jointly
(the family being nonempty).  This is relative to the supplied list; it excludes no other type. -/
theorem explMisclassified_excluded {I : Interp} {A : Account} {h : Hyp} {vs : List Hyp}
    {fuel budget : Nat} (hv : explMisclassified I A h vs fuel budget = .excluded) :
    assessType I A h fuel budget = .unresolved ∧ competitors I h vs ≠ [] ∧
      ∀ v ∈ competitors I h vs, clsPossible I A v = .excluded ∧
        ∃ T cs V, I.spec v.type = some T ∧ T.criteria.mapM v.instReq = some cs ∧
          v.viewC I A.obs = some V ∧ (∃ G, V.Completes G) ∧
          ¬ ∃ G, V.Completes G ∧ ∀ c ∈ cs, V.Ans G c.src c.dst c.bound := by
  rcases explMisclassified_cases I A h vs fuel budget with
    ⟨b, -, he⟩ | ⟨-, he⟩ | ⟨hs, he⟩ | ⟨-, he⟩ | ⟨w, -, he⟩ | ⟨-, he⟩ | ⟨w, -, he⟩ <;> rw [he] at hv
  all_goals try cases hv
  obtain ⟨hne, hall⟩ := misOnUnresolved_excluded hv
  exact ⟨hs, hne, fun v hvm => ⟨hall v hvm, clsPossible_excluded (hall v hvm)⟩⟩

/-- **An evidence-policy rejection of misclassification**: either the policy
supports the focal type, or it leaves the type unresolved and the nonempty supplied competitor list
is exhausted by structural exclusions together with at least one rejection by classification
evidence.  Neither case is a structural impossibility. -/
theorem explMisclassified_ruledOut {I : Interp} {A : Account} {h : Hyp} {vs : List Hyp}
    {fuel budget : Nat} {why : String} (hv : explMisclassified I A h vs fuel budget = .ruledOut why) :
    (assessType I A h fuel budget = .supported ∧ why = msgMisSupported) ∨
    (assessType I A h fuel budget = .unresolved ∧ why = msgMisExhausted ∧ competitors I h vs ≠ [] ∧
      (∀ v ∈ competitors I h vs, clsPossible I A v = .excluded ∨ ∃ w, clsPossible I A v = .ruledOut w) ∧
      ∃ v ∈ competitors I h vs, ∃ w, clsPossible I A v = .ruledOut w) := by
  rcases explMisclassified_cases I A h vs fuel budget with
    ⟨b, -, he⟩ | ⟨hs, he⟩ | ⟨hs, he⟩ | ⟨-, he⟩ | ⟨w, -, he⟩ | ⟨-, he⟩ | ⟨w, -, he⟩ <;> rw [he] at hv
  all_goals try cases hv
  · exact Or.inl ⟨hs, rfl⟩
  · exact Or.inr ⟨hs, misOnUnresolved_ruledOut hv⟩

/-- **An established misclassification is a refutation under the classification policy**, with the
same basis: supplied facts, or a necessary criterion failing in every
completion (`assessType_refuted`).  It is not a completion-level type fact, and it need not exhibit a
viable competitor. -/
theorem explMisclassified_established {I : Interp} {A : Account} {h : Hyp} {vs : List Hyp}
    {fuel budget : Nat} {b : ClsBasis} (hv : explMisclassified I A h vs fuel budget = .established b) :
    assessType I A h fuel budget = .refuted b := by
  rcases explMisclassified_cases I A h vs fuel budget with
    ⟨b', hs, he⟩ | ⟨-, he⟩ | ⟨-, he⟩ | ⟨-, he⟩ | ⟨w, -, he⟩ | ⟨-, he⟩ | ⟨w, -, he⟩ <;> rw [he] at hv
  all_goals try cases hv
  · exact hs
  · revert hv; unfold misOnUnresolved; split_ifs <;> simp

/-- A competitor ruled out by `clsPossible` is refuted by supplied classification evidence (and
not also supported): the evidence basis of `msgMisExhausted`. -/
theorem clsPossible_ruledOut {I : Interp} {A : Account} {v : Hyp} {why : String}
    (hv : clsPossible I A v = .ruledOut why) :
    v.bearer ∈ A.obs.refs ∧ refutesB I A.cls v = true ∧ supportsB A.cls v = false := by
  unfold clsPossible at hv
  split at hv; · cases hv
  split at hv; · cases hv
  split at hv; · cases hv
  rename_i hb
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hb
  split at hv; · cases hv
  split at hv; · cases hv
  split at hv; · cases hv
  rename_i hboth
  split at hv
  · rename_i hr
    simp only [Bool.and_eq_true, not_and, Bool.not_eq_true] at hboth
    exact ⟨hb, hr, hboth hr⟩
  · split at hv; · cases hv
    split at hv; · cases hv
    split at hv
    · cases hv
    · revert hv; unfold Pres.viabJoint; split_ifs <;> simp

/-- **A viable typed nonconformance has one type-consistent witness**: the classification
evidence does not refute the type (`supported` or `unresolved`; the bearer is declared and settled),
and a single completion of the view satisfies every instantiated classification criterion of the
type and fails the selected conformance requirement. -/
theorem explNonconforming_viable {I : Interp} {A : Account} {h : Hyp} {r : RReq} {fuel budget : Nat}
    (hv : explNonconforming I A h r fuel budget = .viable) :
    ∃ T q cs V, I.spec h.type = some T ∧ r ∈ T.reqs ∧ h.instReq r = some q ∧
      T.criteria.mapM h.instReq = some cs ∧ h.viewC I A.obs = some V ∧
      (assessType I A h fuel budget = .supported ∨ assessType I A h fuel budget = .unresolved) ∧
      h.bearer ∈ A.obs.refs ∧ refutesB I A.cls h = false ∧
      ∃ G, V.Completes G ∧ (∀ c ∈ cs, V.Ans G c.src c.dst c.bound) ∧ ¬ V.Ans G q.src q.dst q.bound := by
  unfold explNonconforming at hv
  split at hv; · cases hv
  rename_i T hT
  split at hv; · cases hv
  rename_i hr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hr
  split at hv <;> try cases hv
  all_goals
    rename_i hst
    split at hv; · cases hv
    rename_i q hq
    split at hv; · cases hv
    rename_i cs hcs
    split at hv; · cases hv
    rename_i V hV
    have hst' : assessType I A h fuel budget = .supported ∨ assessType I A h fuel budget = .unresolved := by
      simp [hst]
    obtain ⟨-, hb, -, hrf, -⟩ := assessType_admits hst'
    exact ⟨T, q, cs, V, hT, hr, hq, hcs, hV, hst', hb, hrf, Pres.viabNoGiven_viable hv⟩

/-- **An excluded typed nonconformance**: compatible classification, a nonempty family, and no
completion of the view satisfies the criteria while failing the requirement. -/
theorem explNonconforming_excluded {I : Interp} {A : Account} {h : Hyp} {r : RReq} {fuel budget : Nat}
    (hv : explNonconforming I A h r fuel budget = .excluded) :
    ∃ T q cs V, I.spec h.type = some T ∧ r ∈ T.reqs ∧ h.instReq r = some q ∧
      T.criteria.mapM h.instReq = some cs ∧ h.viewC I A.obs = some V ∧
      (assessType I A h fuel budget = .supported ∨ assessType I A h fuel budget = .unresolved) ∧
      (∃ G, V.Completes G) ∧
      ¬ ∃ G, V.Completes G ∧ (∀ c ∈ cs, V.Ans G c.src c.dst c.bound) ∧ ¬ V.Ans G q.src q.dst q.bound := by
  unfold explNonconforming at hv
  split at hv; · cases hv
  rename_i T hT
  split at hv; · cases hv
  rename_i hr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hr
  split at hv <;> try cases hv
  all_goals
    rename_i hst
    split at hv; · cases hv
    rename_i q hq
    split at hv; · cases hv
    rename_i cs hcs
    split at hv; · cases hv
    rename_i V hV
    have hst' : assessType I A h fuel budget = .supported ∨ assessType I A h fuel budget = .unresolved := by
      simp [hst]
    exact ⟨T, q, cs, V, hT, hr, hq, hcs, hV, hst', Pres.viabNoGiven_excluded hv⟩

/-- **Inconsistent classification is propagated** (never a positive explanation). -/
theorem explNonconforming_inconsistent {I : Interp} {A : Account} {h : Hyp} {r : RReq}
    {fuel budget : Nat} {T : TypeSpec} (hT : I.spec h.type = some T) (hr : r ∈ T.reqs)
    (hi : assessType I A h fuel budget = .inconsistent) :
    explNonconforming I A h r fuel budget = .unassessed msgClsInconsistent := by
  unfold explNonconforming
  simp [hT, hr, hi]

/-- **Unassessed classification is propagated** with its reason. -/
theorem explNonconforming_unassessed {I : Interp} {A : Account} {h : Hyp} {r : RReq}
    {fuel budget : Nat} {T : TypeSpec} {why : String} (hT : I.spec h.type = some T) (hr : r ∈ T.reqs)
    (hi : assessType I A h fuel budget = .unassessed why) :
    explNonconforming I A h r fuel budget = .unassessed why := by
  unfold explNonconforming
  simp [hT, hr, hi]

/-- The raw marginal question: a viable `reqMayFail` witnesses failure of the requirement alone
(no claim about the type's criteria in that completion). -/
theorem reqMayFail_viable {I : Interp} {P : Pres} {h : Hyp} {r : RReq} {fuel budget : Nat}
    (hv : reqMayFail I P h r fuel budget = .viable) :
    ∃ q V, h.instReq r = some q ∧ h.viewC I P = some V ∧
      ∃ G, V.Completes G ∧ ¬ V.Ans G q.src q.dst q.bound := by
  unfold reqMayFail at hv
  split at hv; · cases hv
  split at hv; · cases hv
  rename_i q hq
  split at hv; · cases hv
  rename_i V hV
  exact ⟨q, V, hq, hV, Pres.viabNo_viable hv⟩

theorem reqMayFail_excluded {I : Interp} {P : Pres} {h : Hyp} {r : RReq} {fuel budget : Nat}
    (hv : reqMayFail I P h r fuel budget = .excluded) :
    ∃ q V, h.instReq r = some q ∧ h.viewC I P = some V ∧ (∃ G, V.Completes G) ∧
      ∀ G, V.Completes G → V.Ans G q.src q.dst q.bound := by
  unfold reqMayFail at hv
  split at hv; · cases hv
  split at hv; · cases hv
  rename_i q hq
  split at hv; · cases hv
  rename_i V hV
  exact ⟨q, V, hq, hV, Pres.viabNo_excluded hv⟩

/-! ## Generalization -/

/-- **Typed → more general type**: replace the type of hypothesis `i` by a supplied
generalization, moving role bindings through the interpretation's **slot map** (unmapped slots
are dropped).  Not an inverse of specialization: observations recorded meanwhile (including role
evidence) remain. -/
def Account.generalize (A : Account) (I : Interp) (i : Nat) (gen : String) : Option Account :=
  match A.hyps[i]? with
  | none => none
  | some h => match I.genMap h.type gen with
    | none => none
    | some m => A.replace i ⟨h.bearer, gen,
        h.bind.filterMap (fun q => (m.find? (fun p => p.1 == q.1)).map (fun p => (p.2, q.2)))⟩

theorem generalize_obs {A : Account} {I : Interp} {i : Nat} {gen : String} {A' : Account}
    (hg : A.generalize I i gen = some A') : A'.obs = A.obs ∧ A'.cls = A.cls := by
  unfold Account.generalize at hg
  split at hg
  · cases hg
  · split at hg
    · cases hg
    · exact Account.replace_obs A hg

end Form
