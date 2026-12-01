import Cascade.Answer.Contract

/-!
# Cascade.Answer.Setting — a setting of questions as a value, and the generic entry `askIn`

A **setting** (`Setting`) is a value that carries everything needed to ask its questions: the question
type `Q`, the answer type `A`, the correctness relation `Correct`, its own type of route identifiers
`Id` (with every identifier listed once, `routes`, and what the documentation reads off each, `info`),
its own resource policy `Policy` with a default, the validation of its questions, and its registries
`registry p`, one for each policy, in which no two routes share an identifier (`distinct`).  A setting
names no other setting: route identifiers are typed by their setting, so a reply of one setting can
never carry a route of another.

**The generic entry.**  `Setting.askWith S p q` dispatches `q` through the registry of `S` under the
policy `p`; `Cascade.askIn S q` uses the setting's default policy.  Its theorems hold for every setting
value and are proved once, from the fields of the routes (`Route.cls_sound`, `Route.agree`), with no
hypothesis about the answer:

* **soundness** — every answer is correct for the setting (`Cascade.askIn_sound`, `Setting.askWith_sound`);
* **only registered routes are reported** — an answer names a route of the registry
  (`Setting.askWith_registered`), and a refusal after validation lists exactly the registered routes, in
  order, each with its own reason (`Setting.askWith_refused_tried`, `Setting.askWith_refused_reasons`);
* **validation first** — a validation refusal is returned before any route runs (`Setting.askWith_invalid`);
* **order is policy, not correctness** — where the correctness relation admits one answer per question
  (`Setting.Functional`), any two policies, and any two registries in any order, that both answer give the
  same answer (`Setting.answers_agree`, `Cascade.Answer.answers_agree`); where it does not (an answer with
  witnesses), the answers agree through every reading that the relation fixes (`Setting.answers_agree_on`).

**Coverage is a statement about the dispatcher.**  Route `r` **answers** a question `q` under a policy
(`Setting.AnswersAt`) when `q` passes validation and `r` is registered, accepts `q` by its class test and
never declines it; the dispatcher then answers `q` (`Setting.AnswersAt.reply`).  Route `r` **covers** `q`
(`Setting.CoversAt`) when it may also decline `q`, but only at an allowance or for a missing or defective
supplied meaning; the dispatcher then answers `q`, or refuses after validation with `r`'s reason an
allowance or a missing or defective supply — never `outsideClass` (`Setting.CoversAt.reply`, stated with
`Out.CoveredBy`).  Coverage alone promises no answer: a route that declines every question at an
allowance covers every question.  A setting declares its classes of questions in an **account**
(`Setting.Account`): a finite list of classes, a total classification, and for each class a claim
(`Setting.Claim`) — answered by a named route under every policy, covered by a named route under every
policy (with, where it is proved, an answer under every large enough allowance, `Setting.AnswersAbove`),
refused by validation, or a named gap.  `Setting.Account.reply` gives the dispatcher's behaviour on every
question from the claim of its class; an account is proved from the registry, not maintained beside it.

**What the fields of a route give.**  `Route.cls_sound` and `Route.agree` together give soundness: a
passing class test and an answer imply that the answer is correct (`Route.sound`).  They give nothing
more: they are only as strong as the setting's correctness relation, which must be stated, and checked,
independently of the procedure; where a route's preconditions are its class test itself, `cls_sound` is
trivial.  They do not say that a route answers — that is a claim of the account.  `Setting.distinct`
makes an identifier name one registered route (`Setting.registry_id_inj`): the route a reply names is the
route that answered (`Setting.askWith_named`), and `Setting.test` reads that route's class test
(`Setting.test_registered`); soundness and coverage do not depend on it.

Nothing here mentions a particular setting.  The settings of Book I are `Setting.presentation`,
`Setting.leafClaim`, `Setting.split`, `Setting.joint`, `Setting.relational`, `Setting.supplied` and
`Setting.tree`; settings defined later are values of the same type, asked through the same entry.
-/

namespace Cascade.Answer

/-- What the documentation and the audit read off a route identifier: the route's label, the question it
answers, the declaration of the route and of its agreement theorem (resolved when the setting is
elaborated), its class test, its procedure, the reasons it may decline, and whether it is a reference
fallback of its setting. -/
structure RouteInfo where
  label : String
  question : String
  routeDecl : Lean.Name
  agreement : Lean.Name
  classTest : String
  procedure : String
  declines : String
  fallback : Bool := false
  deriving Repr

/-- **A setting of questions**, as a value. -/
structure Setting where
  /-- the setting's name, as printed in tables -/
  name : String
  /-- the questions -/
  Q : Type
  /-- the answers -/
  A : Type
  /-- what a correct answer is -/
  Correct : Q → A → Prop
  /-- the identifiers of the setting's routes -/
  Id : Type
  [reprId : Repr Id]
  [decId : DecidableEq Id]
  /-- every identifier, once, in table order -/
  routes : List Id
  routes_complete : ∀ r, r ∈ routes
  /-- what is documented of each route -/
  info : Id → RouteInfo
  /-- the setting's own resource policy -/
  Policy : Type
  /-- the default policy -/
  default : Policy
  /-- validation, before any route runs -/
  validate : Q → Option Decline
  /-- the registry under a policy: the routes tried, in order -/
  registry : Policy → List (Route Id Q A Correct)
  /-- no two registered routes share an identifier, under any policy -/
  distinct : ∀ p, ((registry p).map (·.id)).Nodup

attribute [instance] Setting.reprId Setting.decId

/-- Identifiers that are distinct by computation. -/
theorem ids_nodup_of_eq {ι Q α : Type} {C : Q → α → Prop} {rs : List (Route ι Q α C)} {l : List ι}
    (h : rs.map (·.id) = l) (hl : l.Nodup) : (rs.map (·.id)).Nodup := h ▸ hl

namespace Setting

variable (S : Setting)

/-- **Ask a question of a setting under a policy.** -/
def askWith (p : S.Policy) (q : S.Q) : Out S.Id S.A := dispatch S.validate (S.registry p) q

/-- The label of a route. -/
def label (r : S.Id) : String := (S.info r).label

/-- The correctness relation admits one answer per question. -/
def Functional : Prop := ∀ q a b, S.Correct q a → S.Correct q b → a = b

/-- The class test of the registered route `r` under `p` (`false` when `r` is not registered). -/
def test (p : S.Policy) (r : S.Id) (q : S.Q) : Bool :=
  match (S.registry p).find? (·.id == r) with
  | some rt => rt.cls q
  | none => false

/-- How the registered route `r` declines `q` under `p`, if it does (an unregistered route declines). -/
def declineOf (p : S.Policy) (r : S.Id) (q : S.Q) : Option Decline :=
  match (S.registry p).find? (·.id == r) with
  | some rt => (match rt.exec q with | .decline d => some d | .answer _ => none)
  | none => some (.outsideClass "not registered")

variable {S}

/-- **Soundness, for every setting, every policy and every question.** -/
theorem askWith_sound {p : S.Policy} {q : S.Q} {a : S.A} {r : S.Id}
    (h : S.askWith p q = .answered a r) : S.Correct q a :=
  dispatch_sound h

/-- An answer comes from a registered route whose class test passed. -/
theorem askWith_inherits {p : S.Policy} {q : S.Q} {a : S.A} {r : S.Id}
    (h : S.askWith p q = .answered a r) :
    ∃ rt ∈ S.registry p, rt.id = r ∧ rt.cls q = true ∧ rt.exec q = .answer a :=
  dispatch_inherits h

/-- **Only registered routes are reported as answering.** -/
theorem askWith_registered {p : S.Policy} {q : S.Q} {a : S.A} {r : S.Id}
    (h : S.askWith p q = .answered a r) : r ∈ (S.registry p).map (·.id) := by
  obtain ⟨rt, hm, hid, -, -⟩ := askWith_inherits h
  exact List.mem_map.mpr ⟨rt, hm, hid⟩

/-- **A refusal after validation lists exactly the registered routes, in order.** -/
theorem askWith_refused_tried {p : S.Policy} {q : S.Q} {t : List (S.Id × Decline)}
    (h : S.askWith p q = .refused (.allDeclined t)) : t.map Prod.fst = (S.registry p).map (·.id) :=
  dispatch_refused_tried h

/-- **Each registered route with its own reason.** -/
theorem askWith_refused_reasons {p : S.Policy} {q : S.Q} {t : List (S.Id × Decline)}
    (h : S.askWith p q = .refused (.allDeclined t)) : t = (S.registry p).map (fun r => (r.id, r.reason q)) :=
  dispatch_refused_reasons h

/-- A validation refusal is returned before any route runs. -/
theorem askWith_invalid {p : S.Policy} {q : S.Q} {d : Decline} (h : S.validate q = some d) :
    S.askWith p q = .refused (.invalid d) :=
  dispatch_invalid h

/-- A validated question is never refused by validation. -/
theorem askWith_not_invalid {p : S.Policy} {q : S.Q} (h : S.validate q = none) (d : Decline) :
    S.askWith p q ≠ .refused (.invalid d) := by
  unfold askWith dispatch
  rw [h]
  intro e
  have : ∀ (rs : List (Route S.Id S.Q S.A S.Correct)) (t : List (S.Id × Decline)),
      tryRoutes q rs t ≠ .refused (.invalid d) := by
    intro rs
    induction rs with
    | nil => intro t e; simp [tryRoutes] at e
    | cons r rs ih =>
      intro t e
      unfold tryRoutes at e
      split at e
      · split at e
        · cases e
        · exact ih _ e
      · exact ih _ e
  exact this _ _ e

/-- **Order is policy, not correctness**: where the correctness relation is functional, any two
policies that both answer give the same answer. -/
theorem answers_agree (hf : S.Functional) {p p' : S.Policy} {q : S.Q} {a b : S.A} {r r' : S.Id}
    (h : S.askWith p q = .answered a r) (h' : S.askWith p' q = .answered b r') : a = b :=
  hf q a b (askWith_sound h) (askWith_sound h')

/-- Where the correctness relation is not functional, two answers agree through every reading that
the relation fixes. -/
theorem answers_agree_on {B : Type} (f : S.A → B) (hf : ∀ q a b, S.Correct q a → S.Correct q b → f a = f b)
    {p p' : S.Policy} {q : S.Q} {a b : S.A} {r r' : S.Id}
    (h : S.askWith p q = .answered a r) (h' : S.askWith p' q = .answered b r') : f a = f b :=
  hf q a b (askWith_sound h) (askWith_sound h')

/-- Every answer under `p` comes from a route whose identifier satisfies a property that all registered
identifiers satisfy. -/
theorem askWith_route_of_all {p : S.Policy} {P : S.Id → Bool}
    (hall : (S.registry p).all (fun rt => P rt.id) = true) {q : S.Q} {a : S.A} {r : S.Id}
    (h : S.askWith p q = .answered a r) : P r = true := by
  obtain ⟨rt, hm, hid, -, -⟩ := askWith_inherits h
  subst hid
  exact List.all_eq_true.mp hall rt hm

private theorem map_nodup_inj {β γ : Type} {f : β → γ} :
    ∀ {l : List β}, (l.map f).Nodup → ∀ {x y : β}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | b :: l, h, x, y, hx, hy, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem hy') h.1
    · exact absurd (e.symm ▸ List.mem_map_of_mem hx') h.1
    · exact map_nodup_inj h.2 hx' hy' e

/-- **An identifier names one registered route** (by `Setting.distinct`). -/
theorem registry_id_inj {p : S.Policy} {rt rt' : Route S.Id S.Q S.A S.Correct} (h : rt ∈ S.registry p)
    (h' : rt' ∈ S.registry p) (e : rt.id = rt'.id) : rt = rt' :=
  map_nodup_inj (S.distinct p) h h' e

/-- **The route a reply names is the route that answered**: every registered route with the reply's
identifier passed its class test and returned the answer. -/
theorem askWith_named {p : S.Policy} {q : S.Q} {a : S.A} {r : S.Id} (h : S.askWith p q = .answered a r)
    {rt : Route S.Id S.Q S.A S.Correct} (hm : rt ∈ S.registry p) (hid : rt.id = r) :
    rt.cls q = true ∧ rt.exec q = .answer a := by
  obtain ⟨rt', hm', hid', hc, he⟩ := askWith_inherits h
  obtain rfl : rt' = rt := registry_id_inj hm' hm (hid'.trans hid.symm)
  exact ⟨hc, he⟩

/-- `Setting.test` reads the class test of the registered route with the given identifier. -/
theorem test_registered {p : S.Policy} {rt : Route S.Id S.Q S.A S.Correct} (hm : rt ∈ S.registry p)
    (q : S.Q) : S.test p rt.id q = rt.cls q := by
  unfold test
  cases hf : (S.registry p).find? (·.id == rt.id) with
  | none =>
    have := List.find?_eq_none.1 hf rt hm
    simp at this
  | some rt' =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    obtain rfl : rt' = rt := registry_id_inj h2 hm (by simpa using h1)
    rfl

end Setting

/-! ## Coverage -/

/-- What the dispatcher does on a covered question: it answers, or it refuses after validation and the
covering route `r` is recorded with an allowance or a missing or defective supply as its reason. -/
def Out.CoveredBy {ι α : Type} (o : Out ι α) (r : ι) : Prop :=
  (∃ a n, o = .answered a n) ∨
    ∃ t, o = .refused (.allDeclined t) ∧ ∃ d, (r, d) ∈ t ∧ d.isSupplyOrResource = true

namespace Setting

/-- **Route `r` covers `q` under `p`**: `q` passes validation, and `r` is registered, accepts `q` by its
class test, and declines it only at an allowance or for a missing or defective supply. -/
def CoversAt (S : Setting) (p : S.Policy) (r : S.Id) (q : S.Q) : Prop :=
  S.validate q = none ∧ ∃ rt ∈ S.registry p, rt.id = r ∧ rt.cls q = true ∧
    ∀ d, rt.exec q = .decline d → d.isSupplyOrResource = true

/-- **Route `r` answers `q` under `p`**: `q` passes validation, and `r` is registered, accepts `q` by its
class test, and never declines it. -/
def AnswersAt (S : Setting) (p : S.Policy) (r : S.Id) (q : S.Q) : Prop :=
  S.validate q = none ∧ ∃ rt ∈ S.registry p, rt.id = r ∧ rt.cls q = true ∧
    ∀ d, rt.exec q ≠ .decline d

theorem AnswersAt.coversAt {S : Setting} {p : S.Policy} {r : S.Id} {q : S.Q} (h : S.AnswersAt p r q) :
    S.CoversAt p r q := by
  obtain ⟨hv, rt, hm, hid, hc, hd⟩ := h
  exact ⟨hv, rt, hm, hid, hc, fun d e => absurd e (hd d)⟩

/-- **Coverage, read at the dispatcher.**  A covered question is answered, or refused after validation
with the covering route's reason an allowance or a missing or defective supply. -/
theorem CoversAt.reply {S : Setting} {p : S.Policy} {r : S.Id} {q : S.Q} (h : S.CoversAt p r q) :
    (S.askWith p q).CoveredBy r := by
  obtain ⟨hv, rt, hm, hid, hc, hd⟩ := h
  cases e : S.askWith p q with
  | answered a n => exact Or.inl ⟨a, n, rfl⟩
  | refused rf =>
    cases rf with
    | invalid d => exact absurd e (askWith_not_invalid hv d)
    | allDeclined t =>
      obtain ⟨d, hed, hmem⟩ := dispatch_refused_decline e hm hc
      subst hid
      exact Or.inr ⟨t, rfl, d, hmem, hd d hed⟩

/-- **Answering, read at the dispatcher.**  A question that a registered route answers is answered (by
that route or by one tried before it). -/
theorem AnswersAt.reply {S : Setting} {p : S.Policy} {r : S.Id} {q : S.Q} (h : S.AnswersAt p r q) :
    ∃ a n, S.askWith p q = .answered a n := by
  obtain ⟨hv, rt, hm, hid, hc, hd⟩ := h
  cases e : S.askWith p q with
  | answered a n => exact ⟨a, n, rfl⟩
  | refused rf =>
    cases rf with
    | invalid d => exact absurd e (askWith_not_invalid hv d)
    | allDeclined t =>
      obtain ⟨d, hed, -⟩ := dispatch_refused_decline e hm hc
      exact absurd hed (hd d)

/-- **Answered under every large enough allowance.**  An order on the setting's policies, `le p p'`
read as "`p'` allows at least what `p` allows" (reflexive, and described in `order`), and for every
question of the class `C` a policy above which the route `r` answers it. -/
structure AnswersAbove (S : Setting) (C : S.Q → Prop) (r : S.Id) where
  /-- `le p p'`: the policy `p'` allows at least what `p` allows -/
  le : S.Policy → S.Policy → Prop
  le_refl : ∀ p, le p p
  /-- what the order compares, as printed -/
  order : String
  /-- every question of the class is answered by `r` under every policy above one of its own -/
  enough : ∀ q, C q → ∃ p₀, ∀ p, le p₀ p → S.AnswersAt p r q

/-- Above a large enough allowance the dispatcher answers. -/
theorem AnswersAbove.reply {S : Setting} {C : S.Q → Prop} {r : S.Id} (ab : S.AnswersAbove C r) {q : S.Q}
    (hq : C q) : ∃ p₀, ∀ p, ab.le p₀ p → ∃ a n, S.askWith p q = .answered a n := by
  obtain ⟨p₀, h⟩ := ab.enough q hq
  exact ⟨p₀, fun p hp => (h p hp).reply⟩

/-- What a setting claims for one class `C` of its questions. -/
inductive Claim (S : Setting) (C : S.Q → Prop) where
  /-- every question of the class is answered: the route `r` accepts it and never declines it, under every
  policy -/
  | answers (r : S.Id) (h : ∀ p q, C q → S.AnswersAt p r q)
  /-- every question of the class is answered, or declined by the route `r` only at an allowance or for a
  missing or defective supply, under every policy; `above`, where it is given, proves that `r` answers it
  under every large enough allowance -/
  | covers (r : S.Id) (h : ∀ p q, C q → S.CoversAt p r q) (above : Option (S.AnswersAbove C r))
  /-- validation refuses every question of the class -/
  | invalid (refused : ∀ q, C q → S.validate q ≠ none)
  /-- a named gap: no question-directed route -/
  | gap (why : String)

/-- The kind of a claim. -/
inductive ClaimKind where
  /-- answered: the covering route never declines -/
  | answers
  /-- answered or stopped at an allowance (or for a missing or defective supply) -/
  | covers
  | invalid
  | gap
  deriving DecidableEq, Repr

def Claim.kind {S : Setting} {C : S.Q → Prop} : S.Claim C → ClaimKind
  | .answers _ _ => .answers
  | .covers _ _ _ => .covers
  | .invalid _ => .invalid
  | .gap _ => .gap

/-- The covering route of an answering or covering claim. -/
def Claim.route? {S : Setting} {C : S.Q → Prop} : S.Claim C → Option S.Id
  | .answers r _ => some r
  | .covers r _ _ => some r
  | _ => none

/-- The order of allowances above which a covering claim is proved to answer, if it is. -/
def Claim.above? {S : Setting} {C : S.Q → Prop} : S.Claim C → Option String
  | .covers _ _ (some ab) => some ab.order
  | _ => none

/-- The reason of a named gap. -/
def Claim.why? {S : Setting} {C : S.Q → Prop} : S.Claim C → Option String
  | .gap w => some w
  | _ => none

/-- What a claim says the dispatcher does on a question. -/
def Claim.Reply {S : Setting} {C : S.Q → Prop} (p : S.Policy) (q : S.Q) : S.Claim C → Prop
  | .answers _ _ => ∃ a n, S.askWith p q = .answered a n
  | .covers r _ _ => (S.askWith p q).CoveredBy r
  | .invalid _ => ∃ d, S.askWith p q = .refused (.invalid d)
  | .gap _ => True

/-- **A claim holds at the dispatcher** for every question of its class. -/
theorem Claim.reply {S : Setting} {C : S.Q → Prop} (cl : S.Claim C) (p : S.Policy) {q : S.Q}
    (hq : C q) : cl.Reply p q := by
  cases cl with
  | answers r h => exact (h p q hq).reply
  | covers r h _ => exact (h p q hq).reply
  | invalid h =>
    cases e : S.validate q with
    | none => exact absurd e (h q hq)
    | some d => exact ⟨d, askWith_invalid e⟩
  | gap _ => trivial

/-- **An account of a setting's questions**: a finite list of classes, a total classification, a label
per class, and a claim per class. -/
structure Account (S : Setting) where
  Class : Type
  [decClass : DecidableEq Class]
  classes : List Class
  complete : ∀ c, c ∈ classes
  classify : S.Q → Class
  label : Class → String
  claim : (c : Class) → S.Claim (fun q => classify q = c)

attribute [instance] Account.decClass

theorem Claim.exists_of_route {S : Setting} {C : S.Q → Prop} {cl : S.Claim C} {p : S.Policy} {q : S.Q}
    (hk : cl.route?.isSome = true) (hr : cl.Reply p q) : ∃ r, (S.askWith p q).CoveredBy r := by
  cases cl with
  | answers r _ => exact ⟨r, Or.inl hr⟩
  | covers r _ _ => exact ⟨r, hr⟩
  | invalid _ => cases hk
  | gap _ => cases hk

theorem Claim.answered_of_kind {S : Setting} {C : S.Q → Prop} {cl : S.Claim C} {p : S.Policy} {q : S.Q}
    (hk : cl.kind = .answers) (hr : cl.Reply p q) : ∃ a n, S.askWith p q = .answered a n := by
  cases cl with
  | answers r _ => exact hr
  | covers _ _ _ => cases hk
  | invalid _ => cases hk
  | gap _ => cases hk

namespace Account

variable {S : Setting} (A : S.Account)

/-- **The account at the dispatcher**: every question is answered or refused as the claim of its class
says, under every policy. -/
theorem reply (p : S.Policy) (q : S.Q) : (A.claim (A.classify q)).Reply p q :=
  (A.claim (A.classify q)).reply p rfl

/-- A question whose class has a covering route: it is answered, or stopped at an allowance or for a
missing or defective supply. -/
def Supported (q : S.Q) : Prop := (A.claim (A.classify q)).route?.isSome = true

/-- A question whose class is answered: its covering route never declines it. -/
def Answered (q : S.Q) : Prop := (A.claim (A.classify q)).kind = .answers

/-- **Every supported question is answered, or refused after validation with its covering route's
reason an allowance or a missing or defective supply** — never because no route applies. -/
theorem supported_reply {q : S.Q} (h : A.Supported q) (p : S.Policy) :
    ∃ r, (S.askWith p q).CoveredBy r :=
  Claim.exists_of_route h (A.reply p q)

/-- **Every question of an answered class is answered**, under every policy. -/
theorem answered_reply {q : S.Q} (h : A.Answered q) (p : S.Policy) :
    ∃ a n, S.askWith p q = .answered a n :=
  Claim.answered_of_kind h (A.reply p q)

/-- Every class has a question among `ws` (executable). -/
def witnessed (ws : List S.Q) : Bool := A.classes.all fun c => ws.any fun q => A.classify q == c

/-- On every question of `ws` whose class has a covering route, the route's class test passes under `p`
(executable). -/
def passes (p : S.Policy) (ws : List S.Q) : Bool :=
  ws.all fun q => match (A.claim (A.classify q)).route? with
    | some r => S.test p r q
    | none => true

/-- The kinds of the claims, class by class. -/
def kinds : List ClaimKind := A.classes.map fun c => (A.claim c).kind

/-- For each class, whether its claim proves an answer under every large enough allowance. -/
def aboves : List Bool := A.classes.map fun c => (A.claim c).above?.isSome

end Account

/-- The classification of a setting whose first class is the validation refusals: `none` for a question
that validation refuses, `some (k q)` otherwise. -/
def classifyValid (S : Setting) {K : Type} (k : S.Q → K) (q : S.Q) : Option K :=
  if (S.validate q).isSome then none else some (k q)

theorem classifyValid_none {S : Setting} {K : Type} {k : S.Q → K} {q : S.Q}
    (h : S.classifyValid k q = none) : S.validate q ≠ none := by
  unfold classifyValid at h
  split at h
  · rename_i hs; intro e; rw [e] at hs; cases hs
  · cases h

theorem classifyValid_some {S : Setting} {K : Type} {k : S.Q → K} {q : S.Q} {c : K}
    (h : S.classifyValid k q = some c) : S.validate q = none ∧ k q = c := by
  unfold classifyValid at h
  split at h
  · cases h
  · rename_i hs
    simp only [Option.some.injEq] at h
    exact ⟨by simpa using hs, h⟩

end Setting

end Cascade.Answer

namespace Cascade
open Answer

/-- **The generic entry**: ask a question of any setting value, under the setting's default policy. -/
def askIn (S : Setting) (q : S.Q) : Out S.Id S.A := S.askWith S.default q

/-- **Soundness of the generic entry, for every setting value.** -/
theorem askIn_sound {S : Setting} {q : S.Q} {a : S.A} {r : S.Id} (h : askIn S q = .answered a r) :
    S.Correct q a :=
  Setting.askWith_sound h

/-- Only registered routes are reported by the generic entry. -/
theorem askIn_registered {S : Setting} {q : S.Q} {a : S.A} {r : S.Id} (h : askIn S q = .answered a r) :
    r ∈ (S.registry S.default).map (·.id) :=
  Setting.askWith_registered h

end Cascade
