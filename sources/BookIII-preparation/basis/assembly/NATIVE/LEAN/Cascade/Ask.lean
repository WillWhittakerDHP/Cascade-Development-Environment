import Cascade.Answer.Polar
import Cascade.Answer.Which
import Cascade.Answer.Request
import Cascade.Answer.Standins
import Cascade.Answer.StandinCandidates
import Cascade.Answer.Organizations
import Cascade.Answer.Presentation
import Cascade.Answer.Joint
import Cascade.Answer.Relational

/-!
# Cascade.Ask — asking a question: `Cascade.ask`

`Cascade.ask : Ask → Reply` is the entry for answering a question.  The caller gives a typed
question; the entry chooses certified routes for its setting under the default resource policy,
and returns either an answer **proved correct for that setting**, together with the route that
produced it, or a refusal with every reason.

**Settings and their meanings.**  The settings of the public entry do not share one answer type or one semantics,
so `Ask` and `Reply` have one constructor per setting and a reply is always in its question's
setting (`ask_branch`).  No single cross-setting semantics is claimed.

| `Ask` constructor | answer | correct means | theorem |
|---|---|---|---|
| `polar` | `Verdict` | `semanticAnswer I q` | `ask_sound_polar` |
| `which` | the status of every description | `Answer.WhichCorrect` (exact, canonical) | `ask_sound_which` |
| `request` | `Verdict` | `Prep.rSemanticAnswer σ I r` for every extending `σ` | `ask_sound_request` |
| `standins` | `noAdmissible`, `determined a` (`yes`, `no` or `inapplicable`), or a witness completion per possible answer; every named endpoint a definite referent | `Answer.StandinCorrect` | `ask_sound_standins` |
| `standinCandidates` | the same, with the endpoint lists read as candidate sets | `Answer.StandinCandidatesCorrect` | `ask_sound_standinCandidates` |
| `orgs` | `Verdict` | `Cascade.Alternatives.semanticAnswerF` | `ask_sound_orgs` |
| `presentation` | `Verdict` | `Form.Pres.qVerdict` over all completions | `ask_sound_presentation` |
| `relational` | `Verdict` | `a.q.verdict a.family.denote`: the semantic verdict over the declared family of finite relational structures (`Answer.RelationalCorrect`) | `ask_sound_relational` |
| `joint` | `Verdict` | `Form.Joint.JInput.jVerdict`, with the supplied meanings within their contracts wherever they matter on the potential-admission stratum, and the verdict of every completion-relative reading of the domain slots (`Answer.JointAdequate`; the same for constraint lists that hold together under every reading, `Answer.jointAdequate_repackage`) | `ask_sound_joint` |

`noAdmissible` and `underdetermined` are answers.  A refusal (`Answer.Out.refused`) is a different
constructor (`Answer.Out.refused_ne_answered`): validation failed, or every registered route
declined, and the refusal lists each route tried with its reason.

**Resource policy.**  `AskPolicy.default` supplies finite, route-specific allowances (`AskPolicy`):
a state allowance for each frontier search a route runs (the frontier states it holds after one
variable step), a counted-work allowance, an allowance on the alternatives the stand-in routes
enumerate, and an allowance on the open tuples whose subsets the relational enumeration route
enumerates (`AskPolicy.openTuples`).  The counted-work allowance applies to the direct request route, to the two searches of
the polar closure route together (`Inquiry.closureRunW_done_ops`) and to the search of the polar
reference route (`Cascade.Frontier.Problem.runW_done_ops`); it is given to each of these routes
separately, not shared across the routes one question tries.  The allowances do not bound validation, grounding, ordering, the step that first exceeds an allowance, total work, or machine time; the counted-work allowance does not bound the searches of the other routes (`which`, mentioned descriptions, stand-ins, prepared requests, listed organizations), which the state allowance bounds search by search; the presentation and joint routes, and the
relational routes other than enumeration (`relational/listed`, `relational/extremal`), take no
allowance (`Form.Pres.askQ`, `Form.Joint.JInput.progress` and `Form.Joint.JInput.slotAdequacy` have
no policy parameter).  Stopping at an allowance is a refusal (`Decline.resource`, with the stage and
the allowance given), never an answer; the same question can be answered under a larger allowance.
`AskPolicy.strict` removes the reference fallbacks (`polarReference`, `whichReference`,
`requestPrepared`), so that only question-directed routes answer.  The fallbacks are kept by
default because a reference search can answer where the relevance closure stops
(`tests/CaseBank.lean`, Part C).
The state allowance also bounds each of the two searches of the prepared-closure request route.
`askWith` takes an explicit policy; `askUsing` takes explicit registries, for experts and tests.

**Routes.**  The default registries (`Answer.Registries.ofPolicy`) try, in order:

* polar — `polarOneDescription`, `polarUnaryQuantifier`, `polarQualified`, `polarMentioned`,
  `polarClosure`, then the `polarReference` fallback;
* which — `whichStatus`, then the `whichReference` fallback; request — `requestDirect`,
  `requestPreparedClosure`, then the `requestPrepared` fallback;
* stand-ins — `standinUnion`; stand-ins over candidate endpoints — `standinCandidates`;
  organizations — `listedOrganizations`; presentation — `presentationBoolean`; joint —
  `jointInquiry`, then `jointCompletionRelative`; relational — `relationalListed`,
  `relationalExtremal`, then `relationalEnumerated` under the open-tuple allowance.

`polarClosure` applies to every polar question on an input with an acyclic organization, so the
strict policy answers every validated polar question by a question-directed route unless an
allowance stops it.  The certified-locality route `polarSeparated` is not in the default polar
registry: its guard is a full search of the input, measured to cost as much as the reference search
or more; it is available through `Answer.Registries.withSeparated`.  Which classes of questions each route covers,
and which are gaps, is `Cascade.Answer.Coverage`.
-/

namespace Cascade
open Answer

/-- A question, tagged by its setting. -/
inductive Ask where
  | polar (a : PolarAsk)
  | which (a : WhichAsk)
  | request (a : RequestAsk)
  /-- a stand-in route question whose endpoint lists name definite referents -/
  | standins (n : Nat) (a : StandinAsk n)
  /-- a stand-in route question whose endpoint lists are sets of alternative candidates -/
  | standinCandidates (n : Nat) (a : StandinAsk n)
  | orgs (a : OrgsAsk)
  | presentation (a : PresentationAsk)
  | joint (a : JointAsk)
  /-- a polar question over a family of finite relational structures -/
  | relational (a : RelationalAsk)

/-- A reply, in the same setting as its question. -/
inductive Reply where
  | polar (o : Out RouteId Verdict)
  | which (o : Out RouteId WhichStatus)
  | request (o : Out RouteId Verdict)
  | standins (n : Nat) (o : Out RouteId (StandinAns n))
  | standinCandidates (n : Nat) (o : Out RouteId (StandinAns n))
  | orgs (o : Out RouteId Verdict)
  | presentation (o : Out RouteId Verdict)
  | joint (o : Out RouteId Verdict)
  | relational (o : Out RouteId Verdict)

/-- The resource policy of the entry (not to be confused with a report policy, `Cascade.Policy`). -/
structure AskPolicy where
  /-- the state allowance of every frontier search a route runs (frontier states held after one
  variable step) -/
  states : Nat
  /-- the counted-work allowance of the direct request route (`Combined.Public.publicT`), of the two
  frontier searches of the polar relevance closure (together), and of the polar reference search;
  each route receives it separately -/
  work : Nat
  /-- the most stand-in alternatives a stand-in route enumerates -/
  alternatives : Nat
  /-- whether the reference fallbacks (`polarReference`, `whichReference`, `requestPrepared`) are
  registered -/
  fallback : Bool
  /-- the most open tuples the relational enumeration route enumerates the subsets of -/
  openTuples : Nat
  deriving Repr, DecidableEq

/-- The default policy: finite allowances, reference fallback registered. -/
def AskPolicy.default : AskPolicy := ⟨100000, 1000000000, 64, true, 16⟩

/-- The strict policy: the same allowances, no reference fallback. -/
def AskPolicy.strict : AskPolicy := { AskPolicy.default with fallback := false }

namespace Answer

/-- One registry per setting. -/
structure Registries where
  polar : List (Route RouteId PolarAsk Verdict PolarCorrect)
  which : List (Route RouteId WhichAsk WhichStatus WhichCorrect)
  request : List (Route RouteId RequestAsk Verdict RequestCorrect)
  standins : (n : Nat) → List (Route RouteId (StandinAsk n) (StandinAns n) StandinCorrect)
  standinCandidates : (n : Nat) → List (Route RouteId (StandinAsk n) (StandinAns n) StandinCandidatesCorrect)
  orgs : List (Route RouteId OrgsAsk Verdict OrgsCorrect)
  presentation : List (Route RouteId PresentationAsk Verdict PresentationCorrect)
  joint : List (Route RouteId JointAsk Verdict JointAdequate)
  relational : List (Route RouteId RelationalAsk Verdict RelationalCorrect)

/-- The question-directed polar routes for free families, in order of precedence. -/
def polarFree (p : AskPolicy) : List (Route RouteId PolarAsk Verdict PolarCorrect) :=
  [oneDescriptionRoute, unaryQuantifierRoute, qualifiedRoute, mentionedRoute p.states]

/-- The question-directed polar routes, in order of precedence: the free-family routes, then the
relevance closure, which applies to every polar question. -/
def polarDirected (p : AskPolicy) : List (Route RouteId PolarAsk Verdict PolarCorrect) :=
  polarFree p ++ [closureRoute p.states p.work]

/-- **The registries of a policy.** -/
def Registries.ofPolicy (p : AskPolicy) : Registries where
  polar := polarDirected p ++ (if p.fallback then [referenceRoute p.states p.work] else [])
  which := [whichStatusRoute p.states] ++ (if p.fallback then [whichReferenceRoute p.states] else [])
  request := [requestDirectRoute p.work, preparedClosureRoute p.states] ++
    (if p.fallback then [requestPreparedRoute p.states] else [])
  standins := fun n => [standinUnionRoute n p.alternatives p.states]
  standinCandidates := fun n => [standinCandidatesRoute n p.alternatives p.states]
  orgs := [listedOrganizationsRoute p.states]
  presentation := [presentationBooleanRoute]
  joint := jointRoutes
  relational := relationalRoutes p.openTuples

/-- The expert registries that add the certified-locality route after the free-family routes,
before the relevance closure and the reference. -/
def Registries.withSeparated (p : AskPolicy) : Registries :=
  { Registries.ofPolicy p with
    polar := polarFree p ++ [separatedRoute p.states, closureRoute p.states p.work] ++
      (if p.fallback then [referenceRoute p.states p.work] else []) }

/-- **The entry over explicit registries** (expert and testing use). -/
def askUsing (R : Registries) : Ask → Reply
  | .polar a => .polar (dispatch validatePolar R.polar a)
  | .which a => .which (dispatch validateWhich R.which a)
  | .request a => .request (dispatch validateRequest R.request a)
  | .standins n a => .standins n (dispatch validateStandins (R.standins n) a)
  | .standinCandidates n a => .standinCandidates n (dispatch validateStandins (R.standinCandidates n) a)
  | .orgs a => .orgs (dispatch validateOrgs R.orgs a)
  | .presentation a => .presentation (dispatch validatePresentation R.presentation a)
  | .joint a => .joint (dispatch validateJoint R.joint a)
  | .relational a => .relational (dispatch validateRelational R.relational a)

end Answer

/-- The entry under an explicit policy. -/
def askWith (p : AskPolicy) (q : Ask) : Reply := Answer.askUsing (Answer.Registries.ofPolicy p) q

/-- **Ask a question.**  The default policy; certified routes; an answer with its route, or a
refusal with its reasons. -/
def ask (q : Ask) : Reply := askWith AskPolicy.default q

/-- The setting of a question and of a reply. -/
def Ask.setting : Ask → Setting
  | .polar _ => .polar | .which _ => .which | .request _ => .request | .standins _ _ => .standins
  | .standinCandidates _ _ => .standinCandidates
  | .orgs _ => .orgs | .presentation _ => .presentation | .joint _ => .joint
  | .relational _ => .relational

def Reply.setting : Reply → Setting
  | .polar _ => .polar | .which _ => .which | .request _ => .request | .standins _ _ => .standins
  | .standinCandidates _ _ => .standinCandidates
  | .orgs _ => .orgs | .presentation _ => .presentation | .joint _ => .joint
  | .relational _ => .relational

/-- **Typed branches.**  A reply is in the setting of its question; a `which` question never
receives a polar verdict. -/
theorem askUsing_branch (R : Answer.Registries) (q : Ask) : (Answer.askUsing R q).setting = q.setting := by
  cases q <;> rfl

theorem ask_branch (q : Ask) : (ask q).setting = q.setting := askUsing_branch _ q

/-! ## Soundness, branch by branch, for every registry -/

section
variable {R : Answer.Registries}

theorem askUsing_sound_polar {a : PolarAsk} {v : Verdict} {r : RouteId}
    (h : Answer.askUsing R (.polar a) = .polar (.answered v r)) : v = semanticAnswer a.I a.q := by
  simp only [Answer.askUsing, Reply.polar.injEq] at h
  exact (dispatch_sound h : PolarCorrect a v)

theorem askUsing_sound_which {a : WhichAsk} {st : WhichStatus} {r : RouteId}
    (h : Answer.askUsing R (.which a) = .which (.answered st r)) : WhichCorrect a st := by
  simp only [Answer.askUsing, Reply.which.injEq] at h; exact dispatch_sound h

theorem askUsing_sound_request {a : RequestAsk} {v : Verdict} {r : RouteId}
    (h : Answer.askUsing R (.request a) = .request (.answered v r)) : RequestCorrect a v := by
  simp only [Answer.askUsing, Reply.request.injEq] at h; exact dispatch_sound h

theorem askUsing_sound_standins {n : Nat} {a : StandinAsk n} {v : StandinAns n} {r : RouteId}
    (h : Answer.askUsing R (.standins n a) = .standins n (.answered v r)) : StandinCorrect a v := by
  simp only [Answer.askUsing, Reply.standins.injEq, heq_eq_eq, true_and] at h; exact dispatch_sound h

theorem askUsing_sound_standinCandidates {n : Nat} {a : StandinAsk n} {v : StandinAns n} {r : RouteId}
    (h : Answer.askUsing R (.standinCandidates n a) = .standinCandidates n (.answered v r)) :
    StandinCandidatesCorrect a v := by
  simp only [Answer.askUsing, Reply.standinCandidates.injEq, heq_eq_eq, true_and] at h; exact dispatch_sound h

theorem askUsing_sound_orgs {a : OrgsAsk} {v : Verdict} {r : RouteId}
    (h : Answer.askUsing R (.orgs a) = .orgs (.answered v r)) : OrgsCorrect a v := by
  simp only [Answer.askUsing, Reply.orgs.injEq] at h; exact dispatch_sound h

theorem askUsing_sound_presentation {a : PresentationAsk} {v : Verdict} {r : RouteId}
    (h : Answer.askUsing R (.presentation a) = .presentation (.answered v r)) :
    PresentationCorrect a v := by
  simp only [Answer.askUsing, Reply.presentation.injEq] at h; exact dispatch_sound h

theorem askUsing_sound_joint {a : JointAsk} {v : Verdict} {r : RouteId}
    (h : Answer.askUsing R (.joint a) = .joint (.answered v r)) : JointAdequate a v := by
  simp only [Answer.askUsing, Reply.joint.injEq] at h; exact dispatch_sound h

theorem askUsing_sound_relational {a : RelationalAsk} {v : Verdict} {r : RouteId}
    (h : Answer.askUsing R (.relational a) = .relational (.answered v r)) : RelationalCorrect a v := by
  simp only [Answer.askUsing, Reply.relational.injEq] at h; exact dispatch_sound h

end

/-! ## Soundness of `Cascade.ask` -/

theorem ask_sound_polar {a : PolarAsk} {v : Verdict} {r : RouteId}
    (h : ask (.polar a) = .polar (.answered v r)) : v = semanticAnswer a.I a.q :=
  askUsing_sound_polar h

theorem ask_sound_which {a : WhichAsk} {st : WhichStatus} {r : RouteId}
    (h : ask (.which a) = .which (.answered st r)) : WhichCorrect a st := askUsing_sound_which h

theorem ask_sound_request {a : RequestAsk} {v : Verdict} {r : RouteId}
    (h : ask (.request a) = .request (.answered v r)) : RequestCorrect a v :=
  askUsing_sound_request h

theorem ask_sound_standins {n : Nat} {a : StandinAsk n} {v : StandinAns n} {r : RouteId}
    (h : ask (.standins n a) = .standins n (.answered v r)) : StandinCorrect a v :=
  askUsing_sound_standins h

theorem ask_sound_standinCandidates {n : Nat} {a : StandinAsk n} {v : StandinAns n} {r : RouteId}
    (h : ask (.standinCandidates n a) = .standinCandidates n (.answered v r)) : StandinCandidatesCorrect a v :=
  askUsing_sound_standinCandidates h

theorem ask_sound_orgs {a : OrgsAsk} {v : Verdict} {r : RouteId}
    (h : ask (.orgs a) = .orgs (.answered v r)) : OrgsCorrect a v := askUsing_sound_orgs h

theorem ask_sound_presentation {a : PresentationAsk} {v : Verdict} {r : RouteId}
    (h : ask (.presentation a) = .presentation (.answered v r)) : PresentationCorrect a v :=
  askUsing_sound_presentation h

theorem ask_sound_joint {a : JointAsk} {v : Verdict} {r : RouteId}
    (h : ask (.joint a) = .joint (.answered v r)) : JointAdequate a v := askUsing_sound_joint h

/-- **Relational questions**: every answer is the semantic verdict over the declared family. -/
theorem ask_sound_relational {a : RelationalAsk} {v : Verdict} {r : RouteId}
    (h : ask (.relational a) = .relational (.answered v r)) :
    v = a.q.verdict a.family.denote := askUsing_sound_relational h

/-! ## Joint questions: exactly the adequate ones; equivalent presentations alike

Adequacy (`JointAdequate`) is the same for equivalent constraint lists
(`Cascade.Answer.jointAdequate_repackage`).  Whether `ask` answers also requires the supplies the
question needs (`Form.Joint.JInput.NeededSupplied`): a meaning and a contract that instantiate at
every slot instance essential for the question or for admission on the potential-admission
stratum, type content for the memberships they read, and the needs that come from no slot.  An
instance that is only written — in a tautology, a repeated conjunct, an equivalent grouping — is
never asked for.  So equivalent constraint lists that are equally well formed and equally
interpreted outside the slots receive the same answer, or refusals of the same kind
(`ask_joint_repackage`).  The needs that come from no slot (type content and role bindings of the
question and the constraints) are judged as written, and malformed input is refused: an equivalent
list can be refused on either account (`Form.JointPotentialDemo.membership_written_form`,
`Form.JointPotentialDemo.malformed_written_form`). -/

/-- **`ask` answers a joint question iff its needed supplies are in place and it has an adequate
answer.** -/
theorem ask_joint_answers_iff (a : JointAsk) :
    (∃ v r, ask (.joint a) = .joint (.answered v r)) ↔ a.J.NeededSupplied a.q ∧ ∃ v, JointAdequate a v := by
  rw [← jointRoutes_answers_iff]
  simp [ask, askWith, Answer.askUsing, Answer.Registries.ofPolicy]

/-- **What `ask` replies to a joint question**: an answer `v` exactly when the completion-relative
analysis is adequate with `v`; otherwise a refusal that records, for the completion-relative route,
the decline of the analysis's outcome (validation failures are the analysis's `malformed`). -/
theorem ask_joint_reply (a : JointAsk) :
    (∀ v, (∃ r, ask (.joint a) = .joint (.answered v r)) ↔ a.J.slotAdequacy a.q = .adequate v) ∧
    (validateJoint a = none → ∀ rf, ask (.joint a) = .joint (.refused rf) →
      ∃ d, rf = .allDeclined [(.jointInquiry, d), (.jointCompletionRelative, jointSlotsDecline (a.J.slotAdequacy a.q))]) := by
  have e : ask (.joint a) = .joint (dispatch validateJoint jointRoutes a) := rfl
  simp only [e, Reply.joint.injEq]
  exact jointRoutes_reply a

/-- **Equivalent constraint lists are answered alike by `ask`**, when they are equally well formed
and equally interpreted outside the slots: one is answered with `v` iff the other is, and the
analyses behind the replies are of the same kind — a refusal of the same kind, with the same culprits, contested answers and latitude as sets (`Form.Joint.JInput.slotAdequacy_repackage`).  Which route
answers may differ; the verdict may not. -/
theorem ask_joint_repackage (J : Form.Joint.JInput) (q : Form.Joint.JQ) {cs : List Form.Joint.JF}
    (h : J.ConsEquiv cs) (hwf : ({ J with constraints := cs } : Form.Joint.JInput).wf = J.wf)
    (hns : ({ J with constraints := cs } : Form.Joint.JInput).nonSlotNeeds q = [] ↔ J.nonSlotNeeds q = []) :
    (∀ v, (∃ r, ask (.joint ⟨{ J with constraints := cs }, q⟩) = .joint (.answered v r)) ↔
      (∃ r, ask (.joint ⟨J, q⟩) = .joint (.answered v r))) ∧
    (({ J with constraints := cs } : Form.Joint.JInput).slotAdequacy q).kind = (J.slotAdequacy q).kind := by
  have e : ∀ a, ask (.joint a) = .joint (dispatch validateJoint jointRoutes a) := fun _ => rfl
  simp only [e, Reply.joint.injEq]
  exact jointRoutes_repackage J q h hwf hns

/-! ## Order and policy change no answer where the meaning is functional -/

/-- Any two registries that both answer a polar question give the same verdict. -/
theorem polar_answers_agree {R R' : Answer.Registries} {a : PolarAsk} {v w : Verdict} {r r' : RouteId}
    (h : Answer.askUsing R (.polar a) = .polar (.answered v r))
    (h' : Answer.askUsing R' (.polar a) = .polar (.answered w r')) : v = w := by
  rw [askUsing_sound_polar h, askUsing_sound_polar h']

/-- Any two policies that both answer a `which` question give the same status list. -/
theorem which_answers_agree {R R' : Answer.Registries} {a : WhichAsk} {s t : WhichStatus}
    {r r' : RouteId} (h : Answer.askUsing R (.which a) = .which (.answered s r))
    (h' : Answer.askUsing R' (.which a) = .which (.answered t r')) : s = t :=
  whichCorrect_functional a s t (askUsing_sound_which h) (askUsing_sound_which h')

/-- The strict policy registers no reference fallback. -/
theorem strict_no_fallback :
    ((Answer.Registries.ofPolicy AskPolicy.strict).polar.map (·.id)).all (!·.isFallback) = true ∧
    ((Answer.Registries.ofPolicy AskPolicy.strict).request.map (·.id)).all (!·.isFallback) = true := by
  decide

/-- The strict policy registers no fallback among its polar routes (decided over the actual
registry, whatever routes it holds). -/
theorem strict_polar_directed :
    (Answer.Registries.ofPolicy AskPolicy.strict).polar.all (fun rt => !rt.id.isFallback) = true := by
  decide

/-- Every polar reply of the strict policy that answers was answered by a question-directed route.
(`strict_which_answer_directed` and `strict_request_answer_directed` are the same for the other two
settings that have a reference fallback; no route of any other setting is a fallback.) -/
theorem strict_answer_directed {a : PolarAsk} {v : Verdict} {r : RouteId}
    (h : askWith AskPolicy.strict (.polar a) = .polar (.answered v r)) : r.isFallback = false := by
  simp only [askWith, Answer.askUsing, Reply.polar.injEq] at h
  obtain ⟨rt, hm, hid, -, -⟩ := dispatch_inherits h
  subst hid
  simpa using List.all_eq_true.mp strict_polar_directed rt hm

/-- Every `which` reply of the strict policy that answers was answered by a question-directed route. -/
theorem strict_which_answer_directed {a : WhichAsk} {s : WhichStatus} {r : RouteId}
    (h : askWith AskPolicy.strict (.which a) = .which (.answered s r)) : r.isFallback = false := by
  simp only [askWith, Answer.askUsing, Reply.which.injEq] at h
  obtain ⟨rt, hm, hid, -, -⟩ := dispatch_inherits h
  subst hid
  have hw : (Answer.Registries.ofPolicy AskPolicy.strict).which.all (fun rt => !rt.id.isFallback) = true := by
    decide
  simpa using List.all_eq_true.mp hw rt hm

/-- Every request reply of the strict policy that answers was answered by a question-directed route. -/
theorem strict_request_answer_directed {a : RequestAsk} {v : Verdict} {r : RouteId}
    (h : askWith AskPolicy.strict (.request a) = .request (.answered v r)) : r.isFallback = false := by
  simp only [askWith, Answer.askUsing, Reply.request.injEq] at h
  obtain ⟨rt, hm, hid, -, -⟩ := dispatch_inherits h
  subst hid
  have hw : (Answer.Registries.ofPolicy AskPolicy.strict).request.all (fun rt => !rt.id.isFallback) = true := by
    decide
  simpa using List.all_eq_true.mp hw rt hm

end Cascade
