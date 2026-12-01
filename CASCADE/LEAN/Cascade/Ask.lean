import Cascade.Answer.Polar
import Cascade.Answer.Which
import Cascade.Answer.Request
import Cascade.Answer.Standins
import Cascade.Answer.StandinCandidates
import Cascade.Answer.Organizations
import Cascade.Answer.Presentation
import Cascade.Answer.Joint
import Cascade.Answer.Relational
import Cascade.Answer.LeafClaim
import Cascade.Answer.Split
import Cascade.Answer.Tree
import Cascade.Answer.Supplied

/-!
# Cascade.Ask — asking a question: `Cascade.ask`

`Cascade.ask : Ask → Reply` is the entry for answering a question with the settings of both books.  The
caller gives a typed question; the entry asks it of its setting under the default resource policy, and
returns either an answer **proved correct for that setting**, together with the route that produced it,
or a refusal with every reason.

**One asking path.**  Each setting is a value (`Cascade.Answer.Setting`): its questions, answers,
correctness relation, route identifiers, resource policy, validation and registries.  Book I declares
`Setting.presentation`, `Setting.leafClaim`, `Setting.split`, `Setting.joint`, `Setting.relational`,
`Setting.supplied` and `Setting.tree` (a family indexed by the types of values and answers, composed
here at natural numbers); the settings over interpreted
organizations are `Setting.polar`, `Setting.which`, `Setting.request`, `Setting.standins n`,
`Setting.standinCandidates n` and `Setting.orgs`.  This module composes them: `AskSetting` pairs a
setting value with the part of the entry's policy it reads (and the proof that the default policy
gives the setting's own default) and with its coverage account, and every branch of `askWith` is the
generic entry of its setting — `ask (.polar a) = .polar (askIn Setting.polar a)` (`ask_polar`), and so
on.  The soundness theorems below are corollaries of `Setting.askWith_sound`, which holds for every
setting value; a setting that is not composed here is asked with `Cascade.askIn` directly.

**Settings and their meanings.**  The settings do not share one answer type or one semantics, so `Ask`
and `Reply` have one constructor per setting and a reply is always in its question's setting
(`ask_branch`).  No single cross-setting semantics is claimed.

| `Ask` constructor | answer | correct means | theorem |
|---|---|---|---|
| `polar` | `Verdict` | `semanticAnswer I q` | `ask_sound_polar` |
| `which` | the status of every description | `Answer.WhichCorrect` (exact, canonical) | `ask_sound_which` |
| `request` | `Verdict` | `Prep.rSemanticAnswer σ I r` for every extending `σ` | `ask_sound_request` |
| `standins` | `noAdmissible`, `determined a` (`yes`, `no` or `inapplicable`), or a witness completion per possible answer; every named endpoint a definite referent | `Answer.StandinCorrect` | `ask_sound_standins` |
| `standinCandidates` | the same, with the endpoint lists read as candidate sets | `Answer.StandinCandidatesCorrect` | `ask_sound_standinCandidates` |
| `orgs` | `Verdict` | `Cascade.Alternatives.semanticAnswerF` | `ask_sound_orgs` |
| `presentation` | `Verdict` | `Form.Pres.qVerdict` over all completions | `ask_sound_presentation` |
| `leafClaim` | `Verdict` | the verdict of the presupposing leaf question over all completions (`Answer.LeafClaimCorrect`) | `ask_sound_leafClaim` |
| `split` | `Verdict` | `Form.Pres.qVerdict` of the route atom over all completions; the split changes where the work lies, not the answer (`Answer.SplitCorrect`) | `ask_sound_split` |
| `relational` | `Verdict` | `a.q.verdict a.family.denote`: the semantic verdict over the declared family of finite relational structures (`Answer.RelationalCorrect`) | `ask_sound_relational` |
| `supplied` | `Verdict` | the semantic verdict over the declared family of suppliers of the structural relations (`Answer.SuppliedCorrect`) | `ask_sound_supplied` |
| `tree` | a guarded verdict with answers numbered | agreement with the verdict over the explicit joint family of the tree (`TreeFamily.NodeQuestion.Correct`) | `ask_sound_tree` |
| `joint` | `Verdict` | `Form.Joint.JInput.jVerdict`, with the supplied meanings within their contracts wherever they matter on the potential-admission stratum, and the verdict of every completion-relative reading of the domain slots (`Answer.JointAdequate`; the same for constraint lists that hold together under every reading, `Answer.jointAdequate_repackage`) | `ask_sound_joint` |

`noAdmissible` and `underdetermined` are answers.  A refusal (`Answer.Out.refused`) is a different
constructor (`Answer.Out.refused_ne_answered`): validation failed, or every registered route declined,
and the refusal lists each route tried with its reason.  Every question is answered or refused as the
account of its setting says (`AskSetting.reply`): on every validated class of the library's settings
but one, the reply is an answer (the classes whose route never declines, `AskSetting.answered_reply`) or
an answer or a refusal in which the covering route's reason is an allowance or a missing or defective
supply (`AskSetting.supported_reply`).  The exception is a named gap: leaf claims whose body is neither
positive existential nor universal over a positive existential matrix, refused as unsupported.

**Resource policy.**  `AskPolicy` extends the policies of the settings: `Answer.SearchPolicy` (the
settings over organizations), `Answer.RelationalPolicy` (relational enumeration) and
`Answer.SuppliedPolicy` (the supplied setting, whose state allowance is the shared `states`); the
presentation, leaf-claim, split, joint and tree settings take no policy.  `AskPolicy.default` supplies finite, route-specific allowances: a state
allowance for each frontier search a route runs (the frontier states it holds after one variable step),
a counted-work allowance, an allowance on the alternatives the stand-in routes enumerate, and an
allowance on the open tuples whose subsets the relational enumeration route enumerates
(`RelationalPolicy.openTuples`), and an allowance on the relevant open entries of an interval of suppliers
(`SuppliedPolicy.openEntries`).  The counted-work allowance applies to the direct request route, to the two
searches of the polar closure route together (`Inquiry.closureRunW_done_ops`) and to the search of the
polar reference route (`Cascade.Frontier.Problem.runW_done_ops`); it is given to each of these routes
separately, not shared across the routes one question tries.  The allowances do not bound validation,
grounding, ordering, the step that first exceeds an allowance, total work, or machine time; the
counted-work allowance does not bound the searches of the other routes (`which`, mentioned descriptions,
stand-ins, prepared requests, listed organizations, supplied structural relations), which the state
allowance bounds search by search; the presentation, leaf-claim, split, joint and tree routes, and the
relational routes other than enumeration (`relational/listed`, `relational/extremal`,
`relational/implication`), take no allowance.  Stopping at an allowance is a refusal
(`Decline.resource`, with the stage and the allowance given), never an answer; the same question can be
answered under a larger allowance.  `AskPolicy.strict` removes the reference fallbacks (`polar/reference`,
`which/reference`, `request/prepared`), so that only question-directed routes answer.  The fallbacks are
kept by default because a reference search can answer where the relevance closure stops
(`tests/CaseBank.lean`, Part C).  The state allowance also bounds each of the two searches of the
prepared-closure request route.  `AskPolicy.withSeparated` registers the certified-locality route
`polar/separated-component` before the relevance closure; its guard is a full search of the input,
measured to cost as much as the reference search or more, so the default does not.  `askWith` takes an
explicit policy.

**Routes.**  Under the default policy the registries try, in order:

* polar — `polar/one-description`, `polar/unary-quantifier`, `polar/qualified-quantifier`,
  `polar/mentioned-descriptions`, `polar/relevance-closure`, then the `polar/reference` fallback;
* which — `which/status`, then the `which/reference` fallback; request — `request/direct`,
  `request/prepared-closure`, then the `request/prepared` fallback;
* stand-ins — `standins/union`; stand-ins over candidate endpoints — `standins/candidates`;
  organizations — `orgs/listed`; presentation — `presentation/boolean`; leaf claims — `leaf/extremal`;
  route questions through a split — `split/inside`, then `split/whole`; joint — `joint/progress`, then
  `joint/completion-relative`; relational — `relational/listed`, `relational/extremal`,
  `relational/implication`, then `relational/enumerated` under the open-tuple allowance; supplied
  structural relations — `supplied/evaluator`; tree families — `tree/local-field`.

`polar/relevance-closure` applies to every polar question on an input with an acyclic organization, so
the strict policy answers every validated polar question by a question-directed route unless an
allowance stops it.  Which classes of questions each route covers is the account of each setting,
tabulated in `Cascade.Answer.Coverage`.
-/

namespace Cascade
open Answer

/-- **The resource policy of the entry** (not to be confused with a report policy, `Cascade.Policy`):
the policy of the settings over organizations, the policy of the relational setting and the policy of
the supplied setting, whose state allowance is the shared `states`. -/
structure AskPolicy extends SearchPolicy, RelationalPolicy, SuppliedPolicy
  deriving Repr, DecidableEq

/-- The default policy: the defaults of the settings. -/
def AskPolicy.default : AskPolicy := { SearchPolicy.default, RelationalPolicy.default, SuppliedPolicy.default with }

/-- The strict policy: the same allowances, no reference fallback. -/
def AskPolicy.strict : AskPolicy := { AskPolicy.default with fallback := false }

/-- The default allowances with the certified-locality route registered. -/
def AskPolicy.withSeparated : AskPolicy := { AskPolicy.default with separated := true }

/-- **A setting of `Cascade.ask`**: a setting value, the part of the entry's policy it reads, the proof
that the entry's default policy gives the setting's own default, and the setting's account. -/
structure AskSetting where
  setting : Setting
  policy : AskPolicy → setting.Policy
  policy_default : policy AskPolicy.default = setting.default
  account : setting.Account

namespace AskSetting

/-- Ask a question of the setting under the entry's policy. -/
def ask (e : AskSetting) (p : AskPolicy) (q : e.setting.Q) : Out e.setting.Id e.setting.A :=
  e.setting.askWith (e.policy p) q

/-- Under the default policy, the generic entry. -/
theorem ask_default (e : AskSetting) (q : e.setting.Q) : e.ask AskPolicy.default q = askIn e.setting q := by
  simp only [ask, askIn, e.policy_default]

/-- **Every question is answered or refused as the account of its setting says.** -/
theorem reply (e : AskSetting) (p : AskPolicy) (q : e.setting.Q) :
    (e.account.claim (e.account.classify q)).Reply (e.policy p) q :=
  e.account.reply _ q

/-- **A question of an answered or covered class is answered, or refused with its covering route's
reason an allowance or a missing or defective supply.** -/
theorem supported_reply (e : AskSetting) (p : AskPolicy) {q : e.setting.Q} (h : e.account.Supported q) :
    ∃ r, (e.ask p q).CoveredBy r :=
  e.account.supported_reply h _

/-- **A question of an answered class is answered**, under every policy. -/
theorem answered_reply (e : AskSetting) (p : AskPolicy) {q : e.setting.Q} (h : e.account.Answered q) :
    ∃ a r, e.ask p q = .answered a r :=
  e.account.answered_reply h _

@[reducible] def polar : AskSetting := ⟨Setting.polar, (·.toSearchPolicy), rfl, .polar⟩
@[reducible] def which : AskSetting := ⟨Setting.which, (·.toSearchPolicy), rfl, .which⟩
@[reducible] def request : AskSetting := ⟨Setting.request, (·.toSearchPolicy), rfl, .request⟩
@[reducible] def standins (n : Nat) : AskSetting :=
  ⟨Setting.standins n, (·.toSearchPolicy), rfl, .standins n⟩
@[reducible] def standinCandidates (n : Nat) : AskSetting :=
  ⟨Setting.standinCandidates n, (·.toSearchPolicy), rfl, .standinCandidates n⟩
@[reducible] def orgs : AskSetting := ⟨Setting.orgs, (·.toSearchPolicy), rfl, .orgs⟩
@[reducible] def presentation : AskSetting := ⟨Setting.presentation, fun _ => (), rfl, .presentation⟩
@[reducible] def leafClaim : AskSetting := ⟨Setting.leafClaim, fun _ => (), rfl, .leafClaim⟩
@[reducible] def split : AskSetting := ⟨Setting.split, fun _ => (), rfl, .split⟩
@[reducible] def joint : AskSetting := ⟨Setting.joint, fun _ => (), rfl, .joint⟩
@[reducible] def relational : AskSetting :=
  ⟨Setting.relational, (·.toRelationalPolicy), rfl, .relational⟩
@[reducible] def supplied : AskSetting :=
  ⟨Setting.supplied, (·.toSuppliedPolicy), rfl, .supplied⟩
@[reducible] def tree : AskSetting := ⟨Setting.tree ℕ ℕ, fun _ => (), rfl, .tree ℕ ℕ⟩

/-- **The settings of `Cascade.ask`**, in table order.  The stand-in settings are families indexed by
the number of slots; they are listed at size `0`, since their identifiers, route information, policy and
classes do not depend on the size.  The tree setting is composed at natural numbers (values and
answers numbered). -/
def all : List AskSetting :=
  [polar, which, request, standins 0, standinCandidates 0, orgs, presentation, leafClaim, split, joint,
   relational, supplied, tree]

end AskSetting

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
  /-- a question quantifying over the unnamed leaves of declared holders of a presentation -/
  | leafClaim (a : LeafClaimAsk)
  /-- a route question over a presentation, asked through a split of its holders -/
  | split (a : SplitAsk)
  | joint (a : JointAsk)
  /-- a polar question over a family of finite relational structures -/
  | relational (a : RelationalAsk)
  /-- a reference question over a declared family of suppliers of the structural relations -/
  | supplied (a : SuppliedAsk)
  /-- a question about one node of a tree-structured family, values and answers numbered -/
  | tree (a : TreeFamily.NodeQuestion ℕ ℕ)

/-- A reply, in the same setting as its question, naming routes by that setting's identifiers. -/
inductive Reply where
  | polar (o : Out PolarRoute Verdict)
  | which (o : Out WhichRoute WhichStatus)
  | request (o : Out RequestRoute Verdict)
  | standins (n : Nat) (o : Out StandinRoute (StandinAns n))
  | standinCandidates (n : Nat) (o : Out StandinCandidatesRoute (StandinAns n))
  | orgs (o : Out OrgsRoute Verdict)
  | presentation (o : Out PresentationRoute Verdict)
  | leafClaim (o : Out LeafClaimRoute Verdict)
  | split (o : Out SplitRoute Verdict)
  | joint (o : Out JointRoute Verdict)
  | relational (o : Out RelationalRoute Verdict)
  | supplied (o : Out SuppliedRoute Verdict)
  | tree (o : Out TreeRoute (Listed.Verdict ℕ))

/-- **The entry under an explicit policy**: each question asked of its setting. -/
def askWith (p : AskPolicy) : Ask → Reply
  | .polar a => .polar (AskSetting.polar.ask p a)
  | .which a => .which (AskSetting.which.ask p a)
  | .request a => .request (AskSetting.request.ask p a)
  | .standins n a => .standins n ((AskSetting.standins n).ask p a)
  | .standinCandidates n a => .standinCandidates n ((AskSetting.standinCandidates n).ask p a)
  | .orgs a => .orgs (AskSetting.orgs.ask p a)
  | .presentation a => .presentation (AskSetting.presentation.ask p a)
  | .leafClaim a => .leafClaim (AskSetting.leafClaim.ask p a)
  | .split a => .split (AskSetting.split.ask p a)
  | .joint a => .joint (AskSetting.joint.ask p a)
  | .relational a => .relational (AskSetting.relational.ask p a)
  | .supplied a => .supplied (AskSetting.supplied.ask p a)
  | .tree a => .tree (AskSetting.tree.ask p a)

/-- **Ask a question.**  The default policy; certified routes; an answer with its route, or a
refusal with its reasons. -/
def ask (q : Ask) : Reply := askWith AskPolicy.default q

/-! ## One asking path: each branch is the generic entry of its setting -/

theorem ask_polar (a : PolarAsk) : ask (.polar a) = .polar (askIn Setting.polar a) := rfl
theorem ask_which (a : WhichAsk) : ask (.which a) = .which (askIn Setting.which a) := rfl
theorem ask_request (a : RequestAsk) : ask (.request a) = .request (askIn Setting.request a) := rfl
theorem ask_standins (n : Nat) (a : StandinAsk n) :
    ask (.standins n a) = .standins n (askIn (Setting.standins n) a) := rfl
theorem ask_standinCandidates (n : Nat) (a : StandinAsk n) :
    ask (.standinCandidates n a) = .standinCandidates n (askIn (Setting.standinCandidates n) a) := rfl
theorem ask_orgs (a : OrgsAsk) : ask (.orgs a) = .orgs (askIn Setting.orgs a) := rfl
theorem ask_presentation (a : PresentationAsk) :
    ask (.presentation a) = .presentation (askIn Setting.presentation a) := rfl
theorem ask_joint (a : JointAsk) : ask (.joint a) = .joint (askIn Setting.joint a) := rfl
theorem ask_relational (a : RelationalAsk) :
    ask (.relational a) = .relational (askIn Setting.relational a) := rfl
theorem ask_leafClaim (a : LeafClaimAsk) : ask (.leafClaim a) = .leafClaim (askIn Setting.leafClaim a) := rfl
theorem ask_split (a : SplitAsk) : ask (.split a) = .split (askIn Setting.split a) := rfl
theorem ask_supplied (a : SuppliedAsk) : ask (.supplied a) = .supplied (askIn Setting.supplied a) := rfl
theorem ask_tree (a : TreeFamily.NodeQuestion ℕ ℕ) : ask (.tree a) = .tree (askIn (Setting.tree ℕ ℕ) a) := rfl

/-- The setting of a question. -/
def Ask.setting : Ask → AskSetting
  | .polar _ => .polar | .which _ => .which | .request _ => .request
  | .standins n _ => .standins n | .standinCandidates n _ => .standinCandidates n
  | .orgs _ => .orgs | .presentation _ => .presentation | .leafClaim _ => .leafClaim | .split _ => .split
  | .joint _ => .joint | .relational _ => .relational | .supplied _ => .supplied | .tree _ => .tree

/-- The setting of a reply. -/
def Reply.setting : Reply → AskSetting
  | .polar _ => .polar | .which _ => .which | .request _ => .request
  | .standins n _ => .standins n | .standinCandidates n _ => .standinCandidates n
  | .orgs _ => .orgs | .presentation _ => .presentation | .leafClaim _ => .leafClaim | .split _ => .split
  | .joint _ => .joint | .relational _ => .relational | .supplied _ => .supplied | .tree _ => .tree

/-- **Typed branches.**  A reply is in the setting of its question; a `which` question never
receives a polar verdict. -/
theorem askWith_branch (p : AskPolicy) (q : Ask) : (askWith p q).setting = q.setting := by
  cases q <;> rfl

theorem ask_branch (q : Ask) : (ask q).setting = q.setting := askWith_branch _ q

/-! ## Soundness, branch by branch, for every policy -/

section
variable {p : AskPolicy}

theorem askWith_sound_polar {a : PolarAsk} {v : Verdict} {r : PolarRoute}
    (h : askWith p (.polar a) = .polar (.answered v r)) : v = semanticAnswer a.I a.q :=
  Setting.askWith_sound (S := Setting.polar) (Reply.polar.inj h)

theorem askWith_sound_which {a : WhichAsk} {st : WhichStatus} {r : WhichRoute}
    (h : askWith p (.which a) = .which (.answered st r)) : WhichCorrect a st :=
  Setting.askWith_sound (S := Setting.which) (Reply.which.inj h)

theorem askWith_sound_request {a : RequestAsk} {v : Verdict} {r : RequestRoute}
    (h : askWith p (.request a) = .request (.answered v r)) : RequestCorrect a v :=
  Setting.askWith_sound (S := Setting.request) (Reply.request.inj h)

theorem askWith_sound_standins {n : Nat} {a : StandinAsk n} {v : StandinAns n} {r : StandinRoute}
    (h : askWith p (.standins n a) = .standins n (.answered v r)) : StandinCorrect a v :=
  Setting.askWith_sound (S := Setting.standins n) (eq_of_heq (Reply.standins.inj h).2)

theorem askWith_sound_standinCandidates {n : Nat} {a : StandinAsk n} {v : StandinAns n}
    {r : StandinCandidatesRoute}
    (h : askWith p (.standinCandidates n a) = .standinCandidates n (.answered v r)) :
    StandinCandidatesCorrect a v :=
  Setting.askWith_sound (S := Setting.standinCandidates n) (eq_of_heq (Reply.standinCandidates.inj h).2)

theorem askWith_sound_orgs {a : OrgsAsk} {v : Verdict} {r : OrgsRoute}
    (h : askWith p (.orgs a) = .orgs (.answered v r)) : OrgsCorrect a v :=
  Setting.askWith_sound (S := Setting.orgs) (Reply.orgs.inj h)

theorem askWith_sound_presentation {a : PresentationAsk} {v : Verdict} {r : PresentationRoute}
    (h : askWith p (.presentation a) = .presentation (.answered v r)) : PresentationCorrect a v :=
  Setting.askWith_sound (S := Setting.presentation) (Reply.presentation.inj h)

theorem askWith_sound_joint {a : JointAsk} {v : Verdict} {r : JointRoute}
    (h : askWith p (.joint a) = .joint (.answered v r)) : JointAdequate a v :=
  Setting.askWith_sound (S := Setting.joint) (Reply.joint.inj h)

theorem askWith_sound_relational {a : RelationalAsk} {v : Verdict} {r : RelationalRoute}
    (h : askWith p (.relational a) = .relational (.answered v r)) : RelationalCorrect a v :=
  Setting.askWith_sound (S := Setting.relational) (Reply.relational.inj h)

theorem askWith_sound_leafClaim {a : LeafClaimAsk} {v : Verdict} {r : LeafClaimRoute}
    (h : askWith p (.leafClaim a) = .leafClaim (.answered v r)) : LeafClaimCorrect a v :=
  Setting.askWith_sound (S := Setting.leafClaim) (Reply.leafClaim.inj h)

theorem askWith_sound_split {a : SplitAsk} {v : Verdict} {r : SplitRoute}
    (h : askWith p (.split a) = .split (.answered v r)) : SplitCorrect a v :=
  Setting.askWith_sound (S := Setting.split) (Reply.split.inj h)

theorem askWith_sound_supplied {a : SuppliedAsk} {v : Verdict} {r : SuppliedRoute}
    (h : askWith p (.supplied a) = .supplied (.answered v r)) : SuppliedCorrect a v :=
  Setting.askWith_sound (S := Setting.supplied) (Reply.supplied.inj h)

theorem askWith_sound_tree {a : TreeFamily.NodeQuestion ℕ ℕ} {v : Listed.Verdict ℕ} {r : TreeRoute}
    (h : askWith p (.tree a) = .tree (.answered v r)) : a.Correct v :=
  Setting.askWith_sound (S := Setting.tree ℕ ℕ) (Reply.tree.inj h)

end

/-! ## Soundness of `Cascade.ask` -/

theorem ask_sound_polar {a : PolarAsk} {v : Verdict} {r : PolarRoute}
    (h : ask (.polar a) = .polar (.answered v r)) : v = semanticAnswer a.I a.q :=
  askWith_sound_polar h

theorem ask_sound_which {a : WhichAsk} {st : WhichStatus} {r : WhichRoute}
    (h : ask (.which a) = .which (.answered st r)) : WhichCorrect a st := askWith_sound_which h

theorem ask_sound_request {a : RequestAsk} {v : Verdict} {r : RequestRoute}
    (h : ask (.request a) = .request (.answered v r)) : RequestCorrect a v :=
  askWith_sound_request h

theorem ask_sound_standins {n : Nat} {a : StandinAsk n} {v : StandinAns n} {r : StandinRoute}
    (h : ask (.standins n a) = .standins n (.answered v r)) : StandinCorrect a v :=
  askWith_sound_standins h

theorem ask_sound_standinCandidates {n : Nat} {a : StandinAsk n} {v : StandinAns n}
    {r : StandinCandidatesRoute}
    (h : ask (.standinCandidates n a) = .standinCandidates n (.answered v r)) : StandinCandidatesCorrect a v :=
  askWith_sound_standinCandidates h

theorem ask_sound_orgs {a : OrgsAsk} {v : Verdict} {r : OrgsRoute}
    (h : ask (.orgs a) = .orgs (.answered v r)) : OrgsCorrect a v := askWith_sound_orgs h

theorem ask_sound_presentation {a : PresentationAsk} {v : Verdict} {r : PresentationRoute}
    (h : ask (.presentation a) = .presentation (.answered v r)) : PresentationCorrect a v :=
  askWith_sound_presentation h

theorem ask_sound_joint {a : JointAsk} {v : Verdict} {r : JointRoute}
    (h : ask (.joint a) = .joint (.answered v r)) : JointAdequate a v := askWith_sound_joint h

/-- **Relational questions**: every answer is the semantic verdict over the declared family. -/
theorem ask_sound_relational {a : RelationalAsk} {v : Verdict} {r : RelationalRoute}
    (h : ask (.relational a) = .relational (.answered v r)) :
    v = a.q.verdict a.family.denote := askWith_sound_relational h

/-- **Leaf questions**: every answer is the verdict of the presupposing question over all
completions. -/
theorem ask_sound_leafClaim {a : LeafClaimAsk} {v : Verdict} {r : LeafClaimRoute}
    (h : ask (.leafClaim a) = .leafClaim (.answered v r)) :
    v = (Form.LeafClaim.PQ.presupposing a.presup a.claim).verdict a.P := askWith_sound_leafClaim h

/-- **Route questions through a split**: every answer is the verdict of the route atom over all
completions, whatever the split. -/
theorem ask_sound_split {a : SplitAsk} {v : Verdict} {r : SplitRoute}
    (h : ask (.split a) = .split (.answered v r)) :
    v = a.R.qVerdict .tt (.atom (.route a.S a.T a.ℓ)) := askWith_sound_split h

/-- **Reference questions over declared suppliers**: every answer is the semantic verdict over the
family's suppliers. -/
theorem ask_sound_supplied {a : SuppliedAsk} {v : Verdict} {r : SuppliedRoute}
    (h : ask (.supplied a) = .supplied (.answered v r)) :
    v = Reference.semanticAnswerOver a.family.denote a.input a.q := askWith_sound_supplied h

/-- **Questions about one node of a tree family**: every answer agrees with the verdict over the
explicit joint family. -/
theorem ask_sound_tree {a : TreeFamily.NodeQuestion ℕ ℕ} {v : Listed.Verdict ℕ} {r : TreeRoute}
    (h : ask (.tree a) = .tree (.answered v r)) : a.Correct v := askWith_sound_tree h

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
  have e : ∀ v r, ask (.joint a) = .joint (.answered v r) ↔
      dispatch validateJoint jointRoutes a = .answered v r := fun v r => by
    simp only [ask, askWith, Reply.joint.injEq]; rfl
  simp only [e]

/-- **What `ask` replies to a joint question**: an answer `v` exactly when the completion-relative
analysis is adequate with `v`; otherwise a refusal that records, for the completion-relative route,
the decline of the analysis's outcome (validation failures are the analysis's `malformed`). -/
theorem ask_joint_reply (a : JointAsk) :
    (∀ v, (∃ r, ask (.joint a) = .joint (.answered v r)) ↔ a.J.slotAdequacy a.q = .adequate v) ∧
    (validateJoint a = none → ∀ rf, ask (.joint a) = .joint (.refused rf) →
      ∃ d, rf = .allDeclined [(.progress, d), (.completionRelative, jointSlotsDecline (a.J.slotAdequacy a.q))]) := by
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

/-- Any two policies that both answer a polar question give the same verdict. -/
theorem polar_answers_agree {p p' : AskPolicy} {a : PolarAsk} {v w : Verdict} {r r' : PolarRoute}
    (h : askWith p (.polar a) = .polar (.answered v r))
    (h' : askWith p' (.polar a) = .polar (.answered w r')) : v = w :=
  Setting.answers_agree polar_functional (Reply.polar.inj h) (Reply.polar.inj h')

/-- Any two policies that both answer a `which` question give the same status list. -/
theorem which_answers_agree {p p' : AskPolicy} {a : WhichAsk} {s t : WhichStatus} {r r' : WhichRoute}
    (h : askWith p (.which a) = .which (.answered s r))
    (h' : askWith p' (.which a) = .which (.answered t r')) : s = t :=
  Setting.answers_agree which_functional (Reply.which.inj h) (Reply.which.inj h')

/-- Any two policies that both answer a stand-in question give the same verdict; the witnesses may
differ. -/
theorem standins_answers_agree {p p' : AskPolicy} {n : Nat} {a : StandinAsk n} {v w : StandinAns n}
    {r r' : StandinRoute}
    (h : askWith p (.standins n a) = .standins n (.answered v r))
    (h' : askWith p' (.standins n a) = .standins n (.answered w r')) : v.verdict = w.verdict :=
  Setting.answers_agree_on (S := Setting.standins n) StandinAns.verdict (standins_verdict_reading n)
    (eq_of_heq (Reply.standins.inj h).2) (eq_of_heq (Reply.standins.inj h').2)

/-- Every polar reply of the strict policy that answers was answered by a question-directed route.
(`strict_which_answer_directed` and `strict_request_answer_directed` are the same for the other two
settings that have a reference fallback; no route of any other setting is a fallback.) -/
theorem strict_answer_directed {a : PolarAsk} {v : Verdict} {r : PolarRoute}
    (h : askWith AskPolicy.strict (.polar a) = .polar (.answered v r)) : (PolarRoute.info r).fallback = false := by
  simpa using Setting.askWith_route_of_all (S := Setting.polar) (p := SearchPolicy.strict)
    (P := fun r => !(Setting.polar.info r).fallback) polar_strict_directed (Reply.polar.inj h)

/-- Every `which` reply of the strict policy that answers was answered by a question-directed route. -/
theorem strict_which_answer_directed {a : WhichAsk} {s : WhichStatus} {r : WhichRoute}
    (h : askWith AskPolicy.strict (.which a) = .which (.answered s r)) : (WhichRoute.info r).fallback = false := by
  simpa using Setting.askWith_route_of_all (S := Setting.which) (p := SearchPolicy.strict)
    (P := fun r => !(Setting.which.info r).fallback) which_strict_directed (Reply.which.inj h)

/-- Every request reply of the strict policy that answers was answered by a question-directed route. -/
theorem strict_request_answer_directed {a : RequestAsk} {v : Verdict} {r : RequestRoute}
    (h : askWith AskPolicy.strict (.request a) = .request (.answered v r)) :
    (RequestRoute.info r).fallback = false := by
  simpa using Setting.askWith_route_of_all (S := Setting.request) (p := SearchPolicy.strict)
    (P := fun r => !(Setting.request.info r).fallback) request_strict_directed (Reply.request.inj h)

end Cascade
