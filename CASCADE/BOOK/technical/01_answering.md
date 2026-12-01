# Reference 1 — Asking a question: routes, registries, coverage and refusals

`Cascade.ask` is the public entry (Book I, §15; Book II, §9).  This chapter is its complete technical account:
the route contract and the dispatcher, settings as values and the generic entry `Cascade.askIn`, the routes of
every setting with their class tests, procedures, agreement theorems and refusals, the registries tried in order
under each policy, the coverage of the question classes by the routes actually registered, and the procedures
behind the routes.  The tables in §1.2–§1.6 are printed by `lake exe cascade-docs` from the settings themselves
(`Cascade.AskSetting.all`: their registries, the `info` of their routes and their accounts) and are checked
against them by `tools/check_docs.py`; a change of a setting that is not regenerated fails that check.

## 1.1 The entry and its contract

<!-- BEGIN GENERATED: moduledoc Cascade.Ask -->
### Cascade.Ask — asking a question: `Cascade.ask`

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
<!-- END GENERATED: moduledoc Cascade.Ask -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Contract -->
### Cascade.Answer.Contract — certified routes and the dispatcher

A **route** is a value that carries its own executable class test, its own procedure and its own
proofs (`Cascade.Answer.Route`):

* `cls_sound` — *class-test soundness*: when the executable test passes, the mathematical
  preconditions `Pre` of the route hold;
* `agree` — *route agreement*: under `Pre`, every answer the procedure returns is correct for the
  setting's correctness relation.

A route may **decline** (`RouteOut.decline`) with a reason (`Decline`).  A decline is a different
constructor from an answer and is never read as one; in particular "no admissible situation" and
"underdetermined" are *answers* (verdicts about the family), never declines.

The dispatcher (`dispatch`) first runs a setting-level validation (malformed input, vocabulary
out of scope), then tries the registered routes in the order given, falling through a route whose
class test fails or which declines and recording why.  Its theorems are proved once, for every
registry and every order, from the fields of the route that answered:

* **inheritance** — every returned answer is the answer of one registered route whose class test
  passed, and inherits that route's proof (`dispatch_inherits`, `dispatch_sound`);
* **refusal is not an answer** — `Out.refused_ne_answered`; a validation refusal is reported before
  any route runs (`dispatch_invalid`), and an exhausted registry lists every route it tried
  (`dispatch_refused_tried`);
* **priority stability** — appending routes never changes an answer already given
  (`dispatch_append`);
* **order is policy, not correctness** — when the correctness relation admits one answer per
  question, any two registries in any orders that both answer give the same answer
  (`answers_agree`).  Precedence then changes only *which* route answers, *whether* the dispatcher
  refuses, and the cost.  Where the relation is not functional (witness lists, for instance), no
  equality of answers is claimed.

Routes are identified by a value of an identifier type `ι`, never by a string; each setting of questions
has its own identifier type (`Cascade.Answer.Setting`).  When the dispatcher refuses after validation, the
refusal records every registered route with its own reason, in order (`dispatch_refused_reasons`): the
reason of a route whose class test passed is the decline of its procedure (`dispatch_refused_decline`).
<!-- END GENERATED: moduledoc Cascade.Answer.Contract -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Setting -->
### Cascade.Answer.Setting — a setting of questions as a value, and the generic entry `askIn`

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
<!-- END GENERATED: moduledoc Cascade.Answer.Setting -->


## 1.2 Resource policy

<!-- BEGIN GENERATED: table policy -->
`AskPolicy.default`: state allowance 100000 frontier states per search, counted-work allowance 1000000000 for each of the direct request route, the two searches of the polar relevance closure (together) and the polar reference search, at most 64 stand-in alternatives, at most 16 open tuples for relational enumeration, at most 16 relevant open entries of an interval of suppliers (with the state allowance for each of its searches), reference fallbacks registered, certified locality not registered.  `AskPolicy.strict`: the same allowances, no reference fallback.  `AskPolicy.withSeparated`: the default with certified locality registered.  A state allowance bounds the frontier states one frontier search holds after one variable step; the counted-work allowance bounds the counted operations of the searches it is given to, separately per route.  Neither bounds validation, grounding and ordering, the step that first exceeds it, the searches of other routes, the total over the routes one question tries, or machine time.  The routes `presentation/boolean`, `leaf/extremal`, `split/inside`, `split/whole`, `joint/progress`, `joint/completion-relative`, `relational/listed`, `relational/extremal`, `relational/implication` and `tree/local-field` take no allowance.
<!-- END GENERATED: table policy -->


## 1.3 Registries: the routes tried, in order

<!-- BEGIN GENERATED: table registries -->
| setting | default (`Cascade.ask`) | strict (`AskPolicy.strict`) | with certified locality (`AskPolicy.withSeparated`) |
| --- | --- | --- | --- |
| polar | `polar/one-description` → `polar/unary-quantifier` → `polar/qualified-quantifier` → `polar/mentioned-descriptions` → `polar/relevance-closure` → `polar/reference` | `polar/one-description` → `polar/unary-quantifier` → `polar/qualified-quantifier` → `polar/mentioned-descriptions` → `polar/relevance-closure` | `polar/one-description` → `polar/unary-quantifier` → `polar/qualified-quantifier` → `polar/mentioned-descriptions` → `polar/separated-component` → `polar/relevance-closure` → `polar/reference` |
| which | `which/status` → `which/reference` | `which/status` | `which/status` → `which/reference` |
| request | `request/direct` → `request/prepared-closure` → `request/prepared` | `request/direct` → `request/prepared-closure` | `request/direct` → `request/prepared-closure` → `request/prepared` |
| stand-ins, named endpoints | `standins/union` | `standins/union` | `standins/union` |
| stand-ins, candidate endpoints | `standins/candidates` | `standins/candidates` | `standins/candidates` |
| listed organizations | `orgs/listed` | `orgs/listed` | `orgs/listed` |
| presentation | `presentation/boolean` | `presentation/boolean` | `presentation/boolean` |
| leaf claims over a presentation | `leaf/extremal` | `leaf/extremal` | `leaf/extremal` |
| route question through a split | `split/inside` → `split/whole` | `split/inside` → `split/whole` | `split/inside` → `split/whole` |
| joint | `joint/progress` → `joint/completion-relative` | `joint/progress` → `joint/completion-relative` | `joint/progress` → `joint/completion-relative` |
| relational structures | `relational/listed` → `relational/extremal` → `relational/implication` → `relational/enumerated` | `relational/listed` → `relational/extremal` → `relational/implication` → `relational/enumerated` | `relational/listed` → `relational/extremal` → `relational/implication` → `relational/enumerated` |
| supplied structural relations | `supplied/evaluator` | `supplied/evaluator` | `supplied/evaluator` |
| tree family, one node | `tree/local-field` | `tree/local-field` | `tree/local-field` |
<!-- END GENERATED: table registries -->


## 1.4 Routes

<!-- BEGIN GENERATED: table routes -->
| route | question | class test | procedure | agreement | declines |
| --- | --- | --- | --- | --- | --- |
| `polar/one-description` | polar: is one description's bearer in a region, a member, a component, within bounded passage; does it refer, to this bearer? | free family; acyclic organization; presupposition tt; body a unary reference formula about one literal description | global guard, then one organization query per candidate of the description | `Cascade.Answer.oneDescription_agree` | never (oneDescription_answers) |
| `polar/unary-quantifier` | polar: does some / does every declared description satisfy a unary reference formula? | free family; acyclic organization; exactly ⟨tt, someQ tt φ⟩ or ⟨tt, allQ tt φ⟩ with φ unary reference | global guard, then the description-count interval [countLo, countHi] | `Cascade.Answer.unaryQuantifier_agree` | never (unaryQuantifier_answers) |
| `polar/qualified-quantifier` | polar: does some / does every declared description satisfying κ satisfy φ, for unary reference formulas κ and φ? | free family; acyclic organization; exactly ⟨tt, someQ κ φ⟩ or ⟨tt, allQ κ φ⟩ with κ and φ unary reference | global guard, then the description-count interval of κ ∧ φ (some) or ¬κ ∨ φ (every) | `Cascade.Answer.qualified_agree` | never (qualified_answers) |
| `polar/mentioned-descriptions` | polar: any quantifier-, law- and exists_-free question (co-reference, attributes, several descriptions, presuppositions) | free family; question in the mention fragment | global guard, then the reference search on the mention view (state allowance) | `Cascade.Answer.mentioned_agree` | state allowance only (mentioned_declines_resource) |
| `polar/relevance-closure` | polar: every validated question, answered on its relevance closure | acyclic organization (every validated question) | Inquiry.closureRunW: apparent existence and attribute couplings eliminated under the polarity certificate; one frontier search on the answer variable's component, one on the rest (separated guard), each in the order of smallest estimated frontier among three checked candidates; state allowance each, counted-work allowance for both | `Cascade.Answer.closure_agree` | state or counted-work allowance only (closure_declines_resource) |
| `polar/separated-component` | polar: any question whose grounded constraints separate on the computed component (registered when the policy sets separated) | well formed; Inquiry.sepOK on the computed component | Inquiry.localVerdict: a full guard search, then the reference search on the component (state allowance) | `Cascade.Answer.separated_agree` | state allowance |
| `polar/reference` | polar: every validated question (reference fallback) | every question | Cascade.Reference.runWStats: the reference search with the state allowance and the counted-work allowance | `Cascade.Answer.reference_agree` | state or counted-work allowance, naming which |
| `which/status` | which: the exact status of every declared description | well formed; which-scope check | Cascade.Answer.statusList: the relevance closure per description (state allowance each) | `Cascade.Answer.whichStatus_agree` | state allowance only, naming the description and the allowance (whichStatus_declines_resource) |
| `which/reference` | which: every validated which question (reference fallback) | well formed; which-scope check | Inquiry.whichStatus: one reference search per description (state allowance each) | `Cascade.Answer.whichReference_agree` | state allowance only, naming the description and the allowance (whichReference_declines_resource) |
| `request/direct` | request with supplied link meanings, of the direct shape | direct shape (Ops.shapeOf) | Combined.Public.publicT with the counted-work allowance | `Cascade.Answer.requestDirect_agree` | missing meaning (blocked), outside its certified class, or the work allowance |
| `request/prepared-closure` | request with supplied link meanings, any shape | every request | Cascade.Answer.preparedClosureRun: preparation (Combined.Public.prepareW), then Inquiry.closureRun on the prepared question; state allowance for each of its two searches | `Cascade.Answer.preparedClosure_agree` | missing or defective supplied meaning (blocked), or the state allowance (preparedClosure_declines_supply) |
| `request/prepared` | request with supplied link meanings, any shape (reference fallback) | every request | Combined.Public.generalT: preparation, then the reference search (state allowance) | `Cascade.Answer.requestPrepared_agree` | missing meaning (blocked) or the state allowance |
| `standins/union` | bounded route question over a finite union of route stand-ins, every named endpoint a definite referent; endpoints of unsettled existence (inapplicable is an answer) and gated edges over a world input, correlated with structure through the alternatives | the world input, if any, is well formed | Cascade.Standin.askUnion: per alternative the top, middle and bottom completions, and the world searches by the relevance closure; alternative allowance and state allowance | `Cascade.Answer.standinUnion_agree` | the alternative allowance, a world search's state allowance, or gated edges without a world input (standinUnion_declines_supply) |
| `standins/candidates` | the same bounded route question with the endpoint lists read as candidate sets: does some present source candidate reach some present target candidate? (inapplicable where no source or no target candidate is present) | the world input, if any, is well formed | Cascade.Standin.askUnionCandidates: per alternative the top, middle and bottom completions with the candidate presupposition, and the same world searches; alternative allowance and state allowance | `Cascade.Answer.standinCandidates_agree` | the alternative allowance, a world search's state allowance, or gated edges without a world input (standinCandidates_declines_supply) |
| `orgs/listed` | polar question over a listed family of alternative organizations | port-only question; every alternative has the ports, is well formed and keeps the question in scope | Cascade.Alternatives.runF: one reference search per alternative (state allowance each) | `Cascade.Answer.listedOrganizations_agree` | state allowance only (listedOrganizations_declines_resource) |
| `presentation/boolean` | Boolean question over every completion of an open presentation | well declared; every name of the question declared | Form.Pres.askQ: satisfiability over the resolved alternatives (no allowance) | `Cascade.Answer.presentationBoolean_agree` | never on validated questions (presentationBoolean_answers) |
| `leaf/extremal` | a claim quantifying over the unnamed leaves of declared holders, over every completion of a presentation, with the existence of the presupposed holders' leaves as its presupposition | every validated question (the procedure itself refuses bodies outside its two classes) | Form.LeafClaim.Claim.ask: possible yes at the top or the restricted tops, possible no and inapplicable at the bottoms of the resolved alternatives, with one idle leaf per holder for universal bodies (exponential; no allowance) | `Cascade.Answer.leafClaim_agree` | bodies neither positive existential nor universal over a positive existential matrix, as unsupported (leafClaim_declines_unsupported); never otherwise (leafClaim_answers) |
| `split/inside` | route question over every completion of a presentation, read through a split of its holders | well declared; endpoints declared and of settled existence; no holder below an endpoint declared outside the split (Form.Pres.Open.Split.classB) | Form.Pres.Open.Split.askLocal: the global guard, then the top's inside piece with the outside interface summary, and for resolved presentations the bottom's (no allowance) | `Cascade.Answer.splitInside_agree` | an unresolved presentation where yes is possible (never on its class for resolved presentations: splitInside_answers) |
| `split/whole` | the same route question, decided over the whole presentation without the split | well declared; endpoints declared | Form.Pres.askQ: satisfiability of the route atom over the resolved alternatives of the whole presentation (no allowance) | `Cascade.Answer.splitWhole_agree` | never on validated questions (splitWhole_answers) |
| `joint/progress` | joint question over structure, reference and attributed claims | joint constraints use no domain slots | Form.Joint.JInput.progress (no allowance) | `Cascade.Answer.jointInquiry_agree` | missing or defective supplied meaning, named (jointInquiry_declines_supply); domain-slot constraints |
| `joint/completion-relative` | every validated joint question the slot-free route does not answer: answered exactly when the needed supplies are in place (Form.Joint.JInput.NeededSupplied: well-formedness, the needs from no slot, and a meaning, a contract and type content at every slot instance essential on the potential-admission stratum), the supplied meanings lie within their contracts at those instances, and every completion-relative reading gives one verdict (jointCompletionRelative_exact) | every joint question (tried after joint/progress) | Form.Joint.JInput.slotAdequacy: the needed supplies (instances essential on the potential-admission stratum, decided by the expansion), faithfulness there, then the exact criterion by expansion of the slot instances read under each reference assignment (exponential; no allowance) | `Cascade.Answer.jointCompletionRelative_agree` | malformed input; a missing or unusable needed supply, named; the culprits of an unfaithful meaning; an unresolved meaning with its contested answers and the instances left open (jointCompletionRelative_declines_supply) |
| `relational/listed` | polar question over a listed family of finite relational structures with constraint sentences | the family is listed | Cascade.Language.Listed.verdict: evaluation of the question on every listed table that satisfies the constraints (no allowance) | `Cascade.Answer.relationalListed_agree` | never in its class (relationalListed_answers) |
| `relational/extremal` | polar question over interval supply (known and open tuples) without constraints, every answer condition polarity-consistent | interval supply, no constraints, each answer condition polarity-consistent (Cascade.Language.IntervalSpec.extremalApplies) | Cascade.Language.IntervalSpec.extremalVerdict: three evaluations at extreme tables, independent of the number of open tuples | `Cascade.Answer.relationalExtremal_agree` | never in its class (relationalExtremal_answers) |
| `relational/implication` | polar question over interval supply whose constraints are implications between ground atoms naming elements | interval supply, every constraint an implication between ground atoms whose constants denote, each answer condition with an orientation no implication chain crosses (Cascade.Language.IntervalSpec.implicationApplies) | Cascade.Language.IntervalSpec.implicationVerdict: forced and excluded tuples by counted reachability, the guard, three evaluations at constructed upper tables; counted work at most 5k(k+1)+2k for k implications, independent of the number of open tuples | `Cascade.Answer.relationalImplication_agree` | never in its class (relationalImplication_answers); no admissible situation is an answer (relationalImplication_noAdmissible) |
| `relational/enumerated` | polar question over interval supply with constraint sentences | interval supply | Cascade.Language.IntervalSpec.enumVerdict: one evaluation per subset of the open tuples (2^n), under the open-tuple allowance | `Cascade.Answer.relationalEnumerated_agree` | the open-tuple allowance only (relationalEnumerated_declines_resource) |
| `supplied/evaluator` | polar reference question over a declared family of suppliers of the structural relations (one atom table, a listed family, or an interval of known and possible entries) | every validated question | Cascade.Supplied.runFamily: one reference search per member table (state allowance each); for an interval, the member tables over its relevant open entries (open-entry allowance) | `Cascade.Answer.supplied_agree` | the state allowance of a search or the open-entry allowance only (supplied_declines_resource); never under a large enough state allowance and an open-entry allowance at least the relevant open entries (supplied_answers_above) |
| `tree/local-field` | question about the value at one node of a tree-structured family, over the joint family | the path names a node of the tree | Cascade.TreeFamily.Tree.fieldAt: upward messages of the tree rerooted at the node, the node's exact feasible values; its counted form (Tree.feasibleAtCount) performs at most Σ |D_u|·|D_v| compatibility evaluations over the edges (no allowance) | `Cascade.Answer.treeLocalField_agree` | exactly on paths that name no node (treeLocalField_declines_iff); never on validated questions |
<!-- END GENERATED: table routes -->


## 1.5 Coverage by question class

Every claim is a theorem proved from the registry (`Cascade.Answer.Setting.Claim`), under every policy.
**Answers** means: the route is registered, every question of the class passes validation and the route's class
test, and the route never declines it (`Cascade.Answer.Setting.AnswersAt`); the dispatcher then answers
(`Cascade.Answer.Setting.AnswersAt.reply`, `Cascade.AskSetting.answered_reply`).  **Answers or stops** means the
same, except that the route may decline at an allowance or for a missing or defective supplied meaning — for joint
questions an unfaithful or unresolved meaning counts as defective supply (`Cascade.Answer.Setting.CoversAt`); the
dispatcher then answers, or refuses with that route's reason an allowance or a missing or defective supply
(`Cascade.Answer.Setting.CoversAt.reply`, `Cascade.AskSetting.reply`).  Such a claim alone promises no answer: a
route that declines every question at an allowance satisfies it, and can be claimed no more (the setting with a
route that never answers in `tests/ParitySetting.lean`; the control `controls/NeverAnswers.lean` fails to
elaborate).  Where an answer under every large enough allowance is proved
(`Cascade.Answer.Setting.AnswersAbove`), the status names the order of allowances: for relational enumeration, the
allowance on open tuples (`Cascade.Answer.relationalEnumerated_above`); for supplied structural relations, the
state allowance and the allowance on relevant open entries (`Cascade.Answer.suppliedEvaluator_above`, from the
budget sufficiency `Cascade.Supplied.runFamily_budget_enough`).  No claim is a cost claim.  A **gap** claim names
its gap (§1.6) and promises nothing about the reply; the one class of validated questions with such a claim is the
leaf claims outside the two classes of the leaf procedure, which `leaf/extremal` declines as unsupported
(`Cascade.Answer.leafClaim_declines_unsupported`).  In the split setting the answering route of two classes is
`split/whole`, the exact procedure over the whole presentation: it is question-directed (no reference search) and
the split saves no work there.  The rows are the accounts of the settings, in the order of `Cascade.AskSetting.all`.

<!-- BEGIN GENERATED: table coverage -->
| class | status | question-directed route | gap | reference fallback (not coverage) |
| --- | --- | --- | --- | --- |
| polar: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| polar, free family: one description | answers or stops at an allowance or a missing or defective supply | `polar/one-description` | — | `polar/reference` |
| polar, free family: mention fragment | answers or stops at an allowance or a missing or defective supply | `polar/mentioned-descriptions` | — | `polar/reference` |
| polar, free family: with a law call | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, free family: with exists_ | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, free family: some/every, unary | answers or stops at an allowance or a missing or defective supply | `polar/unary-quantifier` | — | `polar/reference` |
| polar, free family: some/every, qualified | answers or stops at an allowance or a missing or defective supply | `polar/qualified-quantifier` | — | `polar/reference` |
| polar, free family: other quantified | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, coupled family: one description | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, coupled family: mention fragment | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, coupled family: with a law call | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, coupled family: with exists_ | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, coupled family: some/every, unary | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, coupled family: some/every, qualified | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| polar, coupled family: other quantified | answers or stops at an allowance or a missing or defective supply | `polar/relevance-closure` | — | `polar/reference` |
| which: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| which, free family, unary reference body | answers or stops at an allowance or a missing or defective supply | `which/status` | — | `which/reference` |
| which, free family, other body | answers or stops at an allowance or a missing or defective supply | `which/status` | — | `which/reference` |
| which, coupled family, unary reference body | answers or stops at an allowance or a missing or defective supply | `which/status` | — | `which/reference` |
| which, coupled family, other body | answers or stops at an allowance or a missing or defective supply | `which/status` | — | `which/reference` |
| request: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| request: direct shape | answers or stops at an allowance or a missing or defective supply | `request/prepared-closure` | — | `request/prepared` |
| request: other shape | answers or stops at an allowance or a missing or defective supply | `request/prepared-closure` | — | `request/prepared` |
| stand-ins, named endpoints: refused by validation (anonymous slot named, world input malformed or out of scope) | refused by validation | — | `invalid` (out of scope) | — |
| stand-ins, named endpoints: endpoints known present, ungated | answers or stops at an allowance or a missing or defective supply | `standins/union` | — | — |
| stand-ins, named endpoints: endpoint of unsettled existence, or gated edges | answers or stops at an allowance or a missing or defective supply | `standins/union` | — | — |
| stand-ins, candidate endpoints: refused by validation (anonymous slot named, world input malformed or out of scope) | refused by validation | — | `invalid` (out of scope) | — |
| stand-ins, candidate endpoints | answers or stops at an allowance or a missing or defective supply | `standins/candidates` | — | — |
| listed organizations: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| listed organizations | answers or stops at an allowance or a missing or defective supply | `orgs/listed` | — | — |
| presentation: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| presentation, Boolean | **answers** | `presentation/boolean` | — | — |
| leaf claims: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| leaf claims, positive existential body | **answers** | `leaf/extremal` | — | — |
| leaf claims, universal body over a positive existential matrix | **answers** | `leaf/extremal` | — | — |
| leaf claims, any other body (negation, alternating quantifiers, combinations of universal claims) | gap | — | `leaf-body` (unfinished mathematics) | — |
| split: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| split: endpoints inside the split, resolved presentation | **answers** | `split/inside` | — | — |
| split: endpoints inside the split, unresolved presentation | **answers** | `split/whole` | — | — |
| split: an endpoint above a holder outside the split, or of unsettled existence | **answers** | `split/whole` | — | — |
| joint: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| joint: slot-free constraints | answers or stops at an allowance or a missing or defective supply | `joint/progress` | — | — |
| joint: constraints with domain slots | answers or stops at an allowance or a missing or defective supply | `joint/completion-relative` | — | — |
| relational: refused by validation | refused by validation | — | `invalid` (out of scope) | — |
| relational, listed family | **answers** | `relational/listed` | — | — |
| relational, interval supply, polarity-consistent, no constraints | **answers** | `relational/extremal` | — | — |
| relational, interval supply, implications between ground atoms crossing no condition's orientation | **answers** | `relational/implication` | — | — |
| relational, interval supply | answers or stops at an allowance; answers under every large enough allowance (open tuples, `RelationalPolicy.le`) | `relational/enumerated` | — | — |
| supplied: refused by validation (family not admitted, input malformed, law missing, vocabulary out of scope) | refused by validation | — | `invalid` (out of scope) | — |
| supplied structural relations | answers or stops at an allowance; answers under every large enough allowance (states per search and relevant open entries, `SuppliedPolicy.le`) | `supplied/evaluator` | — | — |
| tree family: refused by validation (the path names no node) | refused by validation | — | `invalid` (out of scope) | — |
| tree family, one node | **answers** | `tree/local-field` | — | — |

52 classes, of which 13 are validation refusals; of the 39 classes of questions, 10 are answered by a question-directed route that never declines them, 28 are answered or stopped at an allowance or for a missing or defective supply (2 of them proved answered under every large enough allowance), and 1 is a named gap (`Cascade.Answer.coverage_counts`).
<!-- END GENERATED: table coverage -->


## 1.6 Gaps, procedures by role, and questions the language does not express

<!-- BEGIN GENERATED: table gaps -->
| gap | kind | why | rests on |
| --- | --- | --- | --- |
| `invalid` | out of scope | not a question of the language: malformed input or vocabulary out of scope; refused by validation with its reason | `Cascade.Reference.run_malformed_reason`, `Cascade.Reference.run_outOfScope_reason`, `Cascade.Answer.dispatch_invalid`, `Cascade.Answer.Setting.askWith_invalid` |
| `leaf-body` | unfinished mathematics | leaf claims with negation, alternating quantifiers or combinations of universal claims: a semantics and an exact translation into the completion signature, no procedure; refused as unsupported | `Form.LeafClaim.Claim.ask_refuses_unsupported`, `Cascade.Answer.leafClaim_declines_unsupported`, `Cascade.Language.Completions.tr_correct` |
<!-- END GENERATED: table gaps -->

<!-- BEGIN GENERATED: table procedures -->
| procedure | role | note |
| --- | --- | --- |
| `Cascade.Reference.run` | reference evaluator | the reference evaluator; behind polar/reference, which/reference, request/prepared and orgs/listed; diagnostic |
| `Inquiry.closureRunW` | route `polar/relevance-closure` | relevance closure: apparent couplings eliminated, the answer block searched, the rest guarded separately; state allowance each, counted-work allowance together |
| `Inquiry.localVerdict` | route `polar/separated-component` | certified locality; registered only by the policy AskPolicy.withSeparated (its guard is a full search) |
| `Cascade.Answer.statusList` | route `which/status` | the relevance closure per declared description |
| `Inquiry.whichStatus` | route `which/reference` | one reference search per declared description |
| `Combined.Public.publicT` | route `request/direct` | admitted, counted direct route |
| `Cascade.Answer.preparedClosureRun` | route `request/prepared-closure` | preparation, then the relevance closure of the prepared question |
| `Combined.Public.generalT` | route `request/prepared` | preparation, then the reference search |
| `Cascade.Standin.askUnion` | route `standins/union` | union of stand-ins with endpoint presence and gated edges over a world input |
| `Cascade.Standin.askUngated` | not a setting | the exact procedure for endpoints known present and ungated edges (Cascade.Standin.ask is the union of one); the route's procedure Cascade.Standin.askUnion answers the same on that class (Cascade.Standin.answerAt_restrict) |
| `Cascade.Alternatives.runF` | route `orgs/listed` | one reference search per alternative organization |
| `Form.Pres.askQ` | route `presentation/boolean` | Boolean question over all completions; also the procedure of split/whole, on the route atom without the split |
| `Form.LeafClaim.Claim.ask` | route `leaf/extremal` | leaf questions: tops, restricted tops, and bottoms of the resolved alternatives with idle leaves |
| `Form.Pres.Open.Split.askLocal` | route `split/inside` | route questions through a split: the inside piece with the outside interface summary, at the top and the bottom |
| `Cascade.Language.Listed.verdict` | route `relational/listed` | evaluation on every admitted listed table |
| `Cascade.Language.IntervalSpec.extremalVerdict` | route `relational/extremal` | extremal evaluation of polarity-consistent answer conditions over interval supply |
| `Cascade.Language.IntervalSpec.implicationVerdict` | route `relational/implication` | interval supply with implications between ground atoms: forced and excluded tuples, the guard, upper tables |
| `Cascade.Language.IntervalSpec.enumVerdict` | route `relational/enumerated` | enumeration of the subsets of the open tuples, under an allowance |
| `Cascade.Supplied.runFamily` | route `supplied/evaluator` | the reference evaluator over a declared family of suppliers of the structural relations |
| `Cascade.TreeFamily.Tree.fieldAt` | route `tree/local-field` | the local field of one node of a tree family, from upward messages |
| `Form.Joint.JInput.progress` | route `joint/progress` | the joint route with its adequacy stages |
| `Form.Joint.JInput.slotAdequacy` | route `joint/completion-relative` | adequacy of joint questions whose constraints read domain slots (the supplied meanings within their contracts wherever they matter on the potential-admission stratum, and the verdict of every completion-relative reading), decided exactly once the meanings and contracts are supplied (slotAdequacy_decides) |
| `Cascade.Standin.askUnionCandidates` | route `standins/candidates` | union of stand-ins, the endpoint lists read as candidate sets |
| `Prep.prepare` | stage of a route | preparation of a request: a stage of request/direct, request/prepared-closure and request/prepared |
| `Prep.requestValid` | stage of a route | validity of a request's own vocabulary on an input: the validation of the request setting |
| `Reduce.reduceView` | stage of a route | reduced view of one link slot: a stage of the direct request route |
| `Combined.Public.runT` | stage of a route | the direct route on the combined cone: the stage of publicT |
| `Ops.runC` | stage of a route | the direct route on the route cone; inside publicT the combined-cone stage runT is used instead |
| `Ops.assessSelect` | stage of a route | selection among formula plans by certified bounds; a stage, not a route |
| `Form.Joint.JInput.jointAsk` | stage of a route | the joint verdict under the supplied meanings, without the adequacy stages: a stage of progress; not an adequacy certificate |
| `Inquiry.inspect` | inquiry | Cascade.inquire: needs, relevant descriptions, observation fields; the ranking has no theorem |
| `Inquiry.inspectWhich` | inquiry | the same for which questions; not wired into Cascade.inquire |
| `Form.Joint.JInput.varExplain` | inquiry | explanations of a departure from a requirement; not a verdict |
| `Inquiry.whichFamily` | not a setting | the possible answer sets of a which question (2^|C| searches, capped); used by Cascade.DescriptionCount; not a setting |
| `Cascade.DescriptionCount.possibleCounts` | not a setting | possible counts of declared descriptions; deliberately not a question of Cascade.ask |
| `Form.Pres.askAlts` | not a setting | route questions over open presentations, by exact splitting into alternatives: a missing setting |
| `Cascade.Standin.Summary.summarizeG` | not a setting | port-threshold summaries of stand-ins (equal to the stand-in route where they apply): a missing alternative route |
| `Cascade.Standin.HandoffExec.handoffAsk` | not a setting | a stand-in question handed to the admitted request route: a missing alternative route |
| `Cascade.Standin.askHull` | not a setting | one-sided hull bounds; may be inconclusive; not an exact answer |
| `Cascade.Listed.eval` | not a setting | guarded verdicts over an explicitly listed family of any answer type; a reference evaluator for listed families, not a typed question |
| `Cascade.Decomposition.proj` | not a setting | feasible values at one position of a coupled chain; a decomposition tool |
| `Cascade.Abstraction.hubPossible` | not a setting | possible hub values of a star coupling; a decomposition tool |
| `Form.Pres.askPublic` | not a setting | the public execution of a route question over a presentation; not wired |
| `Cascade.Reference.run_ext_eq` | not a setting | questions in an extended vocabulary: elaborate (Cascade.XQuestion.toQ), then ask the polar question |
<!-- END GENERATED: table procedures -->

<!-- BEGIN GENERATED: table reserved -->
| question | status | rests on |
| --- | --- | --- |
| how many declared descriptions satisfy φ? | reserved: mathematics and procedures in Cascade.DescriptionCount; not a question of Cascade.ask | `Cascade.DescriptionCount.possibleCount_interval`, `Cascade.DescriptionCount.possibleCounts_exact`, `Cascade.DescriptionCount.exact_functional` |
| how many distinct bearers …? | open: needs a quotient of descriptions by co-reference, an account of presence and existence, and of unreferred bearers | `Cascade.Standin.Abstraction.presence_view_loses_count`, `Cascade.strict_conflict_forbids_coref` |
| questions about bearers no description refers to | open: an unreferred bearer is invisible to every question (Cascade.unreferred_invisible); a placeholder description or bearer-level atoms would be needed | `Cascade.unreferred_invisible`, `Cascade.uncandidate_unreferred` |
<!-- END GENERATED: table reserved -->


## 1.7 The routes by setting

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Search -->
### Cascade.Answer.Search — the resource policy of the settings over interpreted organizations

The settings of questions over interpreted organizations (`Setting.polar`, `Setting.which`,
`Setting.request`, `Setting.standins`, `Setting.standinCandidates`, `Setting.orgs`) search: frontier
searches over a grounded organization, counted work, enumerations of stand-in alternatives.  They share
one resource policy, `SearchPolicy`; each reads the part it needs.

* `states` — the state allowance of every frontier search a route runs (the frontier states it holds
  after one variable step);
* `work` — the counted-work allowance of the direct request route, of the two searches of the polar
  relevance closure together, and of the polar reference search; each route receives it separately;
* `alternatives` — the most stand-in alternatives a stand-in route enumerates;
* `fallback` — whether the reference fallbacks of the polar, `which` and request settings are
  registered;
* `separated` — whether the certified-locality route of the polar setting is registered (its guard is
  a full search of the input; it is off by default).

Stopping at an allowance is a refusal (`Decline.resource`), never an answer.  The default policy keeps
the fallbacks; the strict policy removes them.
<!-- END GENERATED: moduledoc Cascade.Answer.Search -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Polar -->
### Cascade.Answer.Polar — certified routes for polar questions about one interpreted organization

A polar question `⟨presup, body⟩` about an input `I` has one correct answer, the declarative
verdict `Cascade.semanticAnswer I q` (`PolarCorrect`, functional: `polarCorrect_functional`).
Each route below is a `Cascade.Answer.Route` whose agreement theorem targets that verdict; no
agreement theorem uses another.

| route | class test (executable) | procedure | agreement |
|---|---|---|---|
| `oneDescriptionRoute` | free family, acyclic organization, presupposition `tt`, body a unary reference formula about one literal description | global guard, then one evaluation per candidate of that description | `oneDescription_agree` (`semanticAnswer_oneDescription`) |
| `unaryQuantifierRoute` | free family, acyclic organization, exactly `⟨tt, someQ tt φ⟩` or `⟨tt, allQ tt φ⟩`, `φ` unary reference | global guard, then the description-count interval | `unaryQuantifier_agree` (`Cascade.DescriptionCount.possibleCount_interval`) |
| `qualifiedRoute` | free family, acyclic organization, exactly `⟨tt, someQ κ φ⟩` or `⟨tt, allQ κ φ⟩`, `κ` and `φ` unary reference | global guard, then the description-count interval of `κ ∧ φ` (some) or `¬κ ∨ φ` (every) | `qualified_agree` (`semanticAnswer_someQ`, `semanticAnswer_allQ`, `unaryQuantifierPoss_eq`) |
| `mentionedRoute n` | free family, question in the mention fragment | global guard, then `Cascade.Reference.run` on `mentionView` with state allowance `n` | `mentioned_agree` (`semanticAnswer_mentionView`) |
| `closureRoute n w` | acyclic organization (every validated question) | `Inquiry.closureRunW`: apparent couplings eliminated under the polarity certificate, then one frontier search on the answer variable's component and one on the rest (the separated guard), each with state allowance `n`, both together with counted-work allowance `w` | `closure_agree` (`Inquiry.closureRunW_sound`) |
| `separatedRoute n` | well formed, and the separation check `Inquiry.sepOK` passes on the computed component | `Inquiry.localVerdict` (a full guard search, then the reference search on the component), allowance `n` | `separated_agree` (`Inquiry.local_eq_semanticAnswer`) |
| `referenceRoute n w` | every question | `Cascade.Reference.run` with state allowance `n`, its search with counted-work allowance `w` (`Cascade.Reference.runWStats`) | `reference_agree` (`Cascade.Reference.run_sound`, `Cascade.Reference.runWStats_verdict`) |

The routes `oneDescriptionRoute`, `unaryQuantifierRoute` and `qualifiedRoute` never decline once
their class test passes (`oneDescription_answers`, `unaryQuantifier_answers`, `qualified_answers`);
`mentionedRoute` declines only at its state allowance and `closureRoute` only at its state or
counted-work allowance (`mentioned_declines_resource`, `closure_declines_resource`); a stop names
the allowance that caused it.  The separated route's guard is a full search of
the input, measured to cost as much as the reference or more; it is therefore registered only when the
policy asks for it (`SearchPolicy.separated`).

Validation (`validatePolar`) refuses malformed input and out-of-scope vocabulary before any route
runs, with the reasons of `Cascade.Reference.run`.

**The setting** is the value `Setting.polar`: route identifiers `PolarRoute`, resource policy
`SearchPolicy`, registry `polarRoutes p` — the four free-family routes, the separated route if
`p.separated`, the relevance closure, then the reference route if `p.fallback`.  The classes of the
routes overlap: a one-description question is in the mention fragment (`single_qfQ`), the closure
applies to every validated question and the reference route to every question; `PolarCorrect` is
functional, so the order changes which route answers and the cost, never the answer.

**The account** (`Setting.Account.polar`) classifies a validated question by whether its family is free
(`freeFamily`) and by its shape (`PolarShape`, assigned in order; the residual shape `quantOther` is
characterized by `fmlOK_qf`: a validated question outside the mention fragment with no law and no
`exists_` has a quantifier).  Every validated class is covered under every policy: the free classes by
the one-description, mention, unary-quantifier and qualified routes where their shapes apply, every
other class by the relevance closure.
<!-- END GENERATED: moduledoc Cascade.Answer.Polar -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.View -->
### Cascade.Answer.View — the mention view: a sufficient view for polar questions

A question about where one description's bearer lies depends, in an interpretation, only on that
description's reference.  This module makes the observation precise for a fragment of the core
language and turns it into an **input-level sufficient view** — the technique of the
`polar/mentioned-descriptions` route and the basis of the `polar/one-description` and
`polar/unary-quantifier` routes.

* `qf φ` — the **mention fragment**: quantifier-free, law-free, `exists_`-free formulas whose
  terms are literal descriptions.  Every organizational atom (`constituent`, `member`,
  `inComponent`, bounded `reaches`), reference, co-reference and attribute atom is in it.
* `qsem` — the meaning of a fragment formula from the organization, the references and the
  attribute values alone; `fsem_qsem` proves it equal to `Cascade.fsem` on the fragment.
* `qsem_local` — a fragment formula reads references only at its mentioned descriptions (`men`).
* **Free family** (`freeFamily`): no constraints, and every report under the `record` policy.  On a
  free family descriptions are not coupled by evidence; they are still coupled by *existence*
  (`ref d = some b → ex b`), which is why `exists_` is outside the fragment.
* **Global guard** (`globalGuard`): every declared description has a nonempty candidate list.  On
  a free family the guard holds exactly when the admissible family is nonempty
  (`noAdmissible_of_globalGuard_false`, `freeFamily_admissible_of_guard`).
* `mentionView I q` keeps the organization and the candidate lists of the mentioned descriptions,
  replaces every other candidate list by `[none]`, and drops reports, constraints and laws.

**Theorem (`semanticAnswer_mentionView`).**  On a free family that passes the global guard, for a
question in the fragment, `semanticAnswer (mentionView I q) q = semanticAnswer I q`.

The view forgets every distinction the question cannot see.  It needs both hypotheses: without
the guard a view of an empty family answers `underdetermined` (`Cascade.Answer.Examples.view_needs_guard`);
on an input with a constraint about an unmentioned description it answers wrongly
(`Cascade.Answer.Examples.remote_inconsistent`).

**Reuse.**  `semanticAnswer_reuse` and the theorems after it state sufficient conditions under
which an answer of a fragment question survives a change of evidence (an unmentioned candidate
added, a description added, a source retracted).  No route of `Cascade.ask` caches answers or
views; these theorems are the conditions a cache would have to check, and nothing here is
presented as a general licence to reuse.
<!-- END GENERATED: moduledoc Cascade.Answer.View -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Unary -->
### Cascade.Answer.Unary — unary reference formulas, their meaning and their evaluation

A **unary reference formula** (`uf φ`) is a Boolean combination of atoms about the reference of
the bound description `v 0` and the organization: `denotes`, `refIs`, `constituent`, `member`,
`inComponent` and bounded `reaches`.  Such a formula holds of a description in an interpretation
according to that description's referent alone:

* `usem O c φ` — the declarative meaning at a referent option `c` (`fsem_usem`);
* `uev O c φ` — its executable evaluation through `Cascade.Org`'s verified organization queries,
  equal to `usem` on acyclic organizations (`uev_iff`);
* `inst d φ` — the instance of `φ` at the literal description `d` (`fsem_inst`), and
  `unaryForm ψ`, which recognizes a formula about one literal description as such an instance
  (`unaryForm_spec`).

These are shared lemmas of the `polar/one-description` and `polar/unary-quantifier` routes and of the
description-count mathematics (`Cascade.DescriptionCount`); none of them is a route.
<!-- END GENERATED: moduledoc Cascade.Answer.Unary -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Which -->
### Cascade.Answer.Which — the exact status of a `which` question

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
<!-- END GENERATED: moduledoc Cascade.Answer.Which -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Request -->
### Cascade.Answer.Request — requests whose relation slots have supplied meanings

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
<!-- END GENERATED: moduledoc Cascade.Answer.Request -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Standins -->
### Cascade.Answer.Standins — bounded route questions over a finite union of stand-ins

A route question `(S, T, ℓ)` over a finite union `ps` of route stand-ins asks whether, in the
members of the union's family, some walk of `1 … ℓ` edges whose gates hold leads from `S` to `T`.
It presupposes that its named endpoints exist (`Cascade.Standin.answerAt`): in a member where some named
endpoint is absent the answer is `inapplicable`.  A member is a completion of an alternative together
with a world of that alternative (`Cascade.Standin.unionFamily`): without a world input the worlds are
unconstrained and only ungated edges are meaningful; with a world input `worlds = some w`, the
worlds of alternative `k` are the admissible worlds of `w.I` satisfying `w.cond k`, so that a union
of alternatives expresses correlation between structure and gates.

The answer is `noAdmissible` (the family is empty), `determined a`, or `underdetermined` with a
**realized witness completion for each possible answer** and `none` for each impossible one
(`StandinCorrect`).  The witnesses are not unique, so the relation is not functional; its image in
`Verdict` is (`standinCorrect_verdict`, `standins_verdict_agree`): the witnesses refine the possible-answer
set, they never replace it.  A question whose edges are gated and that supplies no world input has
no correct answer: the gates' meaning is missing (`gatesSupplied`).

**Validation** (`validateStandins`) refuses a question that names an anonymous hidden slot — such a
slot has no identity across completions, so there is nothing to be uncertain about — and a world
input that is malformed or does not declare the vocabulary of its conditions and of the gates.

The route `standinUnionRoute k b` runs `Cascade.Standin.askUnion` with at most `k` alternatives and state
allowance `b` for each world search.  It declines only at an allowance or for unsupplied gate
meaning (`standinUnion_declines_supply`).  On the questions `Cascade.Standin.askUngated` answers —
endpoints known present, edges ungated (`standinSupported`) — no member answers `inapplicable` and
the answer is the gate-free route of `Cascade.Standin.askUngated` (`Cascade.Standin.answerAt_restrict`).

**The setting** is the family of values `Setting.standins n` (one per number `n` of slots): route
identifiers `StandinRoute`, resource policy `SearchPolicy` (the alternative and state allowances), one
route `standins/union`.  `StandinCorrect` is not functional (the witnesses are not unique); two answers
agree in their verdicts (`standins_verdict_agree`, `Setting.answers_agree_on`).  The account
(`Setting.Account.standins`) has three classes — validation refusals, questions in the class of
`Cascade.Standin.askUngated` (`standinSupported`), the others — and both validated classes are covered
by `standins/union`.
<!-- END GENERATED: moduledoc Cascade.Answer.Standins -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.StandinCandidates -->
### Cascade.Answer.StandinCandidates — the stand-in route question over candidate endpoints

The question `Cascade.Ask.standinCandidates` carries the same data as `Cascade.Ask.standins` — a
union of stand-ins, endpoint lists `S` and `T`, a bound `ℓ`, an optional world input — over the
same family (`Cascade.Answer.StandinAsk.fam`: completions of the declared alternatives with the
admissible worlds of each), and reads the endpoint lists as **candidate sets**
(`Cascade.Standin.answerAtCandidates`).  Its answer is `noAdmissible`, `determined a`, or
`underdetermined` with a realized witness completion for each possible answer
(`StandinCandidatesCorrect`); its image in `Verdict` is the semantic verdict
(`standinCandidatesCorrect_verdict`).  Gated edges without a world input are a missing meaning.

The route `standinCandidatesRoute k b` runs `Cascade.Standin.askUnionCandidates` with at most `k`
alternatives and state allowance `b` for each world search; its agreement theorem
`standinCandidates_agree` rests on `Cascade.Standin.askUnionCandidates_answered` and reaches no
other route's agreement theorem.  It declines only at an allowance or for unsupplied gate meaning
(`standinCandidates_declines_supply`).

**The setting** is the family of values `Setting.standinCandidates n`: route identifiers
`StandinCandidatesRoute`, resource policy `SearchPolicy`, one route `standins/candidates`; its answers
agree in their verdicts (`standinCandidatesCorrect_verdict`).  The account
(`Setting.Account.standinCandidates`) has two classes: validation refusals, and every other question,
covered by the route.
<!-- END GENERATED: moduledoc Cascade.Answer.StandinCandidates -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Organizations -->
### Cascade.Answer.Organizations — a polar question over listed alternative organizations

An input whose organization is uncertain among a listed family `Os` of alternatives, with `k`
declared port blobs (the same boundary blobs in every alternative), has the declarative verdict
`Cascade.Alternatives.semanticAnswerF I Os q` over all alternatives (`OrgsCorrect`).  The route
`listedOrganizationsRoute n` runs `Cascade.Alternatives.runF` — one reference search per alternative, each
with state allowance `n` — and is proved by `Cascade.Alternatives.runF_sound`.  Validation refuses a question
that names a non-port blob, an alternative lacking a port, or an alternative that fails
well-formedness or scope.

**The setting** is the value `Setting.orgs`: route identifiers `OrgsRoute`, resource policy
`SearchPolicy` (the state allowance), one route `orgs/listed`.  The account (`Setting.Account.orgs`) has
two classes: validation refusals, and every other question, covered by the route, which declines only at
its state allowance.
<!-- END GENERATED: moduledoc Cascade.Answer.Organizations -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Presentation -->
### Cascade.Answer.Presentation — a Boolean question over an open presentation

A Boolean question `⟨pre, body⟩` over an open partial presentation `P` has the verdict
`P.qVerdict pre body` over **every completion** of the presentation (`PresentationCorrect`).  The
route `presentationBooleanRoute` wraps `Form.Pres.askQ`, proved by `Form.Pres.askQ_eq`.  Validation
refuses a presentation that is not well declared and a question naming an undeclared name, so on
validated questions the route always answers (`presentationBoolean_answers`).  The procedure
enumerates the resolved alternatives of the presentation; it has no allowance parameter, and its
cost is bounded only by the size of that enumeration (`Form.Pres.resolveAlts_length`).

The setting is the value `Setting.presentation`: route identifiers `PresentationRoute`, no resource
policy (`Unit`), the one route `presentation/boolean`.  Its account (`Setting.Account.presentation`) has
two classes: the questions validation refuses, and every other question, answered by the route,
which never declines there.
<!-- END GENERATED: moduledoc Cascade.Answer.Presentation -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.LeafClaim -->
### Cascade.Answer.LeafClaim — questions that quantify over the unnamed leaves of declared holders

A question of this setting (`LeafClaimAsk`) gives a presentation `P`, the holders whose leaves the
question presupposes (`presup`) and a leaf claim (`Form.LeafClaim.Claim`: route atoms between named
referents or bound leaves, membership and identity of bound leaves, quantifiers over the leaves of a
declared holder).  The answer is correct when it is the semantic verdict of the presupposing question
over every completion of `P` (`LeafClaimCorrect`, `Form.LeafClaim.PQ.verdict`, functional): *yes* or
*no* where the presupposed holders have leaves, *inapplicable* where one of them has none.  The
standard question of a claim presupposes the holders its quantifiers range over
(`Form.LeafClaim.PF.holderNames`).

**Validation** (`validateLeafClaim`), as the procedure checks: a presentation that is not well
declared is malformed; a presupposed holder, quantified holder or route endpoint that is not a declared
referent, and a leaf variable that is unbound, are out of scope.

**One route**, `leaf/extremal` (`leafClaimRoute`), runs the exact procedure `Form.LeafClaim.Claim.ask`:
possible *yes* at the top (for universal bodies, at the top restricted to the largest self-consistent
set of holders), possible *no* at the bottoms of the resolved alternatives (with one idle leaf for one
holder at a time, for universal bodies), possible *inapplicable* at those bottoms.  Every answer is
correct (`leafClaim_agree`, from `Form.LeafClaim.Claim.ask_eq`).  It answers every validated question
whose body is positive existential or a universal claim over a positive existential matrix
(`leafClaim_answers`), and declines every other body as unsupported (`leafClaim_declines_unsupported`,
from `Form.LeafClaim.Claim.ask_refuses_unsupported`).  The resolved alternatives and the restricted tops
can be exponentially many; the route has no allowance.

The setting is the value `Setting.leafClaim`: identifiers `LeafClaimRoute`, no resource policy.  Its
account (`Setting.Account.leafClaim`) has four classes: validation refusals; positive existential
bodies and universal bodies over positive existential matrices (each answered by `leaf/extremal`,
which never declines there); every other body — negation, alternating quantifiers, Boolean
combinations of universal claims — a named gap: these claims have a semantics and an exact
translation into the completion signature, and no procedure.
<!-- END GENERATED: moduledoc Cascade.Answer.LeafClaim -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Split -->
### Cascade.Answer.Split — a route question over a presentation, asked through a split of its holders

A question `⟨R, split, S, T, ℓ⟩` (`SplitAsk`) asks whether some leaf of a referent of `S` reaches some
leaf of a referent of `T` by `1 … ℓ` connections, over **every completion** of the presentation `R`;
its correct answer is the declarative verdict `R.qVerdict .tt (.atom (.route S T ℓ))` (`SplitCorrect`,
functional: no presupposition, so *inapplicable* never occurs).  The split names the holders to be
read locally; it does not change the answer, only where the work lies.

**Validation** (`validateSplit`): a presentation that is not well declared is malformed; an endpoint
that is not a declared referent is out of scope.

**Two routes, tried in order.**
* `split/inside` (`splitInsideRoute`) runs `Form.Pres.Open.Split.askLocal`: the global guard, then the
  top's inside piece with the top's outside interface summary, and, for resolved presentations, the
  bottom's.  Its class (`Form.Pres.Open.Split.classB`): endpoints declared and of settled existence, and
  no holder below an endpoint declared outside the split.  It declines an endpoint of unsettled
  existence (`Form.Pres.Open.Split.askLocal_unsettled`); such questions go to `split/whole`, which
  answers them in this setting's presupposition-free reading.  Every answer is correct
  (`splitInside_agree`, from `Form.Pres.Open.Split.askLocal_sound`); on its class, for resolved
  presentations, it always answers (`splitInside_answers`); it declines at run time a presentation
  that is not resolved when *yes* is possible (*no* then needs alternatives).
* `split/whole` (`splitWholeRoute`) ignores the split and decides the route atom over the whole
  presentation by `Form.Pres.askQ` (satisfiability over its resolved alternatives).  Every answer is
  correct (`splitWhole_agree`, from `Form.Pres.askQ_eq`), and it answers every validated question
  (`splitWhole_answers`).  It is not a reference search: it is the exact procedure of Boolean questions
  over presentations, applied without the split.

*No admissible situation* is an answer of both routes, from the global guard.  The setting is the value
`Setting.split`: identifiers `SplitRoute`, no resource policy.  Its account
(`Setting.Account.split`) has four classes: validation refusals; questions in the class of the inside
route over resolved presentations (answered by `split/inside`, which never declines there); questions in
that class over unresolved presentations, and questions outside it — an endpoint above an outside holder,
or an endpoint of unsettled existence (both answered by `split/whole`, which never declines on validated
questions, `splitWhole_answersAt`).  So every validated question is answered (`split_answers`).
<!-- END GENERATED: moduledoc Cascade.Answer.Split -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Joint -->
### Cascade.Answer.Joint — a joint question over structure, reference and attributed claims

A joint input `J` (an open presentation with descriptions, typed accounts, attributed reports and
supplied meanings) and a joint question `q` have the verdict `J.jVerdict q` under the supplied
meanings (`JointCorrect`).  An **answer** is that verdict when the supplied meaning lies within its
contracts wherever it matters on the potential-admission stratum
(`Form.Joint.JInput.SuppliedRelative`) and the verdict is also that of every completion-relative
reading of the domain slots (`Form.Joint.JInput.CRAdequate`): the joint setting's correctness is
`JointAdequate`, the conjunction of the three.  The second conjunct is not idle: without it the third
holds for every verdict when no reading is relative.  The stratum and the instances a reading must
respect are read off the meaning of the constraints, not their wording, so two constraint lists that
hold together under every reading of the slots give the same adequate answers
(`jointAdequate_repackage`).

* `jointInquiryRoute` wraps `Form.Joint.JInput.progress` on questions whose joint
  constraints use no domain slot.  It reaches the verdict exactly when its entry conditions hold
  (`Form.Joint.JInput.progress_verdict_iff`), and the verdict is completion-relative adequate by
  the sufficiency theorem (`Form.Joint.JInput.progress_crAdequate`), with the supplied meaning
  faithful (`Form.Joint.JInput.progress_suppliedRelative`).  It declines only for missing or
  defective supplied meaning (`jointInquiry_declines_supply`).  Its test of meaning is the library's
  pointwise one, so an unresolved refusal here may be conservative under the completion-relative
  standard (`Form.JointSlotsDemo.jbq_routes`).
* `jointCompletionRelativeRoute` is tried on every joint question and runs `Form.Joint.JInput.slotAdequacy`;
  it is registered after the slot-free route, so it decides the questions whose constraints use
  domain slots and the slot-free questions the pointwise test refuses.  It answers iff the needed
  supplies are in place (`Form.Joint.JInput.NeededSupplied`: a meaning, a contract and type content
  at every slot instance essential on the potential-admission stratum, and the needs from no slot)
  and the question has an adequate answer (`jointCompletionRelative_exact`).  Its agreement theorem
  rests on `Form.Joint.JInput.slotAdequacy_sound` and reaches no other route's.  It declines only for
  missing, unusable, unfaithful or unresolved supplied meaning (`jointCompletionRelative_declines_supply`),
  each outcome keeping its kind in the decline (`jointSlotsDecline`): the culprits of an unfaithful
  meaning, the contested answers of an unresolved one with the instances its contracts leave open.

Validation refuses malformed declarations and questions.  Neither route takes an allowance, so no
joint refusal is a resource refusal.  The two routes answer a validated joint question with `v`
exactly when the analysis is adequate with `v`, and every refusal records the analysis's outcome
(`jointRoutes_reply`); they answer iff the needed supplies are in place and the question has an
adequate answer (`jointRoutes_answers_iff`).  Equivalent constraint lists, equally well formed and
equally interpreted outside the slots, are answered alike, and refused for the same kind of reason
(`jointRoutes_repackage`); which of the two routes answers may differ, the verdict may not.

The setting is the value `Setting.joint`: route identifiers `JointRoute` (`joint/progress`,
`joint/completion-relative`), no resource policy (`Unit`).  The classes of the two routes overlap — the
completion-relative route is tried on every joint question — and `JointAdequate` is functional, so their
order changes which route answers, never the answer.  Its account (`Setting.Account.joint`) has three
classes: validation refusals; slot-free questions, covered by `joint/progress`; questions whose
constraints read domain slots, covered by `joint/completion-relative` — each route answers or declines
for a missing or defective supplied meaning, so neither class is claimed answered.
<!-- END GENERATED: moduledoc Cascade.Answer.Joint -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.RelationalQuestion -->
### Cascade.Answer.RelationalQuestion — a polar question over a declared family of finite relational structures

A question of the relational setting gives a signature by its arities (sorts and relation symbols are
numbered), the sorts of its constant names, a family of interpretations and a polar question in the
general language of `Cascade.Language`.  The family is either **listed** (explicit tables with
constraint sentences) or given by **interval supply** (known tuples, open tuples, constraint
sentences).  The answer is correct when it is the semantic verdict of the question over the family
the input denotes (`RelationalCorrect`, functional: `relationalCorrect_functional`).

The identifiers of the setting's routes (`RelationalRoute`) are declared here, so that each route can
be stated in a module of its own; the routes, their registry and the setting value are
`Cascade.Answer.Relational`.
<!-- END GENERATED: moduledoc Cascade.Answer.RelationalQuestion -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.RelationalImplication -->
### Cascade.Answer.RelationalImplication — a certified route for interval supply with implications

A route of the relational setting (`RelationalAsk`, correct when the answer is the semantic verdict
over the denoted family, `RelationalCorrect`), with the identifier `RelationalRoute.implication`.  Its class is
interval supply whose every constraint is an implication between ground atoms naming elements, and
whose three answer conditions each have an orientation along which no implication leads from a
positive to a negative symbol (`IntervalSpec.implicationApplies_iff`).  In its class it never
declines (`relationalImplication_answers`); it answers *no admissible situation* exactly when the
guard fails (`relationalImplication_noAdmissible_iff`); its counted work is bounded in the number of
implications alone (`IntervalSpec.implicationWork_le`).  Outside its class it declines with the
position of the first constraint that is not such an implication, or the answer condition whose
orientation an implication chain crosses (`relationalImplication_declines_iff`).  A listed family
is outside its class.

The registry of the setting (`Cascade.Answer.Relational`) tries it after `relational/extremal`, whose
class lies inside its own (with no constraint the class is the extremal class and the upper tables are
the extreme tables: `Cascade.Language.IntervalSpec.implicationApplies_of_nil`), and before
`relational/enumerated`, whose class contains it.
<!-- END GENERATED: moduledoc Cascade.Answer.RelationalImplication -->

<!-- BEGIN GENERATED: moduledoc Cascade.Language.ImplicationTable -->
### Cascade.Language.ImplicationTable — the constructed extremes of interval supply with implications

Interval supply (`IntervalSpec`) whose constraint sentences are **implications between ground
atoms** — sentences `¬ R(c̄) ∨ S(d̄)` whose constant names all denote — is decided exactly by
constructing the two extremes of `Cascade.Language.Implication`:

* **reachability with a counted bound** (`Reach`): a list of links is closed from a start list by
  passes over the links, stopping at the first pass that adds nothing; the result is the least
  closed list containing the start (`Reach.mem_reach_iff`), reached in at most `links + 1` passes
  (`Reach.passes_le`) of `links` examinations each;
* the tuples **forced** by the known ones (reachability forward from the known premises;
  `IntervalSpec.closure_iff`) and the tuples **excluded** because they lead to an impossible one
  (reachability backward from the impossible conclusions; `IntervalSpec.interior_iff`);
* the **guard** (`IntervalSpec.guardB_iff`): every forced tuple is possible; otherwise the verdict
  is *no admissible situation*;
* the **class test** for each answer condition (`IntervalSpec.fits_iff`): no chain of implications,
  read on symbols, leads from a symbol occurring positively in the condition to one occurring
  negatively.  This is exactly the existence of an orientation of the condition along which no
  implication leads downward; the orientation used is "reachable from a positive symbol"
  (`IntervalSpec.orient`);
* the **upper table** of each orientation (`IntervalSpec.upperTable_eq`), at which the condition is
  evaluated.

`IntervalSpec.implicationVerdict` returns the semantic verdict of the declared family whenever it
answers (`IntervalSpec.implicationVerdict_eq`); it answers exactly on its class
(`IntervalSpec.implicationApplies_iff`, `IntervalSpec.implicationVerdict_ok_iff`), and otherwise
refuses with the position of the first constraint that is not such an implication, or the answer
condition whose orientation an implication chain crosses.  Its counter `IntervalSpec.implicationWork`
counts link examinations and guard checks only, and is at most `5·k·(k + 1) + 2·k` for `k`
implications (`IntervalSpec.implicationWork_le`), independently of the number `n` of open tuples.
It omits work that grows with the tables:

* each link examination tests membership of two tuples in the growing reachability list (at most
  `2k` entries);
* each possibility test `IntervalSpec.upB` (for the impossible conclusions and for the guard, at
  most `3k` tests) searches the known tuples of the symbol and the list of all `n` open tuples;
  each known test `IntervalSpec.loB` searches the known tuples;
* building an upper table tests every known and open tuple of each symbol oriented upward against
  the excluded list (at most `2k` entries), so it reads all `n` open tuples;
* the three answer conditions are evaluated on these tables, at a cost that depends on the formula
  and grows with the tables.

So the procedure's running time is not bounded by a function of `k` alone; the counter bounds the
reachability part only (`Cascade.Language.Examples.Implication.wide_counter`).
<!-- END GENERATED: moduledoc Cascade.Language.ImplicationTable -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Relational -->
### Cascade.Answer.Relational — polar questions over finite families of finite relational structures

The question (`RelationalAsk`), its correctness relation (`RelationalCorrect`: the semantic verdict over
the family the input denotes) and the identifiers of the routes (`RelationalRoute`) are
`Cascade.Answer.RelationalQuestion`; the implication route is `Cascade.Answer.RelationalImplication`.
This module states the other three routes, the registry, the setting value and its account.

Validation refuses a question or constraint that is not well typed for the declared arities and
constant sorts.  Four routes, tried in order:

* `relational/listed` — every listed family; never declines (`relationalListed_answers`);
* `relational/extremal` — interval supply without constraints, every answer condition
  polarity-consistent: three evaluations at extreme tables, whatever the number of open tuples;
  never declines in its class (`relationalExtremal_answers`);
* `relational/implication` — interval supply whose every constraint is an implication between ground
  atoms naming elements, and whose answer conditions each have an orientation that no implication
  chain crosses: the forced and excluded tuples, the guard, three evaluations at constructed upper
  tables; its counted work is bounded in the number of implications alone; never declines in its
  class (`relationalImplication_answers`), and answers *no admissible situation* exactly when the
  guard fails (`relationalImplication_noAdmissible`);
* `relational/enumerated` — every interval supply: one evaluation per subset of the open tuples
  (`2 ^ n` for `n` open tuples), declining at the open-tuple allowance of the policy
  (`relationalEnumerated_declines_resource`) and answering within it (`relationalEnumerated_answers`).

Every answer is the semantic verdict (`relationalListed_agree`, `relationalExtremal_agree`,
`relationalImplication_agree`, `relationalEnumerated_agree`); a decline is never an answer.

The setting is the value `Setting.relational`: route identifiers `RelationalRoute`, resource policy
`RelationalPolicy` (the open-tuple allowance of enumeration; 16 by default).  The class of the listed
route is disjoint from the other three; the extremal class lies inside the implication class, which
lies inside the enumeration class (`extremal_within_implication`, `implication_within_enumerated`),
and `RelationalCorrect` is functional, so the order of the three changes the cost, never the answer.
The account (`Setting.Account.relational`) has five classes: validation refusals, listed families
(`relational/listed`, never declines), interval supply in the extremal class (`relational/extremal`,
never declines), other interval supply in the implication class (`relational/implication`, never
declines), other interval supply (`relational/enumerated`, declines only at its allowance, and answers
under every allowance at least the question's open tuples, `relationalEnumerated_above`).  The first
three of these classes are claimed *answered*, the last *covered*.
<!-- END GENERATED: moduledoc Cascade.Answer.Relational -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Supplied -->
### Cascade.Answer.Supplied — reference questions over declared suppliers of the structural relations

A question of this setting (`SuppliedAsk`) gives a reference input (`Cascade.Reference.InputA`),
a declared family of suppliers of the four structural relations
(`Cascade.Reference.SupplierFamily`: one atom table, a listed family of tables, or an interval of
known and possible entries) and a polar question.  The answer is correct when it is the semantic
verdict over the pairs (supplier of the family, admissible interpretation)
(`SuppliedCorrect`, `Cascade.Reference.semanticAnswerOver`).  The suppliers are declared: nothing
here computes the structural relations from another structure.

**Validation** (`validateSupplied`), in this order:
* a family that fails admission (`SupplierFamily.problems`) → `malformed`;
* an input that is not well formed for the declared wholes (`Supplied.checkWF`) → `malformed`;
* a question that calls a law the input does not supply, or with another arity
  (`Supplied.callsSupplied`) → `missingMeaning`;
* a question that mentions an undeclared description or whole, or an unbound variable
  (`Supplied.checkQ`) → `outOfScope`.

**The route** `supplied/evaluator` (`suppliedRoute budget openEntries`; the setting registers it with
the budget `some states` of its policy): its class is every question of the setting; it runs
`Cascade.Supplied.runFamily` with the state budget for each search and the allowance `openEntries` on
the relevant open entries of an interval.  Every answer is correct
(`supplied_agree`); after validation it declines only at one of these two allowances
(`supplied_declines_resource`), and without a state budget, within the allowance, it always answers
(`supplied_answers`).  The registered, budgeted route answers too, under large enough allowances: every
question has a state budget above which the budgeted procedure is the unbudgeted one
(`suppliedExec_budget_enough`, from `Cascade.Supplied.runFamily_budget_enough`) — the largest frontier
of its unbudgeted searches, which is not computed in advance — so every validated question is answered
with the semantic verdict under every policy allowing at least that budget and at least its relevant
open entries (`supplied_answers_above`, `supplied_askWith_above`), and an answer under one policy is
given under every larger one (`supplied_mono`).  *No admissible situation* is an answer: an empty
listed family, or an input no interpretation admits under any supplier.  A contradictory interval (an
entry known to hold but not possible) is refused at validation: it declares no meaning of the
structural relations, which is a defective supply, not an empty family of situations.

The setting is the value `Setting.supplied`: identifiers `SuppliedRoute`, resource policy
`SuppliedPolicy` (a state allowance per search and an allowance on relevant open entries, by default
100000 and 16, ordered by `SuppliedPolicy.le`).  Its account (`Setting.Account.supplied`) has two
classes: validation refusals, and every other question, covered by `supplied/evaluator`, which declines
there only at an allowance and answers above a large enough one (`suppliedEvaluator_above`).
<!-- END GENERATED: moduledoc Cascade.Answer.Supplied -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Tree -->
### Cascade.Answer.Tree — a question about one node of a tree-structured family

A question about the value at one node of a tree-structured family (`Cascade.TreeFamily.NodeQuestion`:
a tree of parts with local values and edge compatibilities, a path naming a node, and a question about
that node's value) is answered by the verdict over the node's exact feasible values
(`Cascade.TreeFamily.Tree.fieldAt`).  An answer is correct when it agrees with the verdict of the
question over the explicit joint family (`NodeQuestion.Correct`; agreement is `Cascade.Listed.Agree`:
the same kind of verdict, the same determined answer, and the same possible answers, in any order).  A
list of possible answers that differs from the true one other than in order is not correct
(`treeLocal_possible_answers_matter`).  *No admissible situation* is an answer.

The setting is a family of values, `Setting.tree α A`, indexed by the type of local values and the
type of answers: identifiers `TreeRoute`, no resource policy, validation `validateTree` (a path that
names no node of the tree is malformed), and one route, `tree/local-field` (`treeLocalFieldRoute`):
upward messages, rerooting at the node, the node's exact feasible values.  Every answer is correct
(`treeLocalField_agree`, from `Cascade.TreeFamily.Tree.fieldAt_correct`); the route declines exactly
on paths that name no node (`treeLocalField_declines_iff`), so on validated questions it always
answers.  The counted form of its pass computes the same feasible values
(`Cascade.TreeFamily.Tree.feasibleAtCount_fst`) with at most `Σ |D_u|·|D_v|` compatibility evaluations over
the edges (`Cascade.TreeFamily.Tree.feasibleAtCount_snd_le`); the joint family is never listed.  The account
(`Setting.Account.tree`) has two classes: validation refusals, and every other question, answered by
the route, which never declines there.
<!-- END GENERATED: moduledoc Cascade.Answer.Tree -->


## 1.8 Coverage, inventory, checked inputs and inquiry

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Coverage -->
### Cascade.Answer.Coverage — which questions the certified routes of `Cascade.ask` cover

**The authority is the account of each setting.**  Every setting of `Cascade.ask` carries an account
(`Setting.Account`, listed in `AskSetting.all`): a finite list of classes of its questions, a total
classification, and for each class a claim proved from the setting's registry —

* **answers** (`Setting.Claim.answers r h`) — `h` proves, for every policy and every question of the
  class, that the question passes validation and that the route `r` is registered, accepts the question
  by its class test, and never declines it (`Setting.AnswersAt`).  By `Setting.AnswersAt.reply` the
  dispatcher then answers the question (correctly, `Setting.askWith_sound`);
* **covers** (`Setting.Claim.covers r h above`) — `h` proves the same except that the route may decline
  the question at an allowance or for a missing or defective supplied meaning (`Setting.CoversAt`).  By
  `Setting.CoversAt.reply` the dispatcher then answers the question or refuses it after validation with
  `r`'s reason an allowance or a missing or defective supply — never `outsideClass`.  This promises no
  answer: a route that declines every question at an allowance covers every question.  Where `above`
  is given (`Setting.AnswersAbove`), it proves that `r` answers every question of the class under every
  policy above one depending on the question, in a stated order of allowances;
* **invalid** — validation refuses every question of the class, before any route runs
  (`Setting.askWith_invalid`); the named gap `invalid` (out of scope);
* **gap** — no question-directed route, with the name of the gap: leaf claims whose body is neither
  positive existential nor universal over a positive existential matrix (`leaf-body`).

`AskSetting.reply` states the claim of its class for every question of `Cascade.ask`.  The classes are
stated exactly: validation refusals, then the classes of validated questions by the features the routes'
class tests read (for polar questions, whether the family is free and the shape of the question; for
relational questions, whether the family is listed, extremal, implication or general interval supply;
and so on, as each setting's module states).  Every class of validated questions of the library's
settings but one is answered or covered; the one named gap is a class of leaf claims.  Ten classes are
answered; the others are covered, and two of these — general interval supply of the relational setting
and the supplied setting — are proved answered under every large enough allowance
(`Cascade.Answer.relationalEnumerated_above`, `Cascade.Answer.suppliedEvaluator_above`); the counts
are `coverage_counts`.

An answering or covering claim is not a cost claim.  Several covering routes search:
`polar/mentioned-descriptions` on the mention view, `which/status` and `orgs/listed` once per description or alternative, and
`polar/relevance-closure` on the question's relevance closure and, separately, on the rest of the input;
when the closure is the whole reduced problem, that route's first search is a frontier search of all of
it.  No theorem bounds the cost of any route as a function of the input.

A reference fallback registered by the default policy (`RouteInfo.fallback`) may still answer a question
under its allowance; that is **not** question-directed coverage and no claim counts it as such.

The table this module computes (`coverageRows`) is a report read off the accounts; it is what the
documentation prints.  The build fails if an answering or covering claim loses its registered route (its
proof no longer exists), if a class is added without a claim (the account stops being exhaustive), or if a cited Lean
name does not exist.
<!-- END GENERATED: moduledoc Cascade.Answer.Coverage -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Inventory -->
### Cascade.Answer.Inventory — procedures and reserved topics, named

Two tables, each a Lean value whose names are resolved when this module is elaborated:

* `procedures` — every procedure that answers or helps answer a question, with its role: the procedure
  of a route of `Cascade.ask` (named by the route's declaration, which the info of its setting
  documents: `procedures_routes_declared`), a stage of one, a procedure not wired as a setting (each a
  named gap or a stated exclusion), inquiry, or the reference evaluator.
* `Reserved` — questions the public language does not express: counting descriptions (developed
  mathematics, not a question of `Cascade.ask`), counting distinct bearers and asking about
  unreferred bearers (open mathematics).

What is documented of each route — the question it answers, its declaration, its agreement theorem,
its class test, its procedure and the reasons it may decline — is the `info` of its setting
(`Setting.info`, read through `AskSetting.all`).  That each named agreement theorem *is* the `agree`
field of the named route is checked mechanically (`Audit.lean`, `#check_route_links`).
<!-- END GENERATED: moduledoc Cascade.Answer.Inventory -->

<!-- BEGIN GENERATED: moduledoc Cascade.Checked -->
### Checked inputs: validation once, for many questions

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
<!-- END GENERATED: moduledoc Cascade.Checked -->

<!-- BEGIN GENERATED: moduledoc Cascade.Inquire -->
### Cascade.Inquire — how a question may be settled (`Cascade.inquire`)

`Cascade.inquire` is not an answering entry.  It reports, for a polar question and a catalogue of
observation schemas, what could settle the question: the needs of the question, the relevant
descriptions, the reference fields of focus descriptions, and for each schema whether its outcomes
would split or reduce the current possibilities (`Inquiry.inspect`).  The report also carries the
verdict computed along the way and a **ranking** of the schemas.

* The verdict field is sound under any allowance (`inquire_verdict_sound`) and is the reference
  outcome when unbudgeted (`Inquiry.inspect_verdict_eq_run`).  To *answer* a question, use
  `Cascade.ask`.
* The schema analyses are exact where all their slices were computed (`Inquiry.inspect_schema_sound`).
* **The ranking has no theorem.**  It is an ordering heuristic over the analyses, not a claim that
  one observation is better than another.
<!-- END GENERATED: moduledoc Cascade.Inquire -->


## 1.9 What a reply rests on, and what it speaks of

The reply of `Cascade.ask` is correct over the **declared** family.  Two things it does not say are returned beside it by
`Cascade.askScoped` and `Cascade.askCellScoped`; in both, the reply itself is exactly the unscoped reply
(`Cascade.askScoped_reply`, `Cascade.askCellScoped_reply`).  The contract of the scope report is proved once for every
setting with a lawful premise catalogue; the catalogues of the relational, supplied and polar settings are below.  The
adverse cases — alternative and synergistic added premises, an emptying hypothesis, untagged premises, a refused
comparison run, a listed and an unlisted bearer of the empty signature, a changed listing — are `LEAN/tests/ReplyScope.lean`
and `LEAN/tests/CellScope.lean`; planted false claims fail to elaborate in `LEAN/controls/` (`FalseScopeWarranted.lean`,
`FalseScopeEssential.lean`, `FalseEmptyDetermined.lean`, `FalseCellListed.lean`, `FalseUnclassifiedListed.lean`, `ListingHypothesisNeeded.lean`).

**Cost.**  A scope report runs the setting at most twice more for the scope, and once more per premise that is not warranted
(added or untagged) for the single removals; each run is the setting's own dispatcher under the same policy, with its own allowances.  No support is enumerated.

### Cascade.Answer.Scope — what a reply rests on: warranted supply, added supply, and what was not analysed

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Scope -->
### Cascade.Answer.Scope — what a reply rests on: warranted supply, added supply, and what was not analysed

A correct answer over a declared family can rest on premises that a reader of the record does not
accept: a modelling convention, a hypothesis added to make the question answerable.  The reply of a
setting does not say so; this module returns, beside the unchanged reply, a **scope report** that does.

**Statuses are supplied.**  Each premise of a question is tagged with a `Status` — `recorded`,
`justified` (independently of the record), `convention`, `hypothetical`, or `unknown` (no tag
supplied).  A tag is information given to Cascade, not a fact Cascade establishes: `recorded` does not
make the record true, and no tag makes the model exhaustive.  Recorded and justified premises are
**warranted**; conventions and hypotheses are **added**.

**Catalogues.**  A setting is analysed through a `Catalogue`: every question has premises numbered
`0 … size q - 1`, and `keep q K` is the same question with only the premises whose number satisfies
`K`.  Two laws are required: keeping every premise gives the question back (`keep_all`), and `keep`
reads `K` only below `size q` (`keep_congr`).

**The report** (`askScoped`).  The reply is exactly the setting's reply (`askScoped_reply`).  When it is
an answer `a`, the scope is one of:

* `onlyWarranted` — every premise is warranted; the answer uses no added supply
  (`scope_onlyWarranted`);
* `warranted` — the question with only its warranted premises receives the same answer `a`
  (`scope_warranted`): the added and unclassified premises are not needed for it;
* `restsOnAdded b` — with every added premise removed (unclassified ones kept) the question receives
  `b ≠ a` (`scope_restsOnAdded`); where answers are unique, `a` is then *not* the answer under the
  premises that were not added (`scope_restsOnAdded_not`);
* `dependsOnUnclassified b` — the warranted premises alone give `b ≠ a`, while the warranted and
  unclassified premises together give `a` (`scope_dependsOnUnclassified`): whether the answer rests on
  added supply depends on statuses that were not supplied;
* `notAnalysed` — a comparison run was refused; no dependence is claimed (`scope_notAnalysed`).

A refused reply has scope `noAnswer` (`scope_noAnswer_iff`).  For each premise that is not warranted —
added or untagged — the report also records what removing it **alone** does (`ablations`; one entry per
such premise, `ablations_cover`), so an untagged premise the answer needs is visible even when the scope
is `restsOnAdded`, which is decided first: `needed b` — the answer becomes `b ≠ a`
(`ablation_needed`); `dispensable` — the answer stays (`ablation_dispensable`); or `notRun` with the
refusal.  Single removals and the joint removal answer different questions: two added premises that
each exclude the same answers are each dispensable and jointly needed — alternative supports, in the
sense of `Cascade.Support` — so `restsOnAdded` with every ablation `dispensable` is consistent, and is
reported as such.

**What the report does not claim.**  It compares the setting's own answers under fewer premises.
Every statement is relative to the declared model — candidate lists, the structure supplied, the
definitional laws, and whatever the catalogue does not number — and to the supplied tags.  Recorded and
justified premises are never removed.  A `warranted` report is not a
claim that the answer is true of the world, and a `restsOnAdded` report is not a claim that any one
added premise is essential.  The theorems hold for every setting and every catalogue satisfying the
two laws; they are proved once, from `Setting.askWith_sound`.
<!-- END GENERATED: moduledoc Cascade.Answer.Scope -->

### Cascade.Answer.RelationalScope — the scope of a relational answer

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.RelationalScope -->
### Cascade.Answer.RelationalScope — the scope of a relational answer

The premises of a relational question are its constraint sentences, numbered in order; the tables of a
listed family and the known and open tuples of interval supply are the declared model, not premises.
`relationalCatalogue` keeps a subset of the constraint sentences, and the scope report of
`Cascade.Answer.Scope` then says whether the verdict is established by the warranted sentences alone.

**The kept question is the question over the family the kept sentences admit**
(`mem_keepConstraints_denote`): a structure belongs to it exactly when it belongs to the model with no
constraint and satisfies every kept sentence.  This is the family `Γ_S` of a premise set `S` in
`Cascade.Support`, with the constraint-free model as background; so the warranted-only answer is the
answer over the family of the warranted premises, and `restsOnAdded` says that no support of the
exclusion lies inside the premises that were not added (`Cascade.Support.recorded_iff_support`).
<!-- END GENERATED: moduledoc Cascade.Answer.RelationalScope -->

### Cascade.Answer.SuppliedScope — the scope of an answer over declared suppliers

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.SuppliedScope -->
### Cascade.Answer.SuppliedScope — the scope of an answer over declared suppliers

The premises of a reference question over a declared family of suppliers are its constraints,
numbered `0 … c - 1`, then its reports, numbered `c … c + r - 1`; the candidate lists, the source
policies, the laws and the declared suppliers are the model.  `suppliedCatalogue` keeps a subset of
the premises.  An interpretation is admissible for the kept input under a supplier exactly when it
meets the candidate lists and existence, every kept constraint and every kept report
(`admissibleA_keepPremises_iff`).
<!-- END GENERATED: moduledoc Cascade.Answer.SuppliedScope -->

### Cascade.Answer.PolarScope — the scope of a polar answer about one interpreted organization

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.PolarScope -->
### Cascade.Answer.PolarScope — the scope of a polar answer about one interpreted organization

The premises of a polar question are its **constraints**, numbered `0 … c - 1`, then its **reports**,
numbered `c … c + r - 1`.  The candidate lists, the organization, the source policies and the
definitional laws are the declared model, not premises; a closure of a candidate list that should be
analysed is written as a constraint ("`d` does not denote the extra candidate").  `polarCatalogue` keeps
a subset of the premises; removing a report removes what it imposes.

**The kept question is the question over the family the kept premises admit**
(`admissible_keepPremises_iff`): an interpretation is admissible for it exactly when it meets the
candidate lists and existence, every kept constraint, and every kept report under its source's policy.
With the background "candidate lists and existence", this is the family `Γ_S` of `Cascade.Support`.
<!-- END GENERATED: moduledoc Cascade.Answer.PolarScope -->

### Cascade.AskScoped — asking a question, with what its answer rests on and what it speaks of

<!-- BEGIN GENERATED: moduledoc Cascade.AskScoped -->
### Cascade.AskScoped — asking a question, with what its answer rests on and what it speaks of

`Cascade.ask` returns an answer proved correct for its setting over the **declared** family.  Two things
the reply does not say are returned here, beside the unchanged reply.

**What the answer rests on** (`Cascade.askScoped`).  For polar, relational and supplied questions the
caller tags each premise — constraints and reports, or constraint sentences — with its supplied status
(`Cascade.Answer.Status`: recorded, justified, convention, hypothetical, unknown), and receives the reply
of `Cascade.ask` together with a `Cascade.Answer.ScopeReport`: whether the answer is established by the
warranted premises alone, rests on added supply, depends on premises whose status was not supplied, or
could not be analysed, and what removing alone each premise that is not warranted (added or untagged)
does.  The contract is
`Cascade.Answer.Setting.askScoped` and its theorems (`scope_warranted`, `scope_restsOnAdded`,
`scope_dependsOnUnclassified`, `scope_notAnalysed`, `ablation_needed`, `ablation_dispensable`).  Other
settings return their reply with `notOffered`: no dependence is claimed.

**What an answer over a generated classification speaks of** (`Cascade.askCellScoped`).  A question
asked of the organization generated from a finite classification
(`Organization.CellGen.Spec.org`) receives the polar reply together with the marker
`Organization.CellGen.CellScope`: `listed` — the answer is the same over every listing extension
(`askCellScoped_listed`); `unlisted bs` — these candidate bearers are not listed, and every structural
atom about them is false by construction (`askCellScoped_unlisted`); `cellBlobs` — the question reads
cells by number; `unclassifiedAlong` — every candidate is listed, but some are in no class of a
perspective the question reads, so a *no* about them along it says only that the classification puts them
in none of its classes (`askCellScoped_unclassifiedAlong`).  `listed` is returned only when every
candidate bearer is in some class of each perspective read (`askCellScoped_listed_covered`).

In every case the reply is exactly the reply of the unscoped entry (`askScoped_reply`,
`askCellScoped_reply`).
<!-- END GENERATED: moduledoc Cascade.AskScoped -->

### Organization.CellScope — what an answer over a generated cell organization speaks of

<!-- BEGIN GENERATED: moduledoc Organization.CellScope -->
### Organization.CellScope — what an answer over a generated cell organization speaks of

The generator `Organization.CellGen.Spec.org` turns a finite classification into an interpreted
organization.  Four things are distinct there:

* the **carrier** — every natural number may be a bearer;
* the **listed bearers** `S.bs` — the only bearers the organization places anywhere;
* **classification membership** `S.cls k b` — what the classification says of a bearer;
* **existence and denotation** — facts about interpretations, not about the organization.

The generated organization places a bearer only if it is listed (`unlisted_nowhere`), so every
structural atom about an unlisted bearer is false (`unlisted_holds_nowhere`).  A *determined no* about
an unlisted bearer's class is therefore a statement about the **listing**, not about the classification
and not about the bearer: an unlisted bearer and a listed bearer in no class answer every question at
the root, the perspectives and the classes alike (`emptySignature_agree`), and listing a bearer can turn
*no* into *yes* (`listing_changes_atom`).

**The scoped contract.**  The root, the perspectives and the classes are the **class blobs**: their
numbers do not depend on the listing (`classBlobBound`); the cells are numbered after them, by realized
signature.  At a class blob, constituency of a listed bearer is exactly what the classification says
(`constituent_classBlob_iff`), and the other structural atoms reduce to it (`member_iff_constituent`,
`reaches_iff_constituent`, `not_inComponent`).  Hence, if every candidate bearer of a question is
listed and the question, its constraints and its laws read only class blobs, its verdict is the same
over every **listing extension** — every specification with the same perspectives and classes that lists
more bearers and classifies the listed ones as before (`listing_invariant`).

The listing marker `cellScope` says which case a question is in: `listed` when the hypotheses of
`listing_invariant` hold, so the answer speaks of the classification (`cellScope_listed`); `unlisted bs`
naming the candidate bearers outside the listing, at which every structural atom is false
(`cellScope_unlisted`, `unlisted_holds_nowhere`); or `cellBlobs Xs` when the question reads cells by
number, so the answer speaks of this listing's cells.  The public path that asks a question of a
generated organization and returns the marker beside the unchanged reply is
`Cascade.askCellScoped` (`Cascade.AskScoped`).  No existence law is added and the record is not closed: an unlisted bearer is
reported, not classified.  `unclassifiedAlong gs` names listed candidates in no class of a perspective
the question reads (`cellScope_unclassifiedAlong`); `listed` requires every candidate to be in some class
of each perspective read (`cellScope_listed_covered`).  A classification decides every membership of a
listed bearer, so a record that leaves some classes of a perspective open for a bearer is not represented
by one specification: split the perspective, or supply an interval of suppliers.
<!-- END GENERATED: moduledoc Organization.CellScope -->
