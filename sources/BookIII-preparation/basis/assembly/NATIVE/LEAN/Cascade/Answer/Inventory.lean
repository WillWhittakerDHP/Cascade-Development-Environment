import Cascade.Answer.Coverage
import Cascade.DescriptionCount
import Cascade.Inquire
import Cascade.Standin.Summary
import Cascade.Standin.HandoffExec
import Form.Ops.Alternatives
import Form.Public
import Cascade.Listed
import Ops.Select
import Cascade.Standin.Abstraction

/-!
# Cascade.Answer.Inventory — routes, procedures and reserved topics, named

Three tables, each a Lean value whose names are resolved when this module is elaborated:

* `RouteId.info` — for every route of `Cascade.ask`: the question it answers, the declaration of
  the route, its agreement theorem, its class test, its procedure and the reasons it may decline.
  That each named agreement theorem *is* the `agree` field of the named route is checked
  mechanically (`Audit.lean`, `#check_route_links`).
* `procedures` — every procedure that answers or helps answer a question, with its role:
  a route of `Cascade.ask`, a stage of one, a procedure not wired as a setting (each a named gap or
  a stated exclusion), inquiry, or the reference evaluator.
* `Reserved` — questions the public language does not express: counting descriptions (developed
  mathematics, not a question of `Cascade.ask`), counting distinct bearers and asking about
  unreferred bearers (open mathematics).
-/

namespace Cascade.Answer
open Cascade

structure RouteInfo where
  question : String
  routeDecl : Lean.Name
  agreement : Lean.Name
  classTest : String
  procedure : String
  declines : String

def RouteId.info : RouteId → RouteInfo
  | .polarOneDescription => ⟨"polar: is one description's bearer in a region, a member, a component, within bounded passage; does it refer, to this bearer?",
      ``Cascade.Answer.oneDescriptionRoute, ``Cascade.Answer.oneDescription_agree,
      "free family; acyclic organization; presupposition tt; body a unary reference formula about one literal description",
      "global guard, then one organization query per candidate of the description",
      "never (oneDescription_answers)"⟩
  | .polarUnaryQuantifier => ⟨"polar: does some / does every declared description satisfy a unary reference formula?",
      ``Cascade.Answer.unaryQuantifierRoute, ``Cascade.Answer.unaryQuantifier_agree,
      "free family; acyclic organization; exactly ⟨tt, someQ tt φ⟩ or ⟨tt, allQ tt φ⟩ with φ unary reference",
      "global guard, then the description-count interval [countLo, countHi]",
      "never (unaryQuantifier_answers)"⟩
  | .polarQualified => ⟨"polar: does some / does every declared description satisfying κ satisfy φ, for unary reference formulas κ and φ?",
      ``Cascade.Answer.qualifiedRoute, ``Cascade.Answer.qualified_agree,
      "free family; acyclic organization; exactly ⟨tt, someQ κ φ⟩ or ⟨tt, allQ κ φ⟩ with κ and φ unary reference",
      "global guard, then the description-count interval of κ ∧ φ (some) or ¬κ ∨ φ (every)",
      "never (qualified_answers)"⟩
  | .polarClosure => ⟨"polar: every validated question, answered on its relevance closure",
      ``Cascade.Answer.closureRoute, ``Cascade.Answer.closure_agree,
      "acyclic organization (every validated question)",
      "Inquiry.closureRunW: apparent existence and attribute couplings eliminated under the polarity certificate; one frontier search on the answer variable's component, one on the rest (separated guard), each in the order of smallest estimated frontier among three checked candidates; state allowance each, counted-work allowance for both",
      "state or counted-work allowance only (closure_declines_resource)"⟩
  | .polarMentioned => ⟨"polar: any quantifier-, law- and exists_-free question (co-reference, attributes, several descriptions, presuppositions)",
      ``Cascade.Answer.mentionedRoute, ``Cascade.Answer.mentioned_agree,
      "free family; question in the mention fragment",
      "global guard, then the reference search on the mention view (state allowance)",
      "state allowance only (mentioned_declines_resource)"⟩
  | .polarSeparated => ⟨"polar: any question whose grounded constraints separate on the computed component (expert registry)",
      ``Cascade.Answer.separatedRoute, ``Cascade.Answer.separated_agree,
      "well formed; Inquiry.sepOK on the computed component",
      "Inquiry.localVerdict: a full guard search, then the reference search on the component (state allowance)",
      "state allowance"⟩
  | .polarReference => ⟨"polar: every validated question (reference fallback)",
      ``Cascade.Answer.referenceRoute, ``Cascade.Answer.reference_agree,
      "every question",
      "Cascade.Reference.runWStats: the reference search with the state allowance and the counted-work allowance",
      "state or counted-work allowance, naming which"⟩
  | .whichStatus => ⟨"which: the exact status of every declared description",
      ``Cascade.Answer.whichStatusRoute, ``Cascade.Answer.whichStatus_agree,
      "well formed; which-scope check",
      "Cascade.Answer.statusList: the relevance closure per description (state allowance each)",
      "state allowance only, naming the description and the allowance (whichStatus_declines_resource)"⟩
  | .whichReference => ⟨"which: every validated which question (reference fallback)",
      ``Cascade.Answer.whichReferenceRoute, ``Cascade.Answer.whichReference_agree,
      "well formed; which-scope check",
      "Inquiry.whichStatus: one reference search per description (state allowance each)",
      "state allowance only, naming the description and the allowance (whichReference_declines_resource)"⟩
  | .requestDirect => ⟨"request with supplied link meanings, of the direct shape",
      ``Cascade.Answer.requestDirectRoute, ``Cascade.Answer.requestDirect_agree,
      "direct shape (Ops.shapeOf)",
      "Combined.Public.publicT with the counted-work allowance",
      "missing meaning (blocked), outside its certified class, or the work allowance"⟩
  | .requestPreparedClosure => ⟨"request with supplied link meanings, any shape",
      ``Cascade.Answer.preparedClosureRoute, ``Cascade.Answer.preparedClosure_agree,
      "every request",
      "Cascade.Answer.preparedClosureRun: preparation (Combined.Public.prepareW), then Inquiry.closureRun on the prepared question; state allowance for each of its two searches",
      "missing or defective supplied meaning (blocked), or the state allowance (preparedClosure_declines_supply)"⟩
  | .requestPrepared => ⟨"request with supplied link meanings, any shape (reference fallback)",
      ``Cascade.Answer.requestPreparedRoute, ``Cascade.Answer.requestPrepared_agree,
      "every request",
      "Combined.Public.generalT: preparation, then the reference search (state allowance)",
      "missing meaning (blocked) or the state allowance"⟩
  | .standinUnion => ⟨"bounded route question over a finite union of route stand-ins, every named endpoint a definite referent; endpoints of unsettled existence (inapplicable is an answer) and gated edges over a world input, correlated with structure through the alternatives",
      ``Cascade.Answer.standinUnionRoute, ``Cascade.Answer.standinUnion_agree,
      "the world input, if any, is well formed",
      "Cascade.Standin.askUnion: per alternative the top, middle and bottom completions, and the world searches by the relevance closure; alternative allowance and state allowance",
      "the alternative allowance, a world search's state allowance, or gated edges without a world input (standinUnion_declines_supply)"⟩
  | .standinCandidates => ⟨"the same bounded route question with the endpoint lists read as candidate sets: does some present source candidate reach some present target candidate? (inapplicable where no source or no target candidate is present)",
      ``Cascade.Answer.standinCandidatesRoute, ``Cascade.Answer.standinCandidates_agree,
      "the world input, if any, is well formed",
      "Cascade.Standin.askUnionCandidates: per alternative the top, middle and bottom completions with the candidate presupposition, and the same world searches; alternative allowance and state allowance",
      "the alternative allowance, a world search's state allowance, or gated edges without a world input (standinCandidates_declines_supply)"⟩
  | .listedOrganizations => ⟨"polar question over a listed family of alternative organizations",
      ``Cascade.Answer.listedOrganizationsRoute, ``Cascade.Answer.listedOrganizations_agree,
      "port-only question; every alternative has the ports, is well formed and keeps the question in scope",
      "Cascade.Alternatives.runF: one reference search per alternative (state allowance each)",
      "state allowance only (listedOrganizations_declines_resource)"⟩
  | .presentationBoolean => ⟨"Boolean question over every completion of an open presentation",
      ``Cascade.Answer.presentationBooleanRoute, ``Cascade.Answer.presentationBoolean_agree,
      "well declared; every name of the question declared",
      "Form.Pres.askQ: satisfiability over the resolved alternatives (no allowance)",
      "never on validated questions (presentationBoolean_answers)"⟩
  | .jointInquiry => ⟨"joint question over structure, reference and attributed claims",
      ``Cascade.Answer.jointInquiryRoute, ``Cascade.Answer.jointInquiry_agree,
      "joint constraints use no domain slots",
      "Form.Joint.JInput.progress (no allowance)",
      "missing or defective supplied meaning, named (jointInquiry_declines_supply); domain-slot constraints"⟩
  | .jointCompletionRelative => ⟨"every validated joint question the slot-free route does not answer: answered exactly when the needed supplies are in place (Form.Joint.JInput.NeededSupplied: well-formedness, the needs from no slot, and a meaning, a contract and type content at every slot instance essential on the potential-admission stratum), the supplied meanings lie within their contracts at those instances, and every completion-relative reading gives one verdict (jointCompletionRelative_exact)",
      ``Cascade.Answer.jointCompletionRelativeRoute, ``Cascade.Answer.jointCompletionRelative_agree,
      "every joint question (tried after joint/progress)",
      "Form.Joint.JInput.slotAdequacy: the needed supplies (instances essential on the potential-admission stratum, decided by the expansion), faithfulness there, then the exact criterion by expansion of the slot instances read under each reference assignment (exponential; no allowance)",
      "malformed input; a missing or unusable needed supply, named; the culprits of an unfaithful meaning; an unresolved meaning with its contested answers and the instances left open (jointCompletionRelative_declines_supply)"⟩
  | .relationalListed => ⟨"polar question over a listed family of finite relational structures with constraint sentences",
      ``Cascade.Answer.relationalListedRoute, ``Cascade.Answer.relationalListed_agree,
      "the family is listed",
      "Cascade.Language.Listed.verdict: evaluation of the question on every listed table that satisfies the constraints (no allowance)",
      "never in its class (relationalListed_answers)"⟩
  | .relationalExtremal => ⟨"polar question over interval supply (known and open tuples) without constraints, every answer condition polarity-consistent",
      ``Cascade.Answer.relationalExtremalRoute, ``Cascade.Answer.relationalExtremal_agree,
      "interval supply, no constraints, each answer condition polarity-consistent (Cascade.Language.IntervalSpec.extremalApplies)",
      "Cascade.Language.IntervalSpec.extremalVerdict: three evaluations at extreme tables, independent of the number of open tuples",
      "never in its class (relationalExtremal_answers)"⟩
  | .relationalEnumerated => ⟨"polar question over interval supply with constraint sentences",
      ``Cascade.Answer.relationalEnumeratedRoute, ``Cascade.Answer.relationalEnumerated_agree,
      "interval supply",
      "Cascade.Language.IntervalSpec.enumVerdict: one evaluation per subset of the open tuples (2^n), under the open-tuple allowance",
      "the open-tuple allowance only (relationalEnumerated_declines_resource)"⟩

/-- Roles of procedures with respect to `Cascade.ask`. -/
inductive ProcRole where
  /-- the procedure of a route of `Cascade.ask` -/
  | route (r : RouteId)
  /-- a stage inside a route -/
  | stage
  /-- answers a kind of question that is not a setting of `Cascade.ask`; the reason is given -/
  | unwired
  /-- reports how a question may be settled; not a verdict -/
  | inquiry
  /-- the reference evaluator (diagnostic and fallback) -/
  | reference
  deriving Repr

structure Procedure where
  decl : Lean.Name
  role : ProcRole
  note : String

/-- **The procedures, by role.** -/
def procedures : List Procedure := [
  ⟨``Cascade.Reference.run, .reference, "the reference evaluator; behind polar/reference, which/reference, request/prepared and orgs/listed; diagnostic"⟩,
  ⟨``Inquiry.closureRunW, .route .polarClosure, "relevance closure: apparent couplings eliminated, the answer block searched, the rest guarded separately; state allowance each, counted-work allowance together"⟩,
  ⟨``Inquiry.localVerdict, .route .polarSeparated, "certified locality; expert registry only (its guard is a full search)"⟩,
  ⟨``Cascade.Answer.statusList, .route .whichStatus, "the relevance closure per declared description"⟩,
  ⟨``Inquiry.whichStatus, .route .whichReference, "one reference search per declared description"⟩,
  ⟨``Combined.Public.publicT, .route .requestDirect, "admitted, counted direct route"⟩,
  ⟨``Cascade.Answer.preparedClosureRun, .route .requestPreparedClosure, "preparation, then the relevance closure of the prepared question"⟩,
  ⟨``Combined.Public.generalT, .route .requestPrepared, "preparation, then the reference search"⟩,
  ⟨``Cascade.Standin.askUnion, .route .standinUnion, "union of stand-ins with endpoint presence and gated edges over a world input"⟩,
  ⟨``Cascade.Standin.askUngated, .unwired, "the exact procedure for endpoints known present and ungated edges (Cascade.Standin.ask is the union of one); the route's procedure Cascade.Standin.askUnion answers the same on that class (Cascade.Standin.answerAt_restrict)"⟩,
  ⟨``Cascade.Alternatives.runF, .route .listedOrganizations, "one reference search per alternative organization"⟩,
  ⟨``Form.Pres.askQ, .route .presentationBoolean, "Boolean question over all completions"⟩,
  ⟨``Cascade.Language.Listed.verdict, .route .relationalListed, "evaluation on every admitted listed table"⟩,
  ⟨``Cascade.Language.IntervalSpec.extremalVerdict, .route .relationalExtremal, "extremal evaluation of polarity-consistent answer conditions over interval supply"⟩,
  ⟨``Cascade.Language.IntervalSpec.enumVerdict, .route .relationalEnumerated, "enumeration of the subsets of the open tuples, under an allowance"⟩,
  ⟨``Form.Joint.JInput.progress, .route .jointInquiry, "the joint route with its adequacy stages"⟩,
  ⟨``Form.Joint.JInput.slotAdequacy, .route .jointCompletionRelative, "adequacy of joint questions whose constraints read domain slots (the supplied meanings within their contracts wherever they matter on the potential-admission stratum, and the verdict of every completion-relative reading), decided exactly once the meanings and contracts are supplied (slotAdequacy_decides)"⟩,
  ⟨``Cascade.Standin.askUnionCandidates, .route .standinCandidates, "union of stand-ins, the endpoint lists read as candidate sets"⟩,
  ⟨``Prep.prepare, .stage, "preparation of a request: a stage of request/direct, request/prepared-closure and request/prepared"⟩,
  ⟨``Prep.requestValid, .stage, "validity of a request's own vocabulary on an input: the validation of the request setting"⟩,
  ⟨``Reduce.reduceView, .stage, "reduced view of one link slot: a stage of the direct request route"⟩,
  ⟨``Combined.Public.runT, .stage, "the direct route on the combined cone: the stage of publicT"⟩,
  ⟨``Ops.runC, .stage, "the direct route on the route cone; inside publicT the combined-cone stage runT is used instead"⟩,
  ⟨``Ops.assessSelect, .stage, "selection among formula plans by certified bounds; a stage, not a route"⟩,
  ⟨``Form.Joint.JInput.jointAsk, .stage, "the joint verdict under the supplied meanings, without the adequacy stages: a stage of progress; not an adequacy certificate"⟩,
  ⟨``Inquiry.inspect, .inquiry, "Cascade.inquire: needs, relevant descriptions, observation fields; the ranking has no theorem"⟩,
  ⟨``Inquiry.inspectWhich, .inquiry, "the same for which questions; not wired into Cascade.inquire"⟩,
  ⟨``Form.Joint.JInput.varExplain, .inquiry, "explanations of a departure from a requirement; not a verdict"⟩,
  ⟨``Inquiry.whichFamily, .unwired, "the possible answer sets of a which question (2^|C| searches, capped); used by Cascade.DescriptionCount; not a setting"⟩,
  ⟨``Cascade.DescriptionCount.possibleCounts, .unwired, "possible counts of declared descriptions; deliberately not a question of Cascade.ask"⟩,
  ⟨``Form.Pres.askAlts, .unwired, "route questions over open presentations, by exact splitting into alternatives: a missing setting"⟩,
  ⟨``Cascade.Standin.Summary.summarizeG, .unwired, "port-threshold summaries of stand-ins (equal to the stand-in route where they apply): a missing alternative route"⟩,
  ⟨``Cascade.Standin.HandoffExec.handoffAsk, .unwired, "a stand-in question handed to the admitted request route: a missing alternative route"⟩,
  ⟨``Cascade.Standin.askHull, .unwired, "one-sided hull bounds; may be inconclusive; not an exact answer"⟩,
  ⟨``Cascade.Listed.eval, .unwired, "guarded verdicts over an explicitly listed family of any answer type; a reference evaluator for listed families, not a typed question"⟩,
  ⟨``Cascade.Decomposition.proj, .unwired, "feasible values at one position of a coupled chain; a decomposition tool"⟩,
  ⟨``Cascade.Abstraction.hubPossible, .unwired, "possible hub values of a star coupling; a decomposition tool"⟩,
  ⟨``Form.Pres.askPublic, .unwired, "the public execution of a route question over a presentation; not wired"⟩,
  ⟨``Cascade.Reference.run_ext_eq, .unwired, "questions in an extended vocabulary: elaborate (Cascade.XQuestion.toQ), then ask the polar question"⟩]

/-- Questions the public language does not express. -/
inductive Reserved where
  /-- "how many declared descriptions satisfy φ?" — developed mathematics with two certified
  procedures (`Cascade.DescriptionCount`); not a question of `Cascade.ask` -/
  | descriptionCount
  /-- "how many distinct bearers …?" — open mathematics -/
  | distinctBearerCount
  /-- questions about bearers no description refers to — open mathematics -/
  | unreferredBearers
  deriving DecidableEq, Repr

def Reserved.all : List Reserved := [.descriptionCount, .distinctBearerCount, .unreferredBearers]

def Reserved.status : Reserved → String
  | .descriptionCount => "reserved: mathematics and procedures in Cascade.DescriptionCount; not a question of Cascade.ask"
  | .distinctBearerCount => "open: needs a quotient of descriptions by co-reference, an account of presence and existence, and of unreferred bearers"
  | .unreferredBearers => "open: an unreferred bearer is invisible to every question (Cascade.unreferred_invisible); a placeholder description or bearer-level atoms would be needed"

def Reserved.leads : Reserved → List Lean.Name
  | .descriptionCount => [``Cascade.DescriptionCount.possibleCount_interval,
      ``Cascade.DescriptionCount.possibleCounts_exact, ``Cascade.DescriptionCount.exact_functional]
  | .distinctBearerCount => [``Cascade.Standin.Abstraction.presence_view_loses_count,
      ``Cascade.strict_conflict_forbids_coref]
  | .unreferredBearers => [``Cascade.unreferred_invisible, ``Cascade.uncandidate_unreferred]

end Cascade.Answer
