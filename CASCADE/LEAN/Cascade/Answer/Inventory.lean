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
# Cascade.Answer.Inventory — procedures and reserved topics, named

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
-/

namespace Cascade.Answer
open Cascade

/-- Roles of procedures with respect to `Cascade.ask`. -/
inductive ProcRole where
  /-- the procedure of a route of `Cascade.ask`, named by the route's declaration -/
  | route (routeDecl : Lean.Name)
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
  ⟨``Inquiry.closureRunW, .route ``Cascade.Answer.closureRoute, "relevance closure: apparent couplings eliminated, the answer block searched, the rest guarded separately; state allowance each, counted-work allowance together"⟩,
  ⟨``Inquiry.localVerdict, .route ``Cascade.Answer.separatedRoute, "certified locality; registered only by the policy AskPolicy.withSeparated (its guard is a full search)"⟩,
  ⟨``Cascade.Answer.statusList, .route ``Cascade.Answer.whichStatusRoute, "the relevance closure per declared description"⟩,
  ⟨``Inquiry.whichStatus, .route ``Cascade.Answer.whichReferenceRoute, "one reference search per declared description"⟩,
  ⟨``Combined.Public.publicT, .route ``Cascade.Answer.requestDirectRoute, "admitted, counted direct route"⟩,
  ⟨``Cascade.Answer.preparedClosureRun, .route ``Cascade.Answer.preparedClosureRoute, "preparation, then the relevance closure of the prepared question"⟩,
  ⟨``Combined.Public.generalT, .route ``Cascade.Answer.requestPreparedRoute, "preparation, then the reference search"⟩,
  ⟨``Cascade.Standin.askUnion, .route ``Cascade.Answer.standinUnionRoute, "union of stand-ins with endpoint presence and gated edges over a world input"⟩,
  ⟨``Cascade.Standin.askUngated, .unwired, "the exact procedure for endpoints known present and ungated edges (Cascade.Standin.ask is the union of one); the route's procedure Cascade.Standin.askUnion answers the same on that class (Cascade.Standin.answerAt_restrict)"⟩,
  ⟨``Cascade.Alternatives.runF, .route ``Cascade.Answer.listedOrganizationsRoute, "one reference search per alternative organization"⟩,
  ⟨``Form.Pres.askQ, .route ``Cascade.Answer.presentationBooleanRoute, "Boolean question over all completions; also the procedure of split/whole, on the route atom without the split"⟩,
  ⟨``Form.LeafClaim.Claim.ask, .route ``Cascade.Answer.leafClaimRoute, "leaf questions: tops, restricted tops, and bottoms of the resolved alternatives with idle leaves"⟩,
  ⟨``Form.Pres.Open.Split.askLocal, .route ``Cascade.Answer.splitInsideRoute, "route questions through a split: the inside piece with the outside interface summary, at the top and the bottom"⟩,
  ⟨``Cascade.Language.Listed.verdict, .route ``Cascade.Answer.relationalListedRoute, "evaluation on every admitted listed table"⟩,
  ⟨``Cascade.Language.IntervalSpec.extremalVerdict, .route ``Cascade.Answer.relationalExtremalRoute, "extremal evaluation of polarity-consistent answer conditions over interval supply"⟩,
  ⟨``Cascade.Language.IntervalSpec.implicationVerdict, .route ``Cascade.Answer.relationalImplicationRoute, "interval supply with implications between ground atoms: forced and excluded tuples, the guard, upper tables"⟩,
  ⟨``Cascade.Language.IntervalSpec.enumVerdict, .route ``Cascade.Answer.relationalEnumeratedRoute, "enumeration of the subsets of the open tuples, under an allowance"⟩,
  ⟨``Cascade.Supplied.runFamily, .route ``Cascade.Answer.suppliedRoute, "the reference evaluator over a declared family of suppliers of the structural relations"⟩,
  ⟨``Cascade.TreeFamily.Tree.fieldAt, .route ``Cascade.Answer.treeLocalFieldRoute, "the local field of one node of a tree family, from upward messages"⟩,
  ⟨``Form.Joint.JInput.progress, .route ``Cascade.Answer.jointInquiryRoute, "the joint route with its adequacy stages"⟩,
  ⟨``Form.Joint.JInput.slotAdequacy, .route ``Cascade.Answer.jointCompletionRelativeRoute, "adequacy of joint questions whose constraints read domain slots (the supplied meanings within their contracts wherever they matter on the potential-admission stratum, and the verdict of every completion-relative reading), decided exactly once the meanings and contracts are supplied (slotAdequacy_decides)"⟩,
  ⟨``Cascade.Standin.askUnionCandidates, .route ``Cascade.Answer.standinCandidatesRoute, "union of stand-ins, the endpoint lists read as candidate sets"⟩,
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

/-- The route declarations documented by the settings of `Cascade.ask`. -/
def routeDecls : List Lean.Name :=
  AskSetting.all.flatMap fun e => e.setting.routes.map fun r => (e.setting.info r).routeDecl

/-- Every procedure in the role of a route names a route documented by its setting. -/
theorem procedures_routes_declared :
    procedures.all (fun p => match p.role with | .route d => routeDecls.contains d | _ => true) = true := by
  decide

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
