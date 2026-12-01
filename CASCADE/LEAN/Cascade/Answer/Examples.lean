import Cascade.Reversal
import Inquiry.Evidence
import Prep.CatalogueRevision
import Prep.DescentOrder
import Ops.Region
import Reduce.Settlement
import Cascade.Standin.Handoff
import Cascade.Answer.Inventory
import Cascade.DescriptionCount.Examples
import Cascade.Examples.Standin
import Form.JointDemo
import Form.JointSlotsDemo
import Cascade.Examples.StandinCandidates
import Cascade.Examples.Alternatives
import Cascade.Examples
import Form.LeafClaimCases
import Form.LeafClaimJointCases
import Form.OpenGlue.LocalCases
import Cascade.Examples.Supplied

/-!
# Cascade.Answer.Examples — witnesses, worked questions and adverse controls for `Cascade.ask`

Three kinds of evidence, never mixed:

* **[kernel]** — a theorem checked by the kernel (`decide` evaluates the structural one-description
  and quantifier routes, the guards and the classification);
* **[executed]** — a `#guard`: a compiled evaluation of `Cascade.ask` or of a route on a fixture.
  The meaning of an executed answer is given by the route's agreement theorem; the reference
  search does not reduce in the kernel;
* **[library]** — an existing theorem or countermodel, cited by name.

Building this module runs every check; a failing `#guard` is a build error.
-/

namespace Cascade.Answer.Examples
open Cascade Cascade.Answer Cascade.DescriptionCount.Examples

/-! ## Fixtures -/

/-- One description that refers to the Gas bearer (0) or the Electric bearer (1) of a heater. -/
def Iheater : Input := ⟨1, [[some 0, some 1]], heaterOrg, [], [], [], []⟩
/-- "Is it in Gas?" -/
def qGas : Question := ⟨.tt, .constituent 1 (.d 0)⟩
/-- "Is it in Gas or in Electric?" -/
def qEither : Question := ⟨.tt, .or (.constituent 1 (.d 0)) (.constituent 2 (.d 0))⟩
/-- "Is it a constituent of the heater?" -/
def qHeater : Question := ⟨.tt, .constituent 0 (.d 0)⟩
/-- A fragment question that is not about a single description in the unary sense (`coref`). -/
def qEitherCoref : Question := ⟨.tt, .or (.constituent 1 (.d 0)) (.coref (.d 0) (.d 0))⟩

/-- `K` atomic blobs `1 … K` under a whole `0`; blob `i+1` holds bearer `i`. -/
def fanOrg (K : Nat) : Org :=
  ⟨K + 1, ⟨fun x => if x.val = 0 then (List.range K).filterMap (fun i =>
      if h : i + 1 < K + 1 then some ⟨i + 1, h⟩ else none) else [], fun _ _ => 0, []⟩,
    fun x => if x.val = 0 then [] else [x.val - 1]⟩

/-- `N` descriptions, each referring to nothing or to one of `K` shared bearers. -/
def freeFan (N K : Nat) : Input :=
  ⟨N, List.replicate N (none :: (List.range K).map some), fanOrg K, [], [], [], []⟩

/-- The same family with one constraint coupling descriptions 0 and 1. -/
def coupledFan (N K : Nat) : Input :=
  { freeFan N K with constraints := [.not (.coref (.d 0) (.d 1))] }

def qRegion : Question := ⟨.tt, .constituent 1 (.d 0)⟩
def qCoref01 : Question := ⟨.tt, .coref (.d 0) (.d 1)⟩

def qSomeIn1 : Question := ⟨.tt, .someQ .tt (.constituent 1 (.v 0))⟩
def qSomeQualified : Question := ⟨.tt, .someQ (.denotes (.v 0)) (.constituent 1 (.v 0))⟩
def qSomeCoref : Question := ⟨.tt, .someQ .tt (.coref (.v 0) (.d 0))⟩
def qExists0 : Question := ⟨.tt, .exists_ 0⟩
def lawIn1 : Law := ⟨1, .constituent 1 (.v 0)⟩
def IheaterLaw : Input := { Iheater with laws := [lawIn1] }
def qLaw : Question := ⟨.tt, .law 0 [.d 0]⟩
def IheaterCons : Input := { Iheater with constraints := [.denotes (.d 0)] }

/-- A gated chain (`k` atomic blobs, edges `i → i+1`); descriptions `0 ↦ 0`, `1 ↦ k-1`,
`2 ↦ 1000` (the gate attribute's bearer). -/
def chainIn (k : Nat) : Input where
  nDesc := 3
  cands := [[some 0], [some (k - 1)], [some 1000]]
  org := ⟨k, ⟨fun _ => [], fun _ _ => 0,
    ((List.range (k - 1)).filterMap (fun i => if h : i + 1 < k then
      some (⟨i, by omega⟩, ⟨i + 1, h⟩) else none))⟩, fun x => [x.val]⟩
  reports := []
  policy := []
  constraints := []
  laws := []

def gateA : Prep.Gate := .attr 0 2 true

def chainEdgesG (k : Nat) (both : Bool) : List Prep.GEdge :=
  let m := k / 2
  ((List.range (k - 1)).filter (fun i => i != m)).map (fun i => (⟨i, i + 1, .always⟩ : Prep.GEdge)) ++
    [⟨m, m + 1, gateA⟩] ++ (if both then [⟨m, m + 1, .not gateA⟩] else [])

def chainCatalogue (k ℓ : Nat) (both : Bool) : Prep.Catalogue :=
  [(0, .link (chainEdgesG k both) ℓ .atomic)]

def linkReq : Prep.Request := ⟨.base .tt, .slot 0 [.d 0, .d 1]⟩
def linkReqNeg : Prep.Request := ⟨.base .tt, .not (.slot 0 [.d 0, .d 1])⟩

def emptyPres : Form.Pres := ⟨[], [], [], [], [], [], [], []⟩

/-! ## Reading replies -/

def polarOut : Reply → Option (Out PolarRoute Verdict)
  | .polar o => some o | _ => none
def whichOut : Reply → Option (Out WhichRoute WhichStatus)
  | .which o => some o | _ => none
def requestOut : Reply → Option (Out RequestRoute Verdict)
  | .request o => some o | _ => none

/-! ## Witnesses: one question per class -/

def wPolar (I : Input) (q : Question) : Ask := .polar ⟨I, q⟩
def wWhich (I : Input) (p : Fml) : Ask := .which ⟨I, .tt, p⟩

/-- A stand-in question naming an anonymous slot (blob 4 is neither a port nor named). -/
def anonAsk : StandinAsk Cascade.Examples.Standin.N :=
  ⟨[Cascade.Examples.Standin.p0], [Cascade.Examples.Standin.s 4], Cascade.Examples.Standin.R, 3, none⟩
def standinAnon : Ask := .standins _ anonAsk

/-- The concealed circuit with junction 3 individuated (named) but of unsettled existence. -/
def pMaybe : Cascade.Standin Cascade.Examples.Standin.N := { Cascade.Examples.Standin.p0 with named := [Cascade.Examples.Standin.s 2, Cascade.Examples.Standin.s 3] }

/-- "Does the breaker reach junction 3 within two segments?" — junction 3 may not exist. -/
def maybeAsk : StandinAsk Cascade.Examples.Standin.N :=
  ⟨[pMaybe], Cascade.Examples.Standin.B, [Cascade.Examples.Standin.s 3], 2, none⟩
def standinMaybe : Ask := .standins _ maybeAsk

/-- Relational witnesses: one sort, one unary symbol `0`, constants `0`, `1` of sort `0`. -/
def relAr : ℕ → List ℕ := fun _ => [0]
def relTable (ts : List (List ℕ)) : Cascade.Language.Table (codedSig relAr) :=
  ⟨fun _ => [0, 1], fun c => some c, fun _ => ts⟩
def relP (c : ℕ) : Cascade.Language.Formula (codedSig relAr) := .rel 0 [.const c]
def relAsk (F : RelationalFamily relAr) (q : Cascade.Language.Question (codedSig relAr)) : Ask :=
  .relational ⟨relAr, fun _ => some 0, F, q⟩
def relInterval : RelationalFamily relAr := .interval ⟨relTable [], [(0, [0]), (0, [1])], []⟩
/-- The same open tuples under the implication `R(0) → R(1)`. -/
def relImplied : RelationalFamily relAr :=
  .interval ⟨relTable [], [(0, [0]), (0, [1])], [.or (.not (relP 0)) (relP 1)]⟩

/-- A split question: the presentation, the split, the endpoints and the bound. -/
def splitAsk (R : Form.Pres) (σ : Form.Pres.Open.Split) (S T : List Nat) (ℓ : Nat) : Ask := .split ⟨R, σ, S, T, ℓ⟩

/-- Endpoints known present, edges ungated. -/
def presentAsk : Ask :=
  .standins _ (⟨[Cascade.Examples.Standin.p0], Cascade.Examples.Standin.B, Cascade.Examples.Standin.R, 3, none⟩ :
    StandinAsk Cascade.Examples.Standin.N)

/-- One question per class of the coverage table, in table order. -/
def witnesses : List Ask := [
  wPolar { Iheater with nDesc := 2 } qGas,
  wPolar Iheater qGas,
  wPolar Iheater qEitherCoref,
  wPolar IheaterLaw qLaw,
  wPolar Iheater qExists0,
  wPolar Iheater qSomeIn1,
  wPolar Iheater qSomeQualified,
  wPolar Iheater qSomeCoref,
  wPolar IheaterCons qGas,
  wPolar IheaterCons qEitherCoref,
  wPolar { IheaterLaw with constraints := [.denotes (.d 0)] } qLaw,
  wPolar IheaterCons qExists0,
  wPolar IheaterCons qSomeIn1,
  wPolar IheaterCons qSomeQualified,
  wPolar IheaterCons qSomeCoref,
  .which ⟨Iheater, .tt, .constituent 1 (.v 3)⟩,
  wWhich Iheater (.constituent 1 (.v 0)),
  wWhich Iheater (.coref (.v 0) (.d 0)),
  wWhich IheaterCons (.constituent 1 (.v 0)),
  wWhich IheaterCons (.coref (.v 0) (.d 0)),
  .request ⟨chainCatalogue 6 6 true, chainIn 6, ⟨.base .tt, .slot 0 [.d 0, .d 7]⟩⟩,
  .request ⟨chainCatalogue 6 6 true, chainIn 6, linkReq⟩,
  .request ⟨chainCatalogue 6 6 true, chainIn 6, linkReqNeg⟩,
  standinAnon,
  presentAsk,
  standinMaybe,
  .standinCandidates _ anonAsk,
  .standinCandidates _ maybeAsk,
  .orgs ⟨Iheater, [heaterOrg], 7, qGas⟩,
  .orgs ⟨Iheater, [heaterOrg], 3, qGas⟩,
  .presentation ⟨emptyPres, .tt, .atom (.ex 7)⟩,
  .presentation ⟨emptyPres, .tt, .tt⟩,
  .leafClaim ⟨Form.LeafClaimCases.Supply.P, [9], Form.LeafClaimCases.Supply.shared⟩,
  .leafClaim ⟨Form.LeafClaimCases.Supply.P, Form.LeafClaimCases.Supply.shared.holderNames,
    Form.LeafClaimCases.Supply.shared⟩,
  .leafClaim ⟨Form.LeafClaimCases.Idle.P, [], Form.LeafClaimCases.Idle.allReach⟩,
  .leafClaim ⟨Form.LeafClaimCases.Mislead.P, [], .not Form.LeafClaimCases.Mislead.partReaches⟩,
  splitAsk Form.Pres.Open.LocalCases.Remote.R Form.Pres.Open.LocalCases.Remote.σ [1] [99] 6,
  splitAsk Form.Pres.Open.LocalCases.Sequence.RK Form.Pres.Open.LocalCases.Sequence.σ [1] [3] 6,
  splitAsk Form.Pres.Open.Unresolved.R ⟨[1, 2, 3], [4, 5, 6]⟩ [1] [2, 3] 4,
  splitAsk Form.Pres.Open.Reentry.R ⟨[1], [3]⟩ [1] [4] 4,
  .joint ⟨Form.JointDemo.Jl .record, ⟨.tt, .route [9] [2] 2⟩⟩,
  .joint ⟨Form.JointDemo.Jl .record, Form.JointDemo.qReach⟩,
  .joint ⟨{ Form.JointDemo.Jl .record with
      constraints := [.slot "drains" [0]] }, Form.JointDemo.qReach⟩,
  relAsk relInterval ⟨.tt, .rel 0 [.const 0, .const 1]⟩,
  relAsk (.listed ⟨[relTable [[0]], relTable []], []⟩) ⟨.tt, relP 0⟩,
  relAsk relInterval ⟨.tt, .or (relP 0) (relP 1)⟩,
  relAsk relImplied ⟨.tt, relP 0⟩,
  relAsk relInterval ⟨.tt, .or (.and (relP 0) (relP 1)) (.and (.not (relP 0)) (.not (relP 1)))⟩,
  .supplied ⟨Cascade.Examples.Supplied.Ione, .fixed Cascade.Examples.Supplied.Tbad, Cascade.Examples.Supplied.qExt⟩,
  .supplied ⟨Cascade.Examples.Supplied.Iroom, .fixed Cascade.Examples.Supplied.Troom, Cascade.Examples.Supplied.qRoom⟩,
  .tree ⟨Cascade.TreeFamily.Witness.tree, [5], id⟩,
  .tree ⟨Cascade.TreeFamily.Witness.tree, [0], id⟩]

/-- The stand-in witnesses, as questions of the settings at size `Cascade.Examples.Standin.N`. -/
def standinWitnesses : List (StandinAsk Cascade.Examples.Standin.N) :=
  [anonAsk, ⟨[Cascade.Examples.Standin.p0], Cascade.Examples.Standin.B, Cascade.Examples.Standin.R, 3, none⟩, maybeAsk]
def standinCandidateWitnesses : List (StandinAsk Cascade.Examples.Standin.N) := [anonAsk, maybeAsk]

/-- [executed] **Every class of every setting has a witness, and there is one witness per class.** -/
def witnessesClassify : Bool :=
  witnesses.length == claimKinds.length &&
  Setting.Account.polar.witnessed (witnesses.filterMap fun | .polar a => some a | _ => none) &&
  Setting.Account.which.witnessed (witnesses.filterMap fun | .which a => some a | _ => none) &&
  Setting.Account.request.witnessed (witnesses.filterMap fun | .request a => some a | _ => none) &&
  (Setting.Account.standins _).witnessed standinWitnesses &&
  (Setting.Account.standinCandidates _).witnessed standinCandidateWitnesses &&
  Setting.Account.orgs.witnessed (witnesses.filterMap fun | .orgs a => some a | _ => none) &&
  Setting.Account.presentation.witnessed (witnesses.filterMap fun | .presentation a => some a | _ => none) &&
  Setting.Account.joint.witnessed (witnesses.filterMap fun | .joint a => some a | _ => none) &&
  Setting.Account.relational.witnessed (witnesses.filterMap fun | .relational a => some a | _ => none) &&
  Setting.Account.leafClaim.witnessed (witnesses.filterMap fun | .leafClaim a => some a | _ => none) &&
  Setting.Account.split.witnessed (witnesses.filterMap fun | .split a => some a | _ => none) &&
  Setting.Account.supplied.witnessed (witnesses.filterMap fun | .supplied a => some a | _ => none) &&
  (Setting.Account.tree ℕ ℕ).witnessed (witnesses.filterMap fun | .tree a => some a | _ => none)

/-- [executed] **Every answering or covering claim is confirmed by the class test of its route,
registered under the default policy, on its witness.** -/
def witnessesPass : Bool :=
  Setting.Account.polar.passes SearchPolicy.default (witnesses.filterMap fun | .polar a => some a | _ => none) &&
  Setting.Account.which.passes SearchPolicy.default (witnesses.filterMap fun | .which a => some a | _ => none) &&
  Setting.Account.request.passes SearchPolicy.default (witnesses.filterMap fun | .request a => some a | _ => none) &&
  (Setting.Account.standins _).passes SearchPolicy.default standinWitnesses &&
  (Setting.Account.standinCandidates _).passes SearchPolicy.default standinCandidateWitnesses &&
  Setting.Account.orgs.passes SearchPolicy.default (witnesses.filterMap fun | .orgs a => some a | _ => none) &&
  Setting.Account.presentation.passes () (witnesses.filterMap fun | .presentation a => some a | _ => none) &&
  Setting.Account.joint.passes () (witnesses.filterMap fun | .joint a => some a | _ => none) &&
  Setting.Account.relational.passes RelationalPolicy.default
    (witnesses.filterMap fun | .relational a => some a | _ => none) &&
  Setting.Account.leafClaim.passes () (witnesses.filterMap fun | .leafClaim a => some a | _ => none) &&
  Setting.Account.split.passes () (witnesses.filterMap fun | .split a => some a | _ => none) &&
  Setting.Account.supplied.passes SuppliedPolicy.default
    (witnesses.filterMap fun | .supplied a => some a | _ => none) &&
  (Setting.Account.tree ℕ ℕ).passes () (witnesses.filterMap fun | .tree a => some a | _ => none)

#guard witnessesClassify
#guard witnessesPass

/-! ## Worked questions -/

/-- [kernel] W1.  "Is the heater's description in Gas?" — validated, the one-description route's
class test passes, and its answer is the semantic one: underdetermined (Gas or Electric). -/
theorem w1 : validatePolar ⟨Iheater, qGas⟩ = none ∧ oneDescriptionCls ⟨Iheater, qGas⟩ = true ∧
    oneDescriptionExec ⟨Iheater, qGas⟩ = .answer (.underdetermined ⟨true, true, false⟩) := by
  decide

/- [executed] … through `Cascade.ask`. -/
#guard polarOut (ask (wPolar Iheater qGas)) ==
  some (.answered (.underdetermined ⟨true, true, false⟩) .oneDescription)
/- "Gas or Electric?" is determined yes; "a constituent of the heater?" is determined yes. -/
#guard polarOut (ask (wPolar Iheater qEither)) == some (.answered (.determined .yes) .oneDescription)
#guard polarOut (ask (wPolar Iheater qHeater)) == some (.answered (.determined .yes) .oneDescription)

/- [executed] The example of `README.md`: "below Gas or below Electric?" for the
description of `Cascade.Examples.Inference`, answered by the one-description route. -/
#guard polarOut (ask (.polar ⟨Cascade.Examples.Inference.Idisj, Cascade.Examples.Inference.qGE⟩)) ==
  some (.answered (.determined .yes) .oneDescription)

/- [executed] W2.  The same question about one of ten descriptions sharing fourteen bearers: the
one-description route evaluates fifteen candidates; the reference search would hold tens of
thousands of states. -/
#guard polarOut (ask (wPolar (freeFan 10 14) qRegion)) ==
  some (.answered (.underdetermined ⟨true, true, false⟩) .oneDescription)

/- [executed] W3.  Co-reference among many descriptions: the mention route. -/
#guard polarOut (ask (wPolar (freeFan 30 3) qCoref01)) ==
  some (.answered (.underdetermined ⟨true, true, false⟩) .mentioned)

/- [executed] W4.  "Is some description in region 1?" — the unary-quantifier route. -/
#guard polarOut (ask (wPolar (freeFan 10 14) qSomeIn1)) ==
  some (.answered (.underdetermined ⟨true, true, false⟩) .unaryQuantifier)

/- [executed] W5.  A coupled family: the free-family routes decline and the relevance closure
answers; the strict policy, which has no fallback, gives the same answer by the same route. -/
#guard polarOut (ask (wPolar (coupledFan 4 3) qRegion)) ==
  some (.answered (.underdetermined ⟨true, true, false⟩) .closure)
#guard polarOut (askWith AskPolicy.strict (wPolar (coupledFan 4 3) qRegion)) ==
  some (.answered (.underdetermined ⟨true, true, false⟩) .closure)

/- [executed] W6.  A `which` question, answered as a `which` question. -/
#guard whichOut (ask (wWhich Iheater (.constituent 1 (.v 0)))) ==
  some (.answered [(0, .underdetermined ⟨true, true, false⟩)] .status)

/- [executed] W7.  A request through the admitted direct route. -/
#guard requestOut (ask (.request ⟨chainCatalogue 6 6 true, chainIn 6, linkReq⟩)) ==
  some (.answered (.determined .yes) .direct)

/- [executed] W8.  A negated request — outside the direct shape — through the prepared closure. -/
#guard requestOut (ask (.request ⟨chainCatalogue 6 6 true, chainIn 6, linkReqNeg⟩)) ==
  some (.answered (.determined .no) .preparedClosure)

/-! ## Stand-ins: endpoints of unsettled existence, gated edges, correlated alternatives -/

/-- The kind of a stand-in reply (named or candidate endpoints): the answer with the answers that
have witnesses, or the refusal. -/
def standinKind : Reply → String
  | .standins _ (.answered .noAdmissible r) => s!"noAdmissible by {r.label}"
  | .standins _ (.answered (.determined a) r) => s!"determined {reprStr a} by {r.label}"
  | .standins _ (.answered (.underdetermined y z i) r) =>
    s!"underdetermined {[(y.isSome, "yes"), (z.isSome, "no"), (i.isSome, "inapplicable")].filterMap
      (fun p => if p.1 then some p.2 else none)} by {r.label}"
  | .standins _ (.refused (.invalid d)) =>
    s!"refused by validation: {(((reprStr d).replace "\n" " ").splitOn " ").headD ""}"
  | .standins _ (.refused (.allDeclined t)) =>
    s!"refused: {t.map (fun (x : StandinRoute × Decline) => ((StandinRoute.info x.1).label, (((reprStr x.2).replace "\n" " ").splitOn " ").headD ""))}"
  | .standinCandidates _ (.answered .noAdmissible r) => s!"noAdmissible by {r.label}"
  | .standinCandidates _ (.answered (.determined a) r) => s!"determined {reprStr a} by {r.label}"
  | .standinCandidates _ (.answered (.underdetermined y z i) r) =>
    s!"underdetermined {[(y.isSome, "yes"), (z.isSome, "no"), (i.isSome, "inapplicable")].filterMap
      (fun p => if p.1 then some p.2 else none)} by {r.label}"
  | .standinCandidates _ (.refused (.invalid d)) =>
    s!"refused by validation: {(((reprStr d).replace "\n" " ").splitOn " ").headD ""}"
  | .standinCandidates _ (.refused (.allDeclined t)) =>
    s!"refused: {t.map (fun (x : StandinCandidatesRoute × Decline) => ((StandinCandidatesRoute.info x.1).label, (((reprStr x.2).replace "\n" " ").splitOn " ").headD ""))}"
  | _ => "other"

/-- A slot that is named but absent from every completion (not among the possible slots). -/
def pAbsentEnd : Cascade.Standin Cascade.Examples.Standin.N := { Cascade.Examples.Standin.p0 with named := [Cascade.Examples.Standin.s 2, Cascade.Examples.Standin.s 5] }

/- [executed] An endpoint of unsettled existence: `yes`, `no` and `inapplicable` are all possible,
each with its own witness completion. -/
#guard standinKind (ask standinMaybe) == "underdetermined [yes, no, inapplicable] by standins/union"
/- [executed] An endpoint that exists in no completion: determined `inapplicable` — not `no`. -/
#guard standinKind (ask (.standins _ ⟨[pAbsentEnd], Cascade.Examples.Standin.B, [Cascade.Examples.Standin.s 5], 3, none⟩)) ==
  "determined Cascade.Ans.inapplicable by standins/union"
/- [executed] Inconsistent declarations stay `noAdmissible`, whatever the endpoints. -/
#guard standinKind (ask (.standins _ ⟨[Cascade.Examples.Standin.pBad], Cascade.Examples.Standin.B, [Cascade.Examples.Standin.s 2], 3, none⟩)) ==
  "noAdmissible by standins/union"

def s2 (i : Nat) (h : i < 2 := by decide) : Fin 2 := ⟨i, h⟩
/-- "The valve is open": attribute 0 of description 0's bearer. -/
def gValve : Prep.Gate := .attr 0 0 true
def fValveOpen : Fml := .attrIs 0 (.d 0) true
def eValve : Prep.GEdge := ⟨0, 1, gValve⟩
/-- Two ports joined by a known edge through the valve. -/
def pThrough : Cascade.Standin 2 := ⟨[s2 0, s2 1], [], [s2 0, s2 1], [], [eValve], [], []⟩
/-- The same ports, the edge through the valve of unknown presence. -/
def pThroughMaybe : Cascade.Standin 2 := ⟨[s2 0, s2 1], [], [s2 0, s2 1], [], [], [eValve], []⟩
/-- The same ports, no edge. -/
def pNoEdge : Cascade.Standin 2 := ⟨[s2 0, s2 1], [], [s2 0, s2 1], [], [], [], []⟩
/-- The worlds of the valve: the heater input, whose attribute 0 is unconstrained. -/
def wValve (conds : List Fml) : Cascade.Standin.Worlds := ⟨Iheater, conds⟩

def gatedAsk (ps : List (Cascade.Standin 2)) (w : Option Cascade.Standin.Worlds) : Ask :=
  .standins 2 ⟨ps, [s2 0], [s2 1], 1, w⟩

/- [executed] A gated edge over the valve's worlds: open in some, closed in others. -/
#guard standinKind (ask (gatedAsk [pThrough] (some (wValve [])))) ==
  "underdetermined [yes, no] by standins/union"
/- [executed] The alternative's worlds restricted to an open valve: determined `yes`. -/
#guard standinKind (ask (gatedAsk [pThrough] (some (wValve [fValveOpen])))) ==
  "determined Cascade.Ans.yes by standins/union"
/- [executed] **Correlation between structure and gates.**  The edge exists only where the valve is
closed, and where the valve is open there is no edge: no member has a route.  The product of the
same marginals — the edge of unknown presence, the valve unconstrained — has one. -/
#guard standinKind (ask (gatedAsk [pThrough, pNoEdge] (some (wValve [.not fValveOpen, fValveOpen])))) ==
  "determined Cascade.Ans.no by standins/union"
#guard standinKind (ask (gatedAsk [pThroughMaybe] (some (wValve [])))) ==
  "underdetermined [yes, no] by standins/union"
/- [executed] Gated edges without a world input: the gates' meaning is missing — a refusal, not
an answer. -/
#guard standinKind (ask (gatedAsk [pThrough] none)) ==
  "refused: [(standins/union, Cascade.Answer.Decline.missingMeaning)]"
/- [executed] A gate naming a description the world input does not declare: refused by validation. -/
#guard standinKind (ask (gatedAsk [{ pThrough with known := [⟨0, 1, .attr 0 5 true⟩] }] (some (wValve [])))) ==
  "refused by validation: Cascade.Answer.Decline.outOfScope"
/- [executed] A world input with no admissible world: the family is empty. -/
#guard standinKind (ask (gatedAsk [pThrough] (some ⟨{ Iheater with constraints := [.ff] }, []⟩))) ==
  "noAdmissible by standins/union"

/- [executed] **On the class of `Cascade.Standin.askUngated` the route answers as it does**: the same
outcome kind on the concealed-circuit stand-ins. -/
def askUKind {n : Nat} (ps : List (Cascade.Standin n)) (S T : List (Fin n)) (ℓ : Nat) : String :=
  match Cascade.Standin.askUngated ps 64 S T ℓ with
  | .noAdmissible => "noAdmissible by standins/union"
  | .determined true => "determined Cascade.Ans.yes by standins/union"
  | .determined false => "determined Cascade.Ans.no by standins/union"
  | .underdetermined _ _ => "underdetermined [yes, no] by standins/union"
  | o => reprStr o
#guard [([Cascade.Examples.Standin.p0], 3), ([Cascade.Examples.Standin.p1], 3), ([Cascade.Examples.Standin.p1], 2), ([Cascade.Examples.Standin.p2], 3),
    ([Cascade.Examples.Standin.p3], 3), ([Cascade.Examples.Standin.pBad], 3), ([Cascade.Examples.Standin.altA, Cascade.Examples.Standin.altB], 2)].all
  fun (ps, ℓ) => standinKind (ask (.standins _ ⟨ps, Cascade.Examples.Standin.B, Cascade.Examples.Standin.R, ℓ, none⟩)) ==
    askUKind ps Cascade.Examples.Standin.B Cascade.Examples.Standin.R ℓ

/-! ## Stand-ins over candidate endpoints -/

/- [executed] The breaker or junction 3 as **named** sources: where junction 3 does not exist the
question has a failed reference.  As **candidate** sources: the breaker exists everywhere and feeds
the receptacle (`Cascade.Examples.StandinCandidates.readings_differ`, through `Cascade.ask`). -/
#guard standinKind (ask (.standins _ ⟨[Cascade.Examples.StandinCandidates.pEx],
    [Cascade.Examples.StandinCandidates.f4 0, Cascade.Examples.StandinCandidates.f4 3],
    [Cascade.Examples.StandinCandidates.f4 1], 1, none⟩)) ==
  "underdetermined [yes, inapplicable] by standins/union"
#guard standinKind (ask (.standinCandidates _ ⟨[Cascade.Examples.StandinCandidates.pEx],
    [Cascade.Examples.StandinCandidates.f4 0, Cascade.Examples.StandinCandidates.f4 3],
    [Cascade.Examples.StandinCandidates.f4 1], 1, none⟩)) ==
  "determined Cascade.Ans.yes by standins/candidates"
/- [executed] A target present in no completion: `inapplicable`, not `no`, under the candidate
reading too. -/
#guard standinKind (ask (.standinCandidates _ ⟨[pAbsentEnd], Cascade.Examples.Standin.B,
    [Cascade.Examples.Standin.s 5], 3, none⟩)) ==
  "determined Cascade.Ans.inapplicable by standins/candidates"
/- [executed] Gated edges over the valve's worlds, and the correlated alternatives. -/
#guard standinKind (ask (.standinCandidates 2 ⟨[pThrough], [s2 0], [s2 1], 1, some (wValve [])⟩)) ==
  "underdetermined [yes, no] by standins/candidates"
#guard standinKind (ask (.standinCandidates 2 ⟨[pThrough, pNoEdge], [s2 0], [s2 1], 1,
    some (wValve [.not fValveOpen, fValveOpen])⟩)) ==
  "determined Cascade.Ans.no by standins/candidates"
#guard standinKind (ask (.standinCandidates 2 ⟨[pThrough], [s2 0], [s2 1], 1, none⟩)) ==
  "refused: [(standins/candidates, Cascade.Answer.Decline.missingMeaning)]"

/-! ## Joint constraints that read domain slots -/

def jointOut : Reply → Option (Out JointRoute Verdict)
  | .joint o => some o | _ => none

/- [executed] "Vents outdoors" as a constraint, contract `[2, 3]`: adequate, answered by the
completion-relative route (`Form.JointSlotsDemo.jc_routes`). -/
#guard jointOut (ask (.joint ⟨Form.JointSlotsDemo.JC 2 2 3, Form.JointSlotsDemo.qFlue⟩)) ==
  some (.answered (.determined .no) .completionRelative)
/- [executed] … contract `[1, 3]`: the supplied formula has a verdict, the meaning is unresolved,
and the reply is a refusal naming the contested answer. -/
#guard match ask (.joint ⟨Form.JointSlotsDemo.JC 2 1 3, Form.JointSlotsDemo.qFlue⟩) with
  | .joint (.refused (.allDeclined [(.progress, .outsideClass _),
      (.completionRelative, .missingMeaning _)])) => true
  | _ => false

/-! ## The prepared closure against the prepared reference route

`preparedClosureRun` and `Combined.Public.generalT` (preparation, then the reference search) are
compared without allowances on direct, negated and quantified requests, on free and coupled fans,
with one and with both gate edges; blocked results are compared by their needs.  The verdicts are
not all alike, so the comparison is not vacuous. -/

/-- The same outcome: verdicts exactly, blocked results by their needs. -/
def sameGen : Combined.Public.GenOut → Combined.Public.GenOut → Bool
  | .general o, .general o' => o == o'
  | .blocked ns, .blocked ns' => ns == ns'
  | _, _ => false

def fanIn (K N : Nat) (coupled : Bool) : Input :=
  { chainIn K with
    nDesc := N + 3
    cands := [[some 0], [some (K - 1)], [some 1000]] ++
      List.replicate N (none :: (List.range K).map some)
    constraints := if coupled then [.not (.coref (.d 3) (.d 4))] else [] }

def reqSomeReach : Prep.Request := ⟨.base .tt, .someQ (.base .tt) (.slot 0 [.v 0, .d 1])⟩
def reqNoneReach : Prep.Request :=
  ⟨.base .tt, .allQ (.base (.denotes (.v 0))) (.not (.slot 0 [.v 0, .d 1]))⟩

def closureMatchesReference (S : Prep.Catalogue) (I : Input) (r : Prep.Request) : Bool :=
  sameGen (preparedClosureRun S I r none) (Combined.Public.generalT S I r none)

#guard [true, false].all fun both => [linkReq, linkReqNeg, reqSomeReach, reqNoneReach].all fun r =>
  closureMatchesReference (chainCatalogue 6 6 both) (chainIn 6) r &&
  closureMatchesReference (chainCatalogue 6 6 both) (fanIn 6 2 false) r &&
  closureMatchesReference (chainCatalogue 6 6 both) (fanIn 6 3 true) r
-- a transposed supply and no supply: blocked alike, with the same needs
#guard closureMatchesReference [(0, .link ((chainEdgesG 6 true).map Prep.GEdge.rev) 6 .atomic)] (chainIn 6) linkReqNeg
#guard closureMatchesReference [] (chainIn 6) linkReqNeg
#guard match preparedClosureRun [] (chainIn 6) linkReqNeg none with | .blocked _ => true | _ => false
-- the compared verdicts differ between the two catalogues
#guard reprStr (preparedClosureRun (chainCatalogue 6 6 true) (chainIn 6) linkReqNeg none) !=
  reprStr (preparedClosureRun (chainCatalogue 6 6 false) (chainIn 6) linkReqNeg none)

/-! ## Adverse controls -/

/-- A family with no admissible world: description 1 has no candidate. -/
def IemptyRemote : Input := ⟨2, [[some 0, some 1], []], heaterOrg, [], [], [], []⟩

/-- [kernel] **No admissible situation is an answer**, returned by the one-description route; and
the mention view **without** the global guard would answer `underdetermined`. -/
theorem view_needs_guard :
    semanticAnswer IemptyRemote qGas = .noAdmissible ∧
    oneDescriptionExec ⟨IemptyRemote, qGas⟩ = .answer .noAdmissible ∧
    semanticAnswer (mentionView IemptyRemote qGas) qGas = .underdetermined ⟨true, true, false⟩ := by
  refine ⟨semanticAnswer_guard_false (by decide), by decide, ?_⟩
  show semanticAnswer (mentionView IemptyRemote qGas) ⟨.tt, inst 0 inGas⟩ = _
  rw [semanticAnswer_oneDescription (by decide) (by decide) (by decide) (by decide)]
  decide

/-- A constraint about description 1 alone that no interpretation satisfies. -/
def IremoteBad : Input :=
  ⟨2, [[some 0, some 1], [some 0]], heaterOrg, [], [], [.not (.denotes (.d 1))], []⟩

/-- [kernel] **Remote inconsistent evidence.**  The constraint concerns an unmentioned description,
yet it empties the family; the input is not free, so the view routes do not apply. -/
theorem remote_inconsistent :
    semanticAnswer IremoteBad qGas = .noAdmissible ∧ freeFamily IremoteBad = false := by
  refine ⟨(semanticAnswer_noAdmissible_iff _ _).mpr ?_, by decide⟩
  rintro ⟨W, hW⟩
  have hd := hW.dom 1
  have hc := hW.cons (.not (.denotes (.d 1))) (by simp [IremoteBad])
  have hcand : IremoteBad.candOf 1 = [some 0] := by decide
  rw [hcand, List.mem_singleton] at hd
  rw [fsem, fsem] at hc
  exact hc (by simp [Tm.eval, hd])

/-- A view applied without its free-family test. -/
def viewUnchecked (I : Input) (q : Question) : Outcome :=
  Reference.run (mentionView I q) (.polar q) none

/- [executed] The unchecked view answers wrongly; `Cascade.ask` answers `noAdmissible`. -/
#guard viewUnchecked IremoteBad qGas == .verdict (.underdetermined ⟨true, true, false⟩)
#guard polarOut (ask (wPolar IremoteBad qGas)) == some (.answered .noAdmissible .closure)

/-- Two descriptions constrained to co-refer; "both in Gas or both outside?" -/
def Icorr : Input :=
  ⟨2, [[some 0, some 1], [some 0, some 1]], heaterOrg, [], [], [.coref (.d 0) (.d 1)], []⟩
def qSame : Question :=
  ⟨.tt, .or (.and (.constituent 1 (.d 0)) (.constituent 1 (.d 1)))
    (.and (.not (.constituent 1 (.d 0))) (.not (.constituent 1 (.d 1))))⟩
def Imarg : Input := { Icorr with constraints := [] }

/- [executed] **The product of marginals loses a determined answer**; the coupled input is
answered on its relevance closure, which keeps the coupling. -/
#guard Reference.run Imarg (.polar qSame) none == .verdict (.underdetermined ⟨true, true, false⟩)
#guard polarOut (ask (wPolar Icorr qSame)) == some (.answered (.determined .yes) .closure)
example : freeFamily Icorr = false ∧ mentionedCls ⟨Imarg, qSame⟩ = true := by decide

/-- `exists_` sees descriptions it does not mention: description 1 must refer to bearer 1. -/
def Iex : Input := ⟨2, [[some 0, some 1], [some 1]], heaterOrg, [], [], [], []⟩
def qEx1 : Question := ⟨.tt, .exists_ 1⟩

/- [executed] **`exists_` is outside the mention fragment for a reason.** -/
#guard Reference.run Iex (.polar qEx1) none == .verdict (.determined .yes)
#guard viewUnchecked Iex qEx1 == .verdict (.underdetermined ⟨true, true, false⟩)
#guard polarOut (ask (wPolar Iex qEx1)) == some (.answered (.determined .yes) .closure)
example : mentionedCls ⟨Iex, qEx1⟩ = false ∧ oneDescriptionCls ⟨Iex, qEx1⟩ = false := by decide

/-- [kernel] **A view after an update.**  Adding a candidate to the *mentioned* description turns
`determined yes` into `underdetermined`; accepting evidence leaves the free class. -/
def IgasOnly : Input := ⟨1, [[some 0]], heaterOrg, [], [], [], []⟩

theorem mentioned_candidate_invalidates :
    semanticAnswer IgasOnly qGas = .determined .yes ∧
    semanticAnswer Iheater qGas = .underdetermined ⟨true, true, false⟩ := by
  constructor
  · show semanticAnswer IgasOnly ⟨.tt, inst 0 inGas⟩ = _
    rw [semanticAnswer_oneDescription (by decide) (by decide) (by decide) (by decide)]; decide
  · show semanticAnswer Iheater ⟨.tt, inst 0 inGas⟩ = _
    rw [semanticAnswer_oneDescription (by decide) (by decide) (by decide) (by decide)]; decide

theorem cond_invalidates :
    freeFamily Cascade.I0 = true ∧ freeFamily Cascade.I0f = false ∧
    semanticAnswer Cascade.I0 Cascade.qDen ≠ semanticAnswer Cascade.I0f Cascade.qDen :=
  ⟨by decide, by decide, Cascade.filter_changes_answer⟩

/-- [kernel] Valid reuse: a description added elsewhere changes no answer about description 0. -/
def IheaterPlus : Input := ⟨2, [[some 0, some 1], [none, some 0]], heaterOrg, [], [], [], []⟩

theorem reuse_after_new_description : semanticAnswer IheaterPlus qGas = semanticAnswer Iheater qGas :=
  semanticAnswer_reuse (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (fun d hd => by simp [menQ, qGas, men, tmDesc] at hd; subst hd; decide)

/-- [kernel] **Retraction can open the cheap routes.**  Two reports under `strict` couple the
descriptions; retracting both sources makes the input a free family. -/
theorem retract_enters_free :
    freeFamily (Cascade.Examples.Inference.Iconf .strict) = false ∧
    freeFamily (Inquiry.retractSource (Inquiry.retractSource (Cascade.Examples.Inference.Iconf .strict) 0) 1) = true := by
  decide

/-- A chain of four atomic blobs `0 → 1 → 2 → 3`, and the same chain with 1 and 2 zoomed. -/
def chain4Org : Org := ⟨4, ⟨fun _ => [], fun _ _ => 0, [(0, 1), (1, 2), (2, 3)]⟩, fun x => [x.val]⟩
def chain4Zoom : Org :=
  ⟨3, ⟨fun _ => [], fun _ _ => 0, [(0, 1), (1, 2)]⟩,
    fun x => if x.val = 0 then [0] else if x.val = 1 then [1, 2] else [3]⟩
def reachF (Y ℓ : Nat) : Fml := .reaches (.v 0) Y ℓ
def Ichain : Input := ⟨1, [[some 0]], chain4Org, [], [], [], []⟩
def IchainZoom : Input := ⟨1, [[some 0]], chain4Zoom, [], [], [], []⟩
def splitOrg : Org := ⟨4, ⟨fun _ => [], fun _ _ => 0, [(0, 1), (2, 3)]⟩, fun x => [x.val]⟩
def Isplit : Input := ⟨1, [[some 0]], splitOrg, [], [], [], []⟩

/-- [kernel] **A zoomed organization is not a summary**: it shortens walks, and it invents
passage between disconnected parts. -/
theorem zoom_shortens_and_invents :
    semanticAnswer Ichain ⟨.tt, inst 0 (reachF 3 2)⟩ = .determined .no ∧
    semanticAnswer IchainZoom ⟨.tt, inst 0 (reachF 2 2)⟩ = .determined .yes ∧
    semanticAnswer Isplit ⟨.tt, inst 0 (reachF 3 10)⟩ = .determined .no ∧
    semanticAnswer IchainZoom ⟨.tt, inst 0 (reachF 2 10)⟩ = .determined .yes := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [semanticAnswer_oneDescription (by decide) (by decide) (by decide) (by decide)]; decide

/-- [kernel] **A `which` answer with an `inapplicable` possibility is rejected** by the exact
contract, although its `yes`/`no` components are the right ones. -/
theorem bogus_inapplicable_rejected :
    ¬ WhichCorrect ⟨Iheater, .tt, inGas⟩ [(0, .underdetermined ⟨true, true, true⟩)] :=
  whichCorrect_rejects_inapplicable (x := 0) (List.mem_singleton_self _) rfl

/- [executed] **Missing meaning is a refusal, not a `no`**: a transposed supply is blocked by
preparation. -/
#guard match requestOut (ask (.request ⟨[(0, .link ((chainEdgesG 6 true).map Prep.GEdge.rev) 6 .atomic)],
    chainIn 6, linkReq⟩)) with
  | some (.refused (.allDeclined tried)) =>
      tried.all fun (_, d) => match d with | .missingMeaning _ => true | _ => false
  | _ => false

/- [executed] **Malformed input and out-of-scope vocabulary are refused by validation.** -/
#guard polarOut (ask (wPolar { Iheater with nDesc := 2 } qGas)) ==
  some (.refused (.invalid (.malformed "input not well formed (Cascade.Input.checkWF)")))
#guard polarOut (ask (wPolar Iheater ⟨.tt, .constituent 1 (.d 5)⟩)) ==
  some (.refused (.invalid (.outOfScope "unbound variable, undeclared description, blob out of range, or law call out of range")))

/- [executed] **A stand-in question naming an anonymous slot is refused by validation**: the slot
has no identity across completions. -/
#guard match ask standinAnon with
  | .standins _ (.refused (.invalid (.outOfScope _))) => true
  | _ => false

/- [executed] **Resource exhaustion is a refusal that names the stage and the allowance given;
the same question is answered under a larger allowance.** -/
def tiny : AskPolicy := { AskPolicy.default with states := 3 }
#guard polarOut (askWith tiny (wPolar (coupledFan 6 6) qRegion)) ==
  some (.refused (.allDeclined [(.oneDescription, .outsideClass "class test failed"),
    (.unaryQuantifier, .outsideClass "class test failed"),
    (.qualified, .outsideClass "class test failed"),
    (.mentioned, .outsideClass "class test failed"),
    (.closure, .resource "closure search (answer block or separated guard)" 3),
    (.reference, .resource "reference search" 3)]))
#guard polarOut (ask (wPolar (coupledFan 6 6) qRegion)) ==
  some (.answered (.underdetermined ⟨true, true, false⟩) .closure)

/- [executed] … the `which` route reports the allowance it was actually given when a status
search stops there. -/
#guard whichExec 1 ⟨freeFan 3 3, .tt, .constituent 1 (.v 0)⟩ ==
  .decline (.resource "status search of description 0" 1)
/- [executed] … under allowance 3 the relevance closure decides every status the reference search
could not. -/
#guard whichOut (askWith tiny (wWhich (freeFan 3 3) (.constituent 1 (.v 0)))) ==
  some (.answered [(0, .underdetermined ⟨true, true, false⟩), (1, .underdetermined ⟨true, true, false⟩),
    (2, .underdetermined ⟨true, true, false⟩)] .status)

/- [executed] **A one-description question needs no search**: the tiny allowance does not stop it. -/
#guard polarOut (askWith tiny (wPolar (freeFan 6 6) qRegion)) ==
  some (.answered (.underdetermined ⟨true, true, false⟩) .oneDescription)

/- [executed] **The conditional claim is not a coverage claim**: a question of class `request true` on
which the direct route declines outside its class. -/
def reqOutside : RequestAsk := ⟨chainCatalogue 6 6 true, { chainIn 6 with
  constraints := [.or (.attrIs 0 (.d 2) true) (.attrIs 0 (.d 2) false)] }, linkReq⟩
#guard Setting.Account.request.classify reqOutside == some true
#guard match Setting.request.declineOf SearchPolicy.default .direct reqOutside with
  | some (.outsideClass _) => true | _ => false

/-! ## The relevance closure and the qualified interval -/

/- [executed] **Apparent coupling removed.**  In a coupled fan the descriptions share every
bearer; the existence bits of the shared bearers pass the polarity certificate and are fixed, so the
question's relevance closure is the two coupled descriptions and the answer variable, and the other
descriptions are guarded separately. -/
#guard (Inquiry.closureRunStats (coupledFan 10 12) qRegion none).2.answerVars == 3
#guard polarOut (ask (wPolar (coupledFan 10 12) qRegion)) ==
  some (.answered (.underdetermined ⟨true, true, false⟩) .closure)

/-- One description that refers to nothing or to bearer 0. -/
def IexOpen : Input := ⟨1, [[none, some 0]], fanOrg 1, [], [], [], []⟩
/-- "Does bearer 0 exist?" -/
def qEx0 : Question := ⟨.tt, .exists_ 0⟩
/-- Every existence bit fixed to 1, the certificate not consulted. -/
def allExist : Inquiry.Fixing := fun u => match u with | .ex _ => some 1 | _ => none

/- [executed] **A coupling the question reads is genuine.**  Fixing the existence bit of bearer 0
would make the answer `yes`; the question reads that bit with both polarities, the certificate
refuses the fixing, and the answer is `underdetermined` (bearer 0 may exist unreferred, or not). -/
#guard !(IexOpen.constraintsG2 qEx0).all (Inquiry.monoOK allExist true)
#guard (Inquiry.closureCore allExist (Inquiry.reduceG allExist (IexOpen.constraintsG2 qEx0)) (fun _ => true)
    (Inquiry.varsOf IexOpen (Inquiry.reduceG allExist (IexOpen.constraintsG2 qEx0))) IexOpen.gdom none).1 ==
  .verdict (.determined .yes)
#guard polarOut (ask (wPolar IexOpen qEx0)) ==
  some (.answered (.underdetermined ⟨true, true, false⟩) .closure)

/-- A contradiction about description 1 that no constant folding removes: it would have to
refer to two bearers at once. -/
def IremoteOpen : Input :=
  ⟨2, [[some 0, some 1], [none, some 0, some 1]], heaterOrg, [], [],
    [.and (.refIs (.d 1) 0) (.refIs (.d 1) 1)], []⟩

/-- The answer block of the closure procedure alone, without the separated guard. -/
def answerBlockAlone (I : Input) (q : Question) : Outcome :=
  let cs := Inquiry.reduceG (Inquiry.certifiedFixing (I.constraintsG2 q)).1 (I.constraintsG2 q)
  let P := Inquiry.partOf cs
  let V := Inquiry.varsOf I cs
  match Inquiry.solveBlock I.gdom (cs.filter (Inquiry.inside P)) (V.filter P)
      (GV.ans :: ((cs.filter (Inquiry.inside P)).flatMap G.vars ++ V.filter P))
      (fun u => P u && ((Inquiry.certifiedFixing (I.constraintsG2 q)).1 u).isNone) (· == .ans) none with
  | .done F S _ _ => .verdict (Verdict.ofPoss (Reference.possOf F S))
  | .exhausted k i => .exhausted k i

/- [executed] **The separated guard is needed.**  The contradiction lies outside the question's
closure; the answer block alone answers `underdetermined`, the guard finds that the rest has no
solution, and the answer is `noAdmissible`. -/
#guard answerBlockAlone IremoteOpen qGas == .verdict (.underdetermined ⟨true, true, false⟩)
#guard polarOut (ask (wPolar IremoteOpen qGas)) == some (.answered .noAdmissible .closure)

/-- An empty qualification: "is every description satisfying `ff` in Gas?" — vacuously yes. -/
def qAllVacuous : Question := ⟨.tt, .allQ .ff (.constituent 1 (.v 0))⟩
def qSomeVacuous : Question := ⟨.tt, .someQ .ff (.constituent 1 (.v 0))⟩

/-- [kernel] **Qualified quantifiers by the interval of their counted predicate**: on the heater,
"is some description that refers in Gas?" is underdetermined; with an empty qualification
`every` is vacuously `yes` and `some` is `no`. -/
theorem w_qualified :
    qualifiedCls ⟨Iheater, qSomeQualified⟩ = true ∧
    qualifiedExec ⟨Iheater, qSomeQualified⟩ = .answer (.underdetermined ⟨true, true, false⟩) ∧
    qualifiedExec ⟨Iheater, qAllVacuous⟩ = .answer (.determined .yes) ∧
    qualifiedExec ⟨Iheater, qSomeVacuous⟩ = .answer (.determined .no) := by decide

#guard polarOut (ask (wPolar (freeFan 10 14) qSomeQualified)) ==
  some (.answered (.underdetermined ⟨true, true, false⟩) .qualified)
#guard polarOut (ask (wPolar Iheater qAllVacuous)) == some (.answered (.determined .yes) .qualified)

/-! ## The certified-locality route is available to experts, not by default -/

/- [executed] The policy that registers certified locality before the relevance closure answers the
coupled input by the separated-component route. -/
#guard polarOut (askWith AskPolicy.withSeparated (wPolar Icorr qSame)) ==
  some (.answered (.determined .yes) .separated)

/-! ## Listed organizations and open presentations, asked through the entry

The two settings below are answered by routes whose agreement theorems give their meaning
(`listedOrganizations_agree`, `presentationBoolean_agree`).  The theorems of this section fix the
expected answers declaratively, so that the case bank can compare what `Cascade.ask` computes with
them. -/

section EntrySettings
open Cascade.Alternatives Cascade.Examples.Alternatives

/-- The three listed organizations of the concealed splice (`Cascade.Examples.Alternatives`). -/
def spliceOrgs : List Org := [OA, OB, OC]

/-- An interpretation in which the splice refers to its bearer and is energized. -/
def wSplice : World := ⟨fun d => if d = 0 then some 0 else none, fun _ => true, fun _ _ => true⟩

theorem wSplice_admissible (O : Org) : Admissible (withOrg Cascade.Examples.Alternatives.I0 O) wSplice := by
  refine ⟨fun d => ?_, fun _ _ _ _ => rfl, fun c hc => by simp [withOrg, Cascade.Examples.Alternatives.I0] at hc, fun r hr => ?_⟩
  · unfold Input.candOf
    by_cases hd : d = 0
    · subst hd; simp [withOrg, Cascade.Examples.Alternatives.I0, wSplice]
    · have : ¬ d < 1 := by omega
      simp [withOrg, Cascade.Examples.Alternatives.I0, wSplice, hd, this]
  · simp only [withOrg, Cascade.Examples.Alternatives.I0, List.mem_singleton] at hr
    subst hr
    exact ⟨0, rfl, rfl⟩

/-- In every admissible interpretation the strict report makes the splice refer and be energized. -/
theorem splice_reported {O : Org} {W : World} (hW : Admissible (withOrg Cascade.Examples.Alternatives.I0 O) W) :
    ∃ b, W.ref 0 = some b ∧ W.val 0 b = true := by
  have := hW.rep ⟨0, 0, 0, true⟩ (by simp [withOrg, Cascade.Examples.Alternatives.I0])
  simpa [Input.policyOf, withOrg, Cascade.Examples.Alternatives.I0, reportHolds] using this

/-- [kernel] **"Is the splice energized?" over the listed organizations: determined yes.** -/
theorem splice_energized_listed : semanticAnswerF Cascade.Examples.Alternatives.I0 spliceOrgs Cascade.Examples.Alternatives.qEn = .determined .yes := by
  rw [semanticAnswerF_determined_iff]
  refine ⟨⟨OA, by simp [spliceOrgs], wSplice, wSplice_admissible OA⟩, fun O _ W hW => ?_⟩
  obtain ⟨b, hb, hv⟩ := splice_reported hW
  have hp : fsem (withOrg Cascade.Examples.Alternatives.I0 O) W (withOrg Cascade.Examples.Alternatives.I0 O).laws [] Cascade.Examples.Alternatives.qEn.presup := by
    simp only [Cascade.Examples.Alternatives.qEn, Cascade.Examples.Alternatives.d0]; rw [fsem]; simp [Tm.eval, hb]
  have hq : fsem (withOrg Cascade.Examples.Alternatives.I0 O) W (withOrg Cascade.Examples.Alternatives.I0 O).laws [] Cascade.Examples.Alternatives.qEn.body := by
    simp only [Cascade.Examples.Alternatives.qEn, Cascade.Examples.Alternatives.d0]; rw [fsem]; exact ⟨b, by simpa [Tm.eval] using hb, hv⟩
  simp [answerOf, hp, hq]

/-- Whether the splice is a constituent of the wall cavity, in one listed organization. -/
theorem splice_inside_iff (O : Org) (hc : O.H.acyclicCheck = true) (h0 : 0 < O.n) (W : World)
    (hb : W.ref 0 = some 0) :
    fsem (withOrg Cascade.Examples.Alternatives.I0 O) W (withOrg Cascade.Examples.Alternatives.I0 O).laws [] Cascade.Examples.Alternatives.qIn.body ↔ 0 ∈ O.constSet ⟨0, h0⟩ := by
  simp only [Cascade.Examples.Alternatives.qIn, Cascade.Examples.Alternatives.d0]; rw [fsem]
  simp only [Tm.eval, hb, withOrg, Option.some.injEq, exists_eq_left']
  constructor
  · rintro ⟨h, hx⟩; exact (Org.mem_constSet O hc ⟨0, h⟩ 0).mpr hx
  · intro hx; exact ⟨h0, (Org.mem_constSet O hc ⟨0, h0⟩ 0).mp hx⟩

/-- [kernel] **"Is the splice inside the wall cavity?" over the listed organizations:
underdetermined** — yes in `OA` and `OC`, no in `OB`, never inapplicable. -/
theorem splice_inside_listed :
    semanticAnswerF Cascade.Examples.Alternatives.I0 spliceOrgs Cascade.Examples.Alternatives.qIn = .underdetermined ⟨true, true, false⟩ := by
  have hpre : ∀ O W, Admissible (withOrg Cascade.Examples.Alternatives.I0 O) W → fsem (withOrg Cascade.Examples.Alternatives.I0 O) W (withOrg Cascade.Examples.Alternatives.I0 O).laws [] Cascade.Examples.Alternatives.qIn.presup := by
    intro O W hW
    obtain ⟨b, hb, _⟩ := splice_reported hW
    simp only [Cascade.Examples.Alternatives.qIn, Cascade.Examples.Alternatives.d0]; rw [fsem]; simp [Tm.eval, hb]
  have hans : ∀ O, O.H.acyclicCheck = true → ∀ h0 : 0 < O.n,
      answerOf (withOrg Cascade.Examples.Alternatives.I0 O) Cascade.Examples.Alternatives.qIn wSplice = if 0 ∈ O.constSet ⟨0, h0⟩ then .yes else .no := by
    intro O hc h0
    have hp := hpre O wSplice (wSplice_admissible O)
    have hi := splice_inside_iff O hc h0 wSplice rfl
    by_cases hm : 0 ∈ O.constSet ⟨0, h0⟩
    · simp [answerOf, hp, hi.mpr hm, hm]
    · have : ¬ fsem (withOrg Cascade.Examples.Alternatives.I0 O) wSplice (withOrg Cascade.Examples.Alternatives.I0 O).laws [] Cascade.Examples.Alternatives.qIn.body := fun h => hm (hi.mp h)
      simp [answerOf, hp, this, hm]
  have hy : (possSemF Cascade.Examples.Alternatives.I0 Cascade.Examples.Alternatives.qIn spliceOrgs).has .yes = true :=
    (possSemF_has Cascade.Examples.Alternatives.I0 Cascade.Examples.Alternatives.qIn .yes spliceOrgs).mpr ⟨OA, by simp [spliceOrgs], wSplice,
      wSplice_admissible OA, by rw [hans OA (by decide) (by decide)]; decide⟩
  have hn : (possSemF Cascade.Examples.Alternatives.I0 Cascade.Examples.Alternatives.qIn spliceOrgs).has .no = true :=
    (possSemF_has Cascade.Examples.Alternatives.I0 Cascade.Examples.Alternatives.qIn .no spliceOrgs).mpr ⟨OB, by simp [spliceOrgs], wSplice,
      wSplice_admissible OB, by rw [hans OB (by decide) (by decide)]; decide⟩
  have hi : (possSemF Cascade.Examples.Alternatives.I0 Cascade.Examples.Alternatives.qIn spliceOrgs).has .inapplicable = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨O, _, W, hW, he⟩ := (possSemF_has Cascade.Examples.Alternatives.I0 Cascade.Examples.Alternatives.qIn .inapplicable spliceOrgs).mp h
    have hp := hpre O W hW
    unfold answerOf at he
    split at he
    · split at he <;> cases he
    · contradiction
  unfold semanticAnswerF
  revert hy hn hi
  generalize possSemF Cascade.Examples.Alternatives.I0 Cascade.Examples.Alternatives.qIn spliceOrgs = p
  rcases p with ⟨y, n, i⟩
  simp only [Poss.has]
  rintro rfl rfl rfl
  rfl

/-- The open presentation `Form.ContractChecks.Pd`: a whole realized by part 5 or part 6, neither of
which is settled to exist. -/
abbrev Pd : Form.Pres := Form.ContractChecks.Pd

/-- [kernel] **"Does 2 reach 2 in one step?" over every completion of `Pd`: underdetermined.** -/
theorem Pd_route_verdict :
    Pd.qVerdict .tt (.atom (.route [2] [2] 1)) = .underdetermined ⟨true, true, false⟩ := by
  have h : Pd.askQ .tt (.atom (.route [2] [2] 1)) = some (.underdetermined ⟨true, true, false⟩) := by
    decide
  rw [Form.JointDemo.Pd_exact] at h
  exact Option.some.inj h

/-- [kernel] **"Does part 5 or part 6 exist?" over every completion of `Pd`: determined yes**,
though neither part alone is settled. -/
theorem Pd_either_verdict :
    Pd.qVerdict .tt (.or (.atom (.ex 5)) (.atom (.ex 6))) = .determined .yes := by
  have h : Pd.askQ .tt (.or (.atom (.ex 5)) (.atom (.ex 6))) = some (.determined .yes) := by decide
  rw [Pd.askQ_eq (by decide) (by decide) (by decide)] at h
  exact Option.some.inj h

end EntrySettings

end Cascade.Answer.Examples
