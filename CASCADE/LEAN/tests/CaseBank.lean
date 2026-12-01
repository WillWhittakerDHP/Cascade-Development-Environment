import Cascade.Cases

/-!
# The case bank — executed results, asked through `Cascade.ask`

Run with `lake env lean tests/CaseBank.lean` after `lake build`.  Every line prints the label of a
case, the expected outcome (the one established by a kernel-checked theorem or `decide` example in
the library, named in the label), the computed outcome, and how it was computed:

* `ask` — through `Cascade.ask` (or `Cascade.askWith` with the policy named), with the route that
  answered; for polar questions the reference evaluator is run beside it as an oracle and must agree;
* `procedure` — a library procedure that is not a setting of `Cascade.ask` (a listed family, a
  decomposition, the one-sided hull, explanations of a departure, a stage of a route), named.

Part A holds forty-six cases of inference, open presentations, families, organizations and admitted requests.
Part B holds the cases of the answering layer: route selection, refusals, allowances, the exact
`which` contract, coverage witnesses and description counts, questions over listed
organizations and open presentations asked through `Cascade.ask` with the answers and refusals of
those two settings, questions of the polar classes answered by the relevance closure and the
qualified interval, joint questions whose constraints read domain slots, and the stand-in
question over candidate endpoints beside the question over named endpoints.  Parts C and D hold
equivalent constraint lists, execution cases and the supply a joint question needs; Part E holds
questions over families of finite relational structures.  Part F holds the settings of Book I added
beside the presentation, joint and relational ones, each case compared as a whole reply (answer with
its route, or refusal with every route and its full reason): the implication route of the relational
setting, leaf claims, route questions through a split, reference questions over declared suppliers,
and questions about one node of a tree family — answers, *no admissible situation*, refusals outside
a class, at an allowance and by validation.  Part G holds one inference over varying interpretations
that uses organization: the landing of an occurrence over a declared family of cell-organization
suppliers, its premise deletions and discriminating readings, and the same question through the
settings of listed organizations and of one organization.  The last line reports whether every
computed outcome equals the expected one.

Groups of Part A:

1. **Core inference** (inputs from `Cascade.Examples.Inference`): conflicting testimony and
   identity, joint versus pairwise co-reference, definite disjunction without a witness, testimony
   under three policies, odd cycle versus chain (an inconsistent family), annihilation, a
   cross-bearer consequence through a supplied law, revision, qualification as parameter or filter,
   and the refusal reasons: a `which` question sent to the reference evaluator (an unsupported
   kind there), a call of an unsupplied law (out of scope) and a malformed input.
2. **Joint inquiry over open presentations** (`Form.JointDemo`): a leaking pipe that may reach the
   furnace, under two report policies; two individually definite sources that are jointly
   inconsistent; a sink trap whose air admittance valve has unsettled existence — departure
   explanations before and after the valve is observed, and an open domain slot under its exact
   contract.
3. **Open interiors** (`Cascade.Examples.Standin`): a concealed branch circuit with unknown junctions —
   underdetermined, then determined after evidence; inconsistent declarations; a refusal above the
   alternative allowance; the hull's inconclusive result against the exact union; a split into two
   alternatives answering exactly as the unsplit stand-in.
4. **Families** (`Cascade.Listed`, `Cascade.Decomposition`): correlation lost by the product of
   marginals; a coupled chain whose first position is determined only through the coupling.
   **Edges and meanings** (`Cascade.FinHigraph.Separations.Hedge`).
5. **The admitted request route** (`Combined.Public.runT`, the stage of `request/direct`): a gated
   chain whose route exists in every admissible world although no single gated edge does; the
   nearby refusals and answers.
-/

open Cascade Cascade.Answer Cascade.Examples.Inference

/-- One executed case: label, expected outcome, computed outcome, and how it was computed. -/
def caseLine (lbl : String) (expected computed : String) (via : String) : String × Bool :=
  (s!"{if expected == computed then "ok  " else "FAIL"} {lbl}\n      expected {expected}\n      computed {computed}\n      via      {via}",
   expected == computed)

/-- The first word of a printed outcome: its kind. -/
def kindOf (s : String) : String := ((s.replace "\n" " ").splitOn " ").headD ""

/-- A polar question through `Cascade.ask`, printed as the verdict outcome, with the reference
evaluator as oracle: the reply must be an answer and agree with the unbudgeted reference. -/
def askPolar (I : Input) (q : Question) : String × String :=
  match ask (.polar ⟨I, q⟩) with
  | .polar (.answered v r) =>
    let oracle := Reference.run I (.polar q) none
    if oracle == .verdict v then (reprStr (Outcome.verdict v), s!"ask, route {r.label}; reference agrees")
    else (reprStr (Outcome.verdict v), s!"ask, route {r.label}; REFERENCE DISAGREES: {reprStr oracle}")
  | .polar (.refused rf) => (s!"refused {reprStr rf}", "ask")
  | _ => ("wrong setting", "ask")

def polarCase (lbl : String) (expected : Outcome) (I : Input) (q : Question) : String × Bool :=
  let (c, via) := askPolar I q
  let ok := !(via.splitOn "DISAGREES").length.ble 1
  let r := caseLine lbl (reprStr expected) c via
  (r.1, r.2 && !ok)

/-- The kind of a polar refusal: the validation reason. -/
def refusalKind : Reply → String
  | .polar (.refused (.invalid (.malformed _))) => "malformed"
  | .polar (.refused (.invalid (.outOfScope _))) => "outOfScope"
  | r => match r with | .polar o => reprStr o | _ => "wrong setting"

def coreCases : List (String × Bool) := [
  polarCase "conflict, record (conflict_record)"
    (.verdict (.underdetermined ⟨true, true, false⟩)) (Iconf .record) qCo,
  polarCase "conflict, strict (conflict_strict)" (.verdict (.determined .no)) (Iconf .strict) qCo,
  polarCase "joint 'exactly two' over F1 (pairwise_joint_core)" (.verdict (.determined .yes)) IF1 qTwo,
  polarCase "joint 'exactly two' over F2 (pairwise_joint_core)" (.verdict (.determined .no)) IF2 qTwo,
  polarCase "Gas or Electric (disjunction_core)" (.verdict (.determined .yes)) Idisj qGE,
  polarCase "testimony, record (testimony_record)"
    (.verdict (.underdetermined ⟨true, true, true⟩)) (Itest .record) qT,
  polarCase "testimony, ifDenotes (testimony_ifDenotes)"
    (.verdict (.underdetermined ⟨true, false, true⟩)) (Itest .ifDenotes) qT,
  polarCase "testimony, strict (testimony_strict)" (.verdict (.determined .yes)) (Itest .strict) qT,
  polarCase "odd cycle: inconsistent family (cycle_noAdmissible)" (.verdict .noAdmissible) (Icyc true) qc0,
  polarCase "chain: open (chain_open)" (.verdict (.underdetermined ⟨true, true, false⟩)) (Icyc false) qc0,
  polarCase "annihilated Heater, support (annihilation_run)" (.verdict (.determined .yes)) (Iann OHv) qCon,
  polarCase "annihilated Heater, atom membership (annihilation_run)"
    (.verdict (.determined .no)) (Iann OHv) qMem,
  polarCase "motor with breaker report (motor_breaker_run)" (.verdict (.determined .no))
    (Inquiry.Examples.Ipanel [Inquiry.Examples.breakerOff]) Inquiry.Examples.qE,
  polarCase "motor without the report (motor_breaker_run)"
    (.verdict (.underdetermined ⟨true, true, false⟩)) (Inquiry.Examples.Ipanel []) Inquiry.Examples.qE,
  polarCase "revision: retracting the source reopens (revision_run)"
    (.verdict (.underdetermined ⟨true, true, false⟩))
    (Inquiry.retractSource Inquiry.Examples.Irep 0) Inquiry.Examples.qE,
  polarCase "qualification as parameter (qualification_filter_run)"
    (.verdict (.underdetermined ⟨true, true, false⟩)) Cascade.I0 Cascade.qDen,
  polarCase "qualification as filter (qualification_filter_run)"
    (.verdict (.determined .yes)) Cascade.I0f Cascade.qDen,
  caseLine "a which question sent to the reference evaluator: an unsupported kind there (Reference.run_which_reason)"
    "unsupportedQuestion"
    (match Reference.run Inquiry.Examples.IB (.which Inquiry.Examples.κw Inquiry.Examples.pw) none with
      | .unsupported (.unsupportedQuestion _) => "unsupportedQuestion" | o => reprStr o)
    "procedure Cascade.Reference.run (diagnostic); through ask the question is a which question (Part B)",
  caseLine "a call of an unsupplied law: refused as out of scope (needs_outOfScope)" "outOfScope"
    (refusalKind (ask (.polar ⟨Inquiry.Examples.IB, ⟨.tt, .law 7 [.d 0]⟩⟩))) "ask, validation",
  caseLine "an input with an out-of-range report: refused as malformed (Reference.run_malformed_reason)"
    "malformed"
    (refusalKind (ask (.polar ⟨{ Inquiry.Examples.IB with reports := [⟨0, 99, 0, true⟩] }, ⟨.tt, .tt⟩⟩)))
    "ask, validation"]

def jointVerdict (J : Form.Joint.JInput) (q : Form.Joint.JQ) : String × String :=
  match ask (.joint ⟨J, q⟩) with
  | .joint (.answered v r) => (reprStr (Form.Joint.JInput.JOut.verdict v), s!"ask, route {r.label}")
  | .joint (.refused rf) => (s!"refused {reprStr rf}", "ask")
  | _ => ("wrong setting", "ask")

def formCases : List (String × Bool) := [
  let (c, v) := jointVerdict (Form.JointDemo.Jl .record) Form.JointDemo.qReach
  caseLine "leaking pipe reaches the furnace? record"
    (reprStr (Form.Joint.JInput.JOut.verdict (.underdetermined ⟨true, true, false⟩))) c v,
  let (c, v) := jointVerdict (Form.JointDemo.Jl .strict) Form.JointDemo.qReach
  caseLine "leaking pipe reaches the furnace? strict"
    (reprStr (Form.Joint.JInput.JOut.verdict (.determined .no))) c v,
  let (c, v) := jointVerdict Form.JointDemo.Jid Form.JointDemo.qReach
  caseLine "two definite sources, jointly inconsistent"
    (reprStr (Form.Joint.JInput.JOut.verdict .noAdmissible)) c v,
  caseLine "sink trap, valve unobserved: legitimate, unexcused and misclassified departures viable"
    (reprStr ([(.legitimate, .viable), (.unexcused, .viable), (.misclassified, .viable)] :
      List (Form.Joint.JInput.XRow × Form.Joint.JInput.XStat)))
    (reprStr (Form.JointDemo.JT2.varExplain Form.JointDemo.VT 0 "vented trap" Form.JointDemo.rVent []))
    "procedure Form.Joint.JInput.varExplain (inquiry: explanations, not a verdict)",
  caseLine "sink trap, valve observed: every departure legitimate"
    (reprStr ([(.legitimate, .viable), (.unexcused, .excluded), (.misclassified, .excluded)] :
      List (Form.Joint.JInput.XRow × Form.Joint.JInput.XStat)))
    (reprStr ((Form.JointDemo.JT2 Form.JointDemo.PT').varExplain Form.JointDemo.VT 0 "vented trap"
      Form.JointDemo.rVent []))
    "procedure Form.Joint.JInput.varExplain (inquiry: explanations, not a verdict)",
  let (c, v) := match ask (.joint ⟨Form.JointDemo.JT2, ⟨.tt, .slot "drains" [1]⟩⟩) with
    | .joint (.answered v r) => (reprStr (Form.Joint.JInput.ProgOut.verdict v), s!"ask, route {r.label}")
    | _ => ("not answered", "ask")
  caseLine "does the sink drain? open under the exact contract"
    (reprStr (Form.Joint.JInput.ProgOut.verdict (.underdetermined ⟨true, true, false⟩))) c v]

/-- A stand-in question through `Cascade.askWith`, printed as the stand-in outcome. -/
def askStandins {n : Nat} (p : AskPolicy) (ps : List (Cascade.Standin n)) (S T : List (Fin n))
    (ℓ : Nat) : String × String :=
  match askWith p (.standins n ⟨ps, S, T, ℓ, none⟩) with
  | .standins _ (.answered a r) =>
    let o : Cascade.Standin.Outcome := match a with
      | .noAdmissible => .noAdmissible | .determined .yes => .determined true
      | .determined .no => .determined false
      | .determined .inapplicable => .unsupported "inapplicable"
      | .underdetermined y z _ => .underdetermined ((y.map Prod.snd).getD []) ((z.map Prod.snd).getD [])
    (reprStr o, s!"ask, route {r.label}")
  | .standins _ (.refused (.allDeclined [(_, .resource _ k)])) =>
    (reprStr (Cascade.Standin.Outcome.refused k), "ask, refused at the alternative allowance")
  | .standins _ (.refused rf) => (s!"refused {reprStr rf}", "ask")
  | _ => ("wrong setting", "ask")

def openCases : List (String × Bool) :=
  open Cascade.Examples.Standin Cascade.Standin in
  let d := AskPolicy.default
  [let (c, v) := askStandins d [p0] B R 3
   caseLine "concealed circuit, interior unknown: underdetermined"
      (kindOf (reprStr (Outcome.underdetermined p0.hiN p0.known))) (kindOf c) v,
   let (c, v) := askStandins d [p1] B R 2
   caseLine "after excluding 2→1, bound 2: a determined no" (reprStr (Outcome.determined false)) c v,
   let (c, v) := askStandins d [p2] B R 3
   caseLine "after evidence for 2→3→1: a determined yes" (reprStr (Outcome.determined true)) c v,
   let (c, v) := askStandins d [pBad] B R 3
   caseLine "inconsistent declarations: no admissible situation" (reprStr Outcome.noAdmissible) c v,
   let (c, v) := askStandins { d with alternatives := 1 } [p0, p1] B R 3
   caseLine "two alternatives, allowance 1: refused, not answered" (reprStr (Outcome.refused 1)) c
     (v ++ " (alternatives := 1)"),
   let (c, v) := askStandins d [altA, altB] B R 2
   caseLine "two alternatives, exact union: a determined no" (reprStr (Outcome.determined false)) c v,
   caseLine "the same alternatives through the hull: inconclusive"
      (reprStr Outcome.inconclusive) (reprStr (askHull [altA, altB] B R 2))
      "procedure Cascade.Standin.askHull (one-sided; not an exact answer)",
   let (c, v) := askStandins d [p0.supplyPresent (ed 2 1), p0.supplyAbsent (ed 2 1)] B R 3
   caseLine "split on 2→1 and recombined: the unsplit answer"
      (kindOf (reprStr (ask p0 B R 3))) (kindOf c) v]

def edgeCases : List (String × Bool) :=
  open Cascade.FinHigraph.Separations in
  [caseLine "a blob and one of its subblobs have the same meaning (Hedge)"
      "true" (toString (decide (FinHigraph.ordMeaning Hedge μedge 0 = FinHigraph.ordMeaning Hedge μedge 1)))
      "decision of the organization's meaning",
   caseLine "yet 0 → 1 is an edge and 1 → 1 is not: edges are not a function of meanings"
      "(true, false)"
      (toString (decide (((0 : Fin 3), (1 : Fin 3)) ∈ Hedge.edge),
        decide (((1 : Fin 3), (1 : Fin 3)) ∈ Hedge.edge)))
      "decision of edge membership"]

def familyCases : List (String × Bool) :=
  [caseLine "correlated family: 'equal coordinates?' determined"
      (reprStr (Cascade.Listed.Verdict.determined true))
      (reprStr (Cascade.Listed.eval [(false, false), (true, true)] (fun p : Bool × Bool => p.1 == p.2)))
      "procedure Cascade.Listed.eval (a listed family; not a setting)",
   caseLine "product of its marginals: underdetermined"
      "Cascade.Listed.Verdict.underdetermined"
      (kindOf (reprStr (Cascade.Listed.eval (Cascade.Abstraction.marginals [(false, false), (true, true)])
        (fun p : Bool × Bool => p.1 == p.2))))
      "procedure Cascade.Listed.eval",
   caseLine "coupled chain: first position determined through the coupling"
      (reprStr [1])
      (reprStr (Cascade.Decomposition.proj Cascade.Decomposition.parity [] [0, 1, 2] [[3, 5, 7], [4, 6, 9]]))
      "procedure Cascade.Decomposition.proj (a decomposition tool; not a setting)",
   caseLine "the same position without the coupling: 'is it 1?' underdetermined"
      "Cascade.Listed.Verdict.underdetermined"
      (kindOf (reprStr (Cascade.Listed.eval [0, 1, 2] (fun a : Nat => a == 1))))
      "procedure Cascade.Listed.eval"]

/-- `k` atomic blobs, blob `i` holding bearer `i`; organization edges `i → i+1`. -/
def chainI (k : Nat) (cons : List Fml) : Input :=
  { Cascade.Answer.Examples.chainIn k with constraints := cons }

def chainEdges := Cascade.Answer.Examples.chainEdgesG
def chainCat := Cascade.Answer.Examples.chainCatalogue
def req : Prep.Request := Cascade.Answer.Examples.linkReq
def reqNeg : Prep.Request := Cascade.Answer.Examples.linkReqNeg
/-- A fan of `N` further descriptions over the chain's blobs (or none), optionally coupled. -/
def reqFan (K N : Nat) (coupled : Bool) : Input :=
  { chainI K [] with
    nDesc := N + 3
    cands := [[some 0], [some (K - 1)], [some 1000]] ++
      List.replicate N (none :: (List.range K).map some)
    constraints := if coupled then [.not (.coref (.d 3) (.d 4))] else [] }
/-- "Does some description reach the far end?" -/
def reqSome : Prep.Request := ⟨.base .tt, .someQ (.base .tt) (.slot 0 [.v 0, .d 1])⟩
/-- "Does every referring description fail to reach the far end?" -/
def reqAll : Prep.Request := ⟨.base .tt, .allQ (.base (.denotes (.v 0))) (.not (.slot 0 [.v 0, .d 1]))⟩
/-- A request presupposing that the gate's description refers. -/
def reqPresup : Prep.Request := ⟨.base (.denotes (.d 2)), .not (.slot 0 [.d 0, .d 1])⟩
/-- The six-blob chain, with the gate's description possibly referring to nothing. -/
def chainOpt : Input := { chainI 6 [] with cands := [[some 0], [some 5], [none, some 1000]] }

def showT (S : Prep.Catalogue) (I : Input) (r : Prep.Request) (B : Nat) : String :=
  match (Combined.Public.runT S I r B).val.1 with
  | Combined.Public.TOut.answered v _ _ => s!"answered {reprStr v}"
  | o => kindOf (reprStr o)

def certOf (S : Prep.Catalogue) (I : Input) (r : Prep.Request) (B : Nat) : Nat :=
  match (Combined.Public.runT S I r B).val.1 with
  | Combined.Public.TOut.answered _ _ C => C
  | _ => 0

def B0 : Nat := 10 ^ 12
def viaT : String := "procedure Combined.Public.runT (the stage of route request/direct)"

def routeCases : List (String × Bool) :=
  let C := certOf (chainCat 30 30 true) (chainI 30 []) req B0
  [caseLine "gated chain, k = 30: a route in every world"
      s!"answered {reprStr (Verdict.determined .yes)}" (showT (chainCat 30 30 true) (chainI 30 []) req B0) viaT,
   caseLine "allowance one below the certificate: resource refusal, not an answer"
      "Combined.Public.TOut.notCertified" (showT (chainCat 30 30 true) (chainI 30 []) req (C - 1)) viaT,
   caseLine "the ¬A edge removed: underdetermined"
      s!"answered {reprStr (Verdict.underdetermined ⟨true, true, false⟩)}"
      (showT (chainCat 30 30 false) (chainI 30 []) req B0) viaT,
   caseLine "bound below the chain length: a semantic no"
      s!"answered {reprStr (Verdict.determined .no)}" (showT (chainCat 30 20 true) (chainI 30 []) req B0) viaT,
   caseLine "reversed request on one-way edges: a semantic no"
      s!"answered {reprStr (Verdict.determined .no)}"
      (showT (chainCat 30 30 true) (chainI 30 []) ⟨.base .tt, .slot 0 [.d 1, .d 0]⟩ B0) viaT,
   caseLine "transposed supply: blocked at admission, not a no"
      "Combined.Public.TOut.blocked"
      (showT [(0, .link ((chainEdges 30 true).map Prep.GEdge.rev) 30 .atomic)] (chainI 30 []) req B0) viaT]

/-! ## Part B — the answering layer -/

open Cascade.Answer.Examples in
def answerCases : List (String × Bool) :=
  let reqOut (rp : Reply) : String := match rp with
    | .request (.answered v r) => s!"answered {reprStr v} by {r.label}"
    | .request (.refused (.allDeclined tried)) =>
        "refused: " ++ ", ".intercalate (tried.map fun (r, d) => s!"{r.label} {kindOf (reprStr d)}")
    | _ => "other"
  let C := certOf (chainCat 30 30 true) (chainI 30 []) req B0
  [caseLine "one of ten descriptions over fourteen shared bearers: answered without search"
     (reprStr (Verdict.underdetermined ⟨true, true, false⟩))
     (match ask (.polar ⟨freeFan 10 14, qRegion⟩) with | .polar (.answered v _) => reprStr v | _ => "-")
     "ask (no oracle: the unbudgeted reference search holds tens of thousands of states here)",
   caseLine "the route that answered it" "polar/one-description"
     (match ask (.polar ⟨freeFan 10 14, qRegion⟩) with | .polar (.answered _ r) => r.label | _ => "-") "ask",
   caseLine "co-reference among thirty descriptions: the mention route" "polar/mentioned-descriptions"
     (match ask (.polar ⟨freeFan 30 3, qCoref01⟩) with | .polar (.answered _ r) => r.label | _ => "-") "ask",
   caseLine "'is some description in region 1?': the unary-quantifier route" "polar/unary-quantifier"
     (match ask (.polar ⟨freeFan 10 14, qSomeIn1⟩) with | .polar (.answered _ r) => r.label | _ => "-") "ask",
   caseLine "a coupled family: the relevance closure answers" "polar/relevance-closure"
     (match ask (.polar ⟨coupledFan 4 3, qRegion⟩) with | .polar (.answered _ r) => r.label | _ => "-") "ask",
   caseLine "the same under the strict policy, which has no fallback: the same route answers"
     "polar/relevance-closure"
     (match askWith AskPolicy.strict (.polar ⟨coupledFan 4 3, qRegion⟩) with
       | .polar (.answered _ r) => r.label | _ => "-") "askWith strict",
   caseLine "state allowance 3: a resource refusal naming the stage and the allowance"
     "resource reference search 3"
     (match askWith tiny (.polar ⟨coupledFan 6 6, qRegion⟩) with
       | .polar (.refused (.allDeclined t)) => match t.getLast? with
         | some (_, .resource s k) => s!"resource {s} {k}" | _ => "-"
       | _ => "-") "askWith states := 3",
   let (c, v) := askPolar (coupledFan 6 6) qRegion
   caseLine "… and answered under the default allowance"
     (reprStr (Outcome.verdict (.underdetermined ⟨true, true, false⟩))) c v,
   caseLine "a which question through ask: the exact status of each description"
     (reprStr ([(0, Verdict.underdetermined ⟨true, true, false⟩)] : WhichStatus))
     (match ask (.which ⟨Iheater, .tt, .constituent 1 (.v 0)⟩) with
       | .which (.answered st _) => reprStr st | _ => "-") "ask, route which/status",
   caseLine "the which route reports the allowance it was given, not 0"
     "resource status search of description 0 1"
     (match whichExec 1 ⟨freeFan 3 3, .tt, .constituent 1 (.v 0)⟩ with
       | .decline (.resource s k) => s!"resource {s} {k}" | _ => "-") "route which/status, allowance 1",
   caseLine "a request: answered by the direct route" s!"answered {reprStr (Verdict.determined .yes)} by request/direct"
     (reqOut (ask (.request ⟨chainCat 30 30 true, chainI 30 [], req⟩))) "ask",
   caseLine "work allowance below the certificate, strict: the direct route stops at its stage, the prepared closure answers"
     s!"answered {reprStr (Verdict.determined .yes)} by request/prepared-closure"
     (reqOut (askWith { AskPolicy.strict with work := C - 1 } (.request ⟨chainCat 30 30 true, chainI 30 [], req⟩)))
     "askWith strict, work := certificate - 1",
   caseLine "… and with state allowance 1 as well: refused at both stages, not answered"
     "refused: request/direct Cascade.Answer.Decline.resource, request/prepared-closure Cascade.Answer.Decline.resource"
     (reqOut (askWith { AskPolicy.strict with work := C - 1, states := 1 } (.request ⟨chainCat 30 30 true, chainI 30 [], req⟩)))
     "askWith strict, work := certificate - 1, states := 1",
   caseLine "… with the default policy, the prepared closure answers"
     s!"answered {reprStr (Verdict.determined .yes)} by request/prepared-closure"
     (reqOut (askWith { AskPolicy.default with work := C - 1 } (.request ⟨chainCat 30 30 true, chainI 30 [], req⟩)))
     "askWith work := certificate - 1",
   caseLine "transposed supply through ask: a missing meaning from every route"
     "refused: request/direct Cascade.Answer.Decline.missingMeaning, request/prepared-closure Cascade.Answer.Decline.missingMeaning, request/prepared Cascade.Answer.Decline.missingMeaning"
     (reqOut (ask (.request ⟨[(0, .link ((chainEdges 30 true).map Prep.GEdge.rev) 30 .atomic)], chainI 30 [], req⟩)))
     "ask",
   caseLine "every coverage class has a witness that classifies to it" "true" (toString witnessesClassify)
     "the accounts of the settings on Cascade.Answer.Examples.witnesses",
   caseLine "every answering or covering claim passes its live class test on the witness" "true" (toString witnessesPass)
     "the class test of each claimed route, under the default policy, on Cascade.Answer.Examples.witnesses",
   caseLine "two descriptions, one bearer: the possible description counts" "[2]"
     (match Cascade.DescriptionCount.possibleCounts 12 100000 ⟨Cascade.DescriptionCount.Examples.Ishared,
        Cascade.DescriptionCount.Examples.inGas⟩ with
       | .answered (.possible ks) _ => toString ks | _ => "-")
     "procedure Cascade.DescriptionCount.possibleCounts (not a question of ask)",
   caseLine "a coupled family: the enumeration's counts, not the interval's" "[0, 2]"
     (match Cascade.DescriptionCount.possibleCounts 12 100000 ⟨Cascade.DescriptionCount.Examples.Icoupled,
        Cascade.DescriptionCount.Examples.inGas⟩ with
       | .answered (.possible ks) _ => toString ks | _ => "-")
     "procedure Cascade.DescriptionCount.possibleCounts"]

open Cascade.Answer.Examples in
/-- Requests through `Cascade.ask`: direct and non-direct shapes, negated and quantified requests, free
and coupled families, supply present, absent and defective, both policies, allowances, validation
refusals, the empty family and a failing presupposition.  Each answer is compared with the
unbudgeted prepared reference route (`Combined.Public.generalT`, an oracle beside the entry). -/
def requestCases : List (String × Bool) :=
  let reqOut (rp : Reply) : String := match rp with
    | .request (.answered v r) => s!"answered {reprStr v} by {r.label}"
    | .request (.refused (.allDeclined tried)) =>
        "refused: " ++ ", ".intercalate (tried.map fun (r, d) => s!"{r.label} {kindOf (reprStr d)}")
    | .request (.refused (.invalid d)) => s!"refused by validation: {kindOf (reprStr d)}"
    | _ => "other"
  let oracle (S : Prep.Catalogue) (I : Input) (r : Prep.Request) : String :=
    match Combined.Public.generalT S I r none with
    | .general (.verdict v) => reprStr v | o => reprStr o
  let reqCase (lbl : String) (expV : Verdict) (route : String) (p : AskPolicy)
      (S : Prep.Catalogue) (I : Input) (r : Prep.Request) : String × Bool :=
    let got := reqOut (askWith p (.request ⟨S, I, r⟩))
    let o := oracle S I r
    let r1 := caseLine lbl s!"answered {reprStr expV} by {route}" got
      s!"askWith; prepared reference oracle: {o}"
    (r1.1, r1.2 && o == reprStr expV)
  [reqCase "direct-shaped request: the counted direct route answers" (.determined .yes)
     "request/direct" AskPolicy.default (chainCat 6 6 true) (chainI 6 []) req,
   reqCase "negated request, both gate edges: no in every world" (.determined .no)
     "request/prepared-closure" AskPolicy.default (chainCat 6 6 true) (chainI 6 []) reqNeg,
   reqCase "negated request, one gate edge: open" (.underdetermined ⟨true, true, false⟩)
     "request/prepared-closure" AskPolicy.default (chainCat 6 6 false) (chainI 6 []) reqNeg,
   reqCase "'does some description reach the far end?' (quantified)" (.determined .yes)
     "request/prepared-closure" AskPolicy.default (chainCat 6 6 true) (chainI 6 []) reqSome,
   reqCase "'does no referring description reach it?' over a free fan" (.underdetermined ⟨true, true, false⟩)
     "request/prepared-closure" AskPolicy.default (chainCat 6 6 false) (reqFan 6 2 false) reqAll,
   reqCase "quantified request over a coupled fan" (.determined .yes)
     "request/prepared-closure" AskPolicy.default (chainCat 6 6 true) (reqFan 6 3 true) reqSome,
   reqCase "strict policy: the prepared closure answers without a fallback" (.underdetermined ⟨true, true, false⟩)
     "request/prepared-closure" AskPolicy.strict (chainCat 6 6 false) (chainI 6 []) reqNeg,
   reqCase "an empty admissible family: noAdmissible is an answer" .noAdmissible
     "request/prepared-closure" AskPolicy.default (chainCat 6 6 true) (chainI 6 [.ff]) reqNeg,
   reqCase "a presupposition that may fail: inapplicable is a possible answer" (.underdetermined ⟨false, true, true⟩)
     "request/prepared-closure" AskPolicy.default (chainCat 6 6 true) chainOpt reqPresup,
   caseLine "strict, state allowance 1, coupled fan: refused at the allowance, never answered"
     "refused: request/direct Cascade.Answer.Decline.outsideClass, request/prepared-closure Cascade.Answer.Decline.resource"
     (reqOut (askWith { AskPolicy.strict with states := 1 } (.request ⟨chainCat 6 6 false, reqFan 6 3 true, reqAll⟩)))
     "askWith strict, states := 1",
   caseLine "default, state allowance 1: the fallback also stops at its allowance"
     "refused: request/direct Cascade.Answer.Decline.outsideClass, request/prepared-closure Cascade.Answer.Decline.resource, request/prepared Cascade.Answer.Decline.resource"
     (reqOut (askWith { AskPolicy.default with states := 1 } (.request ⟨chainCat 6 6 false, reqFan 6 3 true, reqAll⟩)))
     "askWith states := 1",
   caseLine "no meaning supplied: a missing meaning, never underdetermined"
     "refused: request/direct Cascade.Answer.Decline.outsideClass, request/prepared-closure Cascade.Answer.Decline.missingMeaning, request/prepared Cascade.Answer.Decline.missingMeaning"
     (reqOut (ask (.request ⟨[], chainI 6 [], reqNeg⟩))) "ask",
   caseLine "a table supplied for a link slot: a defective supply (arity), a missing meaning"
     "refused: request/direct Cascade.Answer.Decline.outsideClass, request/prepared-closure Cascade.Answer.Decline.missingMeaning, request/prepared Cascade.Answer.Decline.missingMeaning"
     (reqOut (ask (.request ⟨[(0, .table [0])], chainI 6 [], reqNeg⟩))) "ask",
   caseLine "a malformed input: refused by validation"
     "refused by validation: Cascade.Answer.Decline.malformed"
     (reqOut (ask (.request ⟨chainCat 6 6 true, { chainI 6 [] with cands := [[some 0]] }, reqNeg⟩))) "ask",
   caseLine "an undeclared description as a slot argument: refused by validation"
     "refused by validation: Cascade.Answer.Decline.outOfScope"
     (reqOut (ask (.request ⟨chainCat 6 6 true, chainI 6 [], ⟨.base .tt, .slot 0 [.d 0, .d 7]⟩⟩))) "ask",
   caseLine "an undeclared description in the request's own presupposition: refused by validation"
     "refused by validation: Cascade.Answer.Decline.outOfScope"
     (reqOut (ask (.request ⟨chainCat 6 6 true, chainI 6 [], ⟨.base (.denotes (.d 9)), .slot 0 [.d 0, .d 1]⟩⟩))) "ask"]

open Cascade.Answer.Examples in
/-- Stand-in questions through `Cascade.ask` beyond the class of `Cascade.Standin.askUngated`: endpoints of unsettled
existence, endpoints that exist nowhere, an anonymous slot, inconsistent declarations, gated edges
over a world input with the gate open, closed or open in some worlds, correlated alternatives
against the product of their marginals, gated edges without a world input, an empty world family,
and the allowances. -/
def standinCases : List (String × Bool) :=
  let tiny : AskPolicy := { AskPolicy.default with states := 0 }
  [caseLine "junction 3 of unsettled existence: yes, no and inapplicable possible, each witnessed"
     "underdetermined [yes, no, inapplicable] by standins/union" (standinKind (ask standinMaybe)) "ask",
   caseLine "an endpoint present in no completion: inapplicable, not no"
     "determined Cascade.Ans.inapplicable by standins/union"
     (standinKind (ask (.standins _ ⟨[pAbsentEnd], Cascade.Examples.Standin.B, [Cascade.Examples.Standin.s 5], 3, none⟩))) "ask",
   caseLine "an anonymous slot named: refused by validation (no identity across completions)"
     "refused by validation: Cascade.Answer.Decline.outOfScope" (standinKind (ask standinAnon)) "ask",
   caseLine "inconsistent declarations, unsettled endpoint: no admissible situation"
     "noAdmissible by standins/union"
     (standinKind (ask (.standins _ ⟨[Cascade.Examples.Standin.pBad], Cascade.Examples.Standin.B, [Cascade.Examples.Standin.s 2], 3, none⟩))) "ask",
   caseLine "a gated edge, the valve unconstrained: yes and no"
     "underdetermined [yes, no] by standins/union" (standinKind (ask (gatedAsk [pThrough] (some (wValve []))))) "ask",
   caseLine "the alternative's worlds: valve open"
     "determined Cascade.Ans.yes by standins/union"
     (standinKind (ask (gatedAsk [pThrough] (some (wValve [fValveOpen]))))) "ask",
   caseLine "the alternative's worlds: valve closed"
     "determined Cascade.Ans.no by standins/union"
     (standinKind (ask (gatedAsk [pThrough] (some (wValve [.not fValveOpen]))))) "ask",
   caseLine "correlated: the edge only where the valve is closed, none where it is open"
     "determined Cascade.Ans.no by standins/union"
     (standinKind (ask (gatedAsk [pThrough, pNoEdge] (some (wValve [.not fValveOpen, fValveOpen]))))) "ask",
   caseLine "… the product of the same marginals: yes is possible"
     "underdetermined [yes, no] by standins/union"
     (standinKind (ask (gatedAsk [pThroughMaybe] (some (wValve []))))) "ask",
   caseLine "gated edges without a world input: a missing meaning, not an answer"
     "refused: [(standins/union, Cascade.Answer.Decline.missingMeaning)]"
     (standinKind (ask (gatedAsk [pThrough] none))) "ask",
   caseLine "a world input with no admissible world: no admissible situation"
     "noAdmissible by standins/union"
     (standinKind (ask (gatedAsk [pThrough] (some ⟨{ Iheater with constraints := [.ff] }, []⟩)))) "ask",
   caseLine "state allowance 0 for the world search: refused at the allowance"
     "refused: [(standins/union, Cascade.Answer.Decline.resource)]"
     (standinKind (askWith tiny (gatedAsk [pThrough] (some (wValve []))))) "askWith states := 0",
   caseLine "two alternatives, alternative allowance 1: refused at the allowance"
     "refused: [(standins/union, Cascade.Answer.Decline.resource)]"
     (standinKind (askWith { AskPolicy.default with alternatives := 1 } (gatedAsk [pThrough, pNoEdge] (some (wValve [.not fValveOpen, fValveOpen]))))) "askWith alternatives := 1"]

open Cascade.Answer.Examples in
/-- Polar questions answered by the relevance closure and by the qualified interval, with the
reference evaluator beside them as an oracle. -/
def closureCases : List (String × Bool) :=
  let routeOf (I : Input) (q : Question) : String :=
    match ask (.polar ⟨I, q⟩) with | .polar (.answered _ r) => r.label | _ => "-"
  [polarCase "coupled fan 10×6: is description 0 in Gas?"
     (.verdict (.underdetermined ⟨true, true, false⟩)) (coupledFan 10 6) qRegion,
   caseLine "… and the route" "polar/relevance-closure" (routeOf (coupledFan 10 6) qRegion) "ask",
   polarCase "a contradiction outside the closure: the separated guard finds it"
     (.verdict .noAdmissible) IremoteOpen Cascade.Answer.Examples.qGas,
   polarCase "does bearer 0 exist? (an existence coupling the question reads)"
     (.verdict (.underdetermined ⟨true, true, false⟩)) IexOpen qEx0,
   polarCase "a law call in a free family: in Gas or not" (.verdict (.underdetermined ⟨true, true, false⟩))
     IheaterLaw qLaw,
   caseLine "… answered by" "polar/relevance-closure" (routeOf IheaterLaw qLaw) "ask",
   polarCase "a nested quantifier over a coupled family: the description that must refer co-refers with itself"
     (.verdict (.determined .yes)) IheaterCons qSomeCoref,
   polarCase "a qualified quantifier: some description that refers is in Gas (w_qualified)"
     (.verdict (.underdetermined ⟨true, true, false⟩)) Iheater qSomeQualified,
   caseLine "… answered by" "polar/qualified-quantifier" (routeOf Iheater qSomeQualified) "ask",
   polarCase "an empty qualification: every is vacuously yes (w_qualified)"
     (.verdict (.determined .yes)) Iheater qAllVacuous,
   caseLine "state allowance 3: the closure declines at its allowance, naming its stage"
     "polar/relevance-closure resource closure search (answer block or separated guard) 3"
     (match askWith tiny (.polar ⟨coupledFan 6 6, qRegion⟩) with
       | .polar (.refused (.allDeclined t)) =>
         match t.find? (·.1 == .closure) with
         | some (r, .resource s k) => s!"{r.label} resource {s} {k}" | _ => "-"
       | _ => "-") "askWith states := 3",
   caseLine "the strict policy with state allowance 3: refused, the closure route last, at its allowance"
     "polar/relevance-closure resource closure search (answer block or separated guard) 3"
     (match askWith { AskPolicy.strict with states := 3 } (.polar ⟨coupledFan 6 6, qRegion⟩) with
       | .polar (.refused (.allDeclined t)) => match t.getLast? with
         | some (r, .resource s k) => s!"{r.label} resource {s} {k}" | _ => "-"
       | _ => "-") "askWith strict, states := 3"]

open Cascade.Answer.Examples in
/-- Questions over listed organizations and open presentations, asked through `Cascade.ask`. -/
def entryCases : List (String × Bool) :=
  let orgsOut (rp : Reply) : String := match rp with
    | .orgs (.answered v r) => s!"answered {reprStr v} by {r.label}"
    | .orgs (.refused (.invalid d)) => s!"refused by validation: {kindOf (reprStr d)}"
    | .orgs (.refused (.allDeclined t)) => s!"refused: {t.map (·.1.label)}"
    | _ => "wrong setting"
  let presOut (rp : Reply) : String := match rp with
    | .presentation (.answered v r) => s!"answered {reprStr v} by {r.label}"
    | .presentation (.refused (.invalid d)) => s!"refused by validation: {kindOf (reprStr d)}"
    | .presentation (.refused (.allDeclined t)) => s!"refused: {t.map (·.1.label)}"
    | _ => "wrong setting"
  [caseLine "listed organizations: is the splice energized? (splice_energized_listed)"
      s!"answered {reprStr (Verdict.determined .yes)} by orgs/listed"
      (orgsOut (ask (.orgs ⟨Cascade.Examples.Alternatives.I0, spliceOrgs, 1, Cascade.Examples.Alternatives.qEn⟩))) "ask",
   caseLine "listed organizations: is the splice inside the wall cavity? (splice_inside_listed)"
      s!"answered {reprStr (Verdict.underdetermined ⟨true, true, false⟩)} by orgs/listed"
      (orgsOut (ask (.orgs ⟨Cascade.Examples.Alternatives.I0, spliceOrgs, 1, Cascade.Examples.Alternatives.qIn⟩))) "ask",
   caseLine "listed organizations: a question naming a blob beyond the ports is refused by validation"
      "refused by validation: Cascade.Answer.Decline.malformed"
      (orgsOut (ask (.orgs ⟨Cascade.Examples.Alternatives.I0, spliceOrgs, 0, Cascade.Examples.Alternatives.qIn⟩))) "ask",
   caseLine "open presentation: does 2 reach 2 in one step? (Pd_route_verdict)"
      s!"answered {reprStr (Verdict.underdetermined ⟨true, true, false⟩)} by presentation/boolean"
      (presOut (ask (.presentation ⟨Pd, .tt, .atom (.route [2] [2] 1)⟩))) "ask",
   caseLine "open presentation: does part 5 or part 6 exist? (Pd_either_verdict)"
      s!"answered {reprStr (Verdict.determined .yes)} by presentation/boolean"
      (presOut (ask (.presentation ⟨Pd, .tt, .or (.atom (.ex 5)) (.atom (.ex 6))⟩))) "ask",
   caseLine "open presentation: a question naming an undeclared referent is refused by validation"
      "refused by validation: Cascade.Answer.Decline.malformed"
      (presOut (ask (.presentation ⟨Pd, .tt, .atom (.ex 7)⟩))) "ask"]

/-- A decline, by its kind; a missing meaning of the joint routes with the first clause of its message. -/
def declineKind (d : Decline) : String :=
  let k := (((reprStr d).replace "\n" " ").splitOn " ").headD ""
  match d with
  | .missingMeaning m => if m.startsWith "joint inquiry:" then s!"{k} ({((m.splitOn ":").getD 1 "").trimAscii.toString})" else k
  | _ => k

/-- A joint reply: the verdict and its route, or the refusal with every route's reason. -/
def jointKind : Reply → String
  | .joint (.answered v r) => s!"{reprStr v} by {r.label}"
  | .joint (.refused (.invalid d)) => s!"refused by validation: {declineKind d}"
  | .joint (.refused (.allDeclined t)) =>
    s!"refused: {", ".intercalate (t.map fun (x : JointRoute × Decline) => s!"{x.1.label} {declineKind x.2}")}"
  | _ => "other"

open Form.JointSlotsDemo in
/-- Joint questions whose constraints read domain slots, through `Cascade.ask`
(`Form.JointSlotsDemo`): adequate and refused inputs, every refusal reason of the
completion-relative route, an adequate empty family, and the slot-free route left as it was. -/
def jointSlotCases : List (String × Bool) :=
  let unresolved (ps : List (String × List Nat)) (cs : List Ans) := s!"refused: joint/progress Cascade.Answer.Decline.outsideClass, joint/completion-relative Cascade.Answer.Decline.missingMeaning (unresolved meaning, open at {reprStr ps}; the answers {reprStr cs} hold under one completion-relative reading and not under another)"
  let unfaithful (ps : List (String × List Nat)) := s!"refused: joint/progress Cascade.Answer.Decline.outsideClass, joint/completion-relative Cascade.Answer.Decline.missingMeaning (the supplied meaning leaves its contract at {reprStr ps}, where it matters on the potential-admission stratum)"
  [caseLine "'vents outdoors' as a constraint, contract [2, 3]: adequate (Form.JointSlotsDemo.jc_routes)"
     "Cascade.Verdict.determined (Cascade.Ans.no) by joint/completion-relative"
     (jointKind (ask (.joint ⟨JC 2 2 3, qFlue⟩))) "ask",
   caseLine "… contract [1, 3]: the supplied formula has a verdict, the meaning is unresolved (jc_not_invariant)"
     (unresolved [("vents outdoors", [2])] [.no]) (jointKind (ask (.joint ⟨JC 2 1 3, qFlue⟩))) "ask",
   caseLine "… a one-connection meaning against a contract fixing two: unfaithful on the stratum (jc_routes)"
     (unfaithful [("vents outdoors", [2])]) (jointKind (ask (.joint ⟨JC 1 2 2, qFlue⟩))) "ask",
   caseLine "an open member realizing only answers forced elsewhere: adequate, not pointwise (jb_not_pointwise)"
     "Cascade.Verdict.underdetermined { yes := true, no := true, inap := false } by joint/completion-relative"
     (jointKind (ask (.joint ⟨JB, qLabel⟩))) "ask",
   caseLine "… the neighbouring question: unresolved, naming the contested answer (jb_routes)"
     (unresolved [("vents", [2])] [.no]) (jointKind (ask (.joint ⟨JB, qDirect⟩))) "ask",
   caseLine "faithful only on the family it admits: unfaithful, never the circular verdict (self_filtering_rejected)"
     (unfaithful [("S", [0])]) (jointKind (ask (.joint ⟨Jself mAttr, qAttr⟩))) "ask",
   caseLine "… the meaning faithful on the stratum: yes or no (self_routes)"
     "Cascade.Verdict.underdetermined { yes := true, no := true, inap := false } by joint/completion-relative"
     (jointKind (ask (.joint ⟨Jself .tt, qAttr⟩))) "ask",
   caseLine "one rule, a varying extension, no family-fixed reading: adequate (var_rule_not_fixed)"
     "Cascade.Verdict.determined (Cascade.Ans.yes) by joint/completion-relative"
     (jointKind (ask (.joint ⟨Jvar, qAttr⟩))) "ask",
   caseLine "every rule agrees, a reference-dependent reading does not: a conservative refusal (rv_conservative)"
     (unresolved [("S", [0])] [.yes]) (jointKind (ask (.joint ⟨Jrv, qTT⟩))) "ask",
   caseLine "a constraint slot without a meaning: an obligation, never an answer"
     "refused: joint/progress Cascade.Answer.Decline.outsideClass, joint/completion-relative Cascade.Answer.Decline.missingMeaning (obligations [Form.Joint.JInput.JNeed.meaning \"vents outdoors\"])"
     (jointKind (ask (.joint ⟨{ JC 2 2 3 with meanings := [] }, qFlue⟩))) "ask",
   caseLine "a constraint slot without a contract: adequacy cannot be assessed"
     "refused: joint/progress Cascade.Answer.Decline.outsideClass, joint/completion-relative Cascade.Answer.Decline.missingMeaning (no contract for [vents outdoors])"
     (jointKind (ask (.joint ⟨{ JC 2 2 3 with contracts := [] }, qFlue⟩))) "ask",
   caseLine "a contract naming an argument the instance lacks: an unusable contract"
     "refused: joint/progress Cascade.Answer.Decline.outsideClass, joint/completion-relative Cascade.Answer.Decline.missingMeaning (unusable contract at [(\"vents outdoors\", [2])])"
     (jointKind (ask (.joint ⟨{ JC 2 2 3 with contracts := [⟨"vents outdoors", .atom (.route [.arg 3] [.ext 4] 1), .tt⟩] }, qFlue⟩))) "ask",
   caseLine "the collar–pipe connection observed absent: the slot is forced false, an adequate empty family"
     "Cascade.Verdict.noAdmissible by joint/completion-relative"
     (jointKind (ask (.joint ⟨{ JC 2 2 3 with pres := Form.JointDemo.PA.observeAbsent (2, 6) }, qFlue⟩))) "ask",
   caseLine "a constraint slot over an undeclared description: refused by validation"
     "refused by validation: Cascade.Answer.Decline.malformed"
     (jointKind (ask (.joint ⟨{ JC 2 2 3 with constraints := [.slot "vents outdoors" [7]] }, qFlue⟩))) "ask",
   caseLine "a question slot with slot-free constraints: the pointwise route refuses, the exact analysis certifies (jbq_routes)"
     "Cascade.Verdict.underdetermined { yes := true, no := true, inap := false } by joint/completion-relative"
     (jointKind (ask (.joint ⟨JBq, qOr⟩))) "ask",
   caseLine "a slot-free condition packaged with the slot in one constraint: the same stratum, certified (packaging_routes)"
     "Cascade.Verdict.determined (Cascade.Ans.yes) by joint/completion-relative"
     (jointKind (ask (.joint ⟨Jpack cJoined, qAttr⟩))) "ask",
   caseLine "… the same conditions listed separately: certified, with the same verdict (packaging_routes)"
     "Cascade.Verdict.determined (Cascade.Ans.yes) by joint/completion-relative"
     (jointKind (ask (.joint ⟨Jpack cSplit, qAttr⟩))) "ask"]

open Cascade.Answer.Examples Cascade.Examples.StandinCandidates in
/-- The two stand-in questions — named endpoints and candidate endpoints — through `Cascade.ask`
(`Cascade.Examples.StandinCandidates`). -/
def candidateCases : List (String × Bool) :=
  let tiny : AskPolicy := { AskPolicy.default with states := 0 }
  let nm (S T : List (Fin 4)) (ps : List (Cascade.Standin 4) := [pEx]) : Ask := .standins 4 ⟨ps, S, T, 1, none⟩
  let cd (S T : List (Fin 4)) (ps : List (Cascade.Standin 4) := [pEx]) : Ask := .standinCandidates 4 ⟨ps, S, T, 1, none⟩
  [caseLine "breaker or junction 3, named: yes or inapplicable (readings_differ)"
     "underdetermined [yes, inapplicable] by standins/union" (standinKind (ask (nm [f4 0, f4 3] [f4 1]))) "ask",
   caseLine "breaker or junction 3, candidates: determined yes (readings_differ)"
     "determined Cascade.Ans.yes by standins/candidates" (standinKind (ask (cd [f4 0, f4 3] [f4 1]))) "ask",
   caseLine "a single unsettled source (junction 3 has no edge to the receptacle), named: no or inapplicable"
     "underdetermined [no, inapplicable] by standins/union" (standinKind (ask (nm [f4 3] [f4 1]))) "ask",
   caseLine "… candidates: the same (singletons_agree)"
     "underdetermined [no, inapplicable] by standins/candidates" (standinKind (ask (cd [f4 3] [f4 1]))) "ask",
   caseLine "endpoints known present, candidates: as named (present_agree)"
     "determined Cascade.Ans.yes by standins/candidates" (standinKind (ask (cd [f4 0, f4 1] [f4 1, f4 0]))) "ask",
   caseLine "an empty source list, named: no (empty_sources)"
     "determined Cascade.Ans.no by standins/union" (standinKind (ask (nm [] [f4 1]))) "ask",
   caseLine "an empty source list, candidates: inapplicable (empty_sources)"
     "determined Cascade.Ans.inapplicable by standins/candidates" (standinKind (ask (cd [] [f4 1]))) "ask",
   caseLine "a target present in no completion, candidates: inapplicable, not no (absent_target)"
     "determined Cascade.Ans.inapplicable by standins/candidates" (standinKind (ask (cd [f4 0] [f4 2] [pNo2]))) "ask",
   caseLine "targets {absent slot, receptacle}, named: inapplicable (mixed_targets)"
     "determined Cascade.Ans.inapplicable by standins/union" (standinKind (ask (nm [f4 0] [f4 2, f4 1] [pNo2]))) "ask",
   caseLine "targets {absent slot, receptacle}, candidates: yes (mixed_targets)"
     "determined Cascade.Ans.yes by standins/candidates" (standinKind (ask (cd [f4 0] [f4 2, f4 1] [pNo2]))) "ask",
   caseLine "duplicated candidates change nothing (duplicates)"
     "determined Cascade.Ans.yes by standins/candidates" (standinKind (ask (cd [f4 0, f4 3, f4 0] [f4 1, f4 1]))) "ask",
   caseLine "inconsistent declarations, candidates: no admissible member (empty_family)"
     "noAdmissible by standins/candidates" (standinKind (ask (cd [f4 0] [f4 1] [pBad]))) "ask",
   caseLine "correlated alternatives, named: yes or inapplicable (correlated)"
     "underdetermined [yes, inapplicable] by standins/union" (standinKind (ask (nm [f4 0, f4 3] [f4 1] [pWith3, pNo3]))) "ask",
   caseLine "correlated alternatives, candidates: yes or no (correlated)"
     "underdetermined [yes, no] by standins/candidates" (standinKind (ask (cd [f4 0, f4 3] [f4 1] [pWith3, pNo3]))) "ask",
   caseLine "a gated edge, the valve unconstrained, candidates: yes and no"
     "underdetermined [yes, no] by standins/candidates"
     (standinKind (ask (.standinCandidates 2 ⟨[pThrough], [s2 0], [s2 1], 1, some (wValve [])⟩))) "ask",
   caseLine "… the alternative's worlds with the valve open: determined yes"
     "determined Cascade.Ans.yes by standins/candidates"
     (standinKind (ask (.standinCandidates 2 ⟨[pThrough], [s2 0], [s2 1], 1, some (wValve [fValveOpen])⟩))) "ask",
   caseLine "… correlated: the edge only where the valve is closed: determined no"
     "determined Cascade.Ans.no by standins/candidates"
     (standinKind (ask (.standinCandidates 2 ⟨[pThrough, pNoEdge], [s2 0], [s2 1], 1,
       some (wValve [.not fValveOpen, fValveOpen])⟩))) "ask",
   caseLine "gated edges without a world input, candidates: a missing meaning (gated_unsupplied)"
     "refused: [(standins/candidates, Cascade.Answer.Decline.missingMeaning)]"
     (standinKind (ask (.standinCandidates 2 ⟨[pThrough], [s2 0], [s2 1], 1, none⟩))) "ask",
   caseLine "a world input with no admissible world, candidates: no admissible member"
     "noAdmissible by standins/candidates"
     (standinKind (ask (.standinCandidates 2 ⟨[pThrough], [s2 0], [s2 1], 1,
       some ⟨{ Iheater with constraints := [.ff] }, []⟩⟩))) "ask",
   caseLine "state allowance 0 for the world search, candidates: refused at the allowance"
     "refused: [(standins/candidates, Cascade.Answer.Decline.resource)]"
     (standinKind (askWith tiny (.standinCandidates 2 ⟨[pThrough], [s2 0], [s2 1], 1, some (wValve [])⟩))) "askWith states := 0",
   caseLine "two alternatives, alternative allowance 1, candidates: refused at the allowance (allowance)"
     "refused: [(standins/candidates, Cascade.Answer.Decline.resource)]"
     (standinKind (askWith { AskPolicy.default with alternatives := 1 } (cd [f4 0] [f4 1] [pWith3, pNo3]))) "askWith alternatives := 1",
   caseLine "an anonymous slot named as a candidate: refused by validation"
     "refused by validation: Cascade.Answer.Decline.outOfScope"
     (standinKind (ask (.standinCandidates _ ⟨[Cascade.Examples.Standin.p0], [Cascade.Examples.Standin.s 4],
       Cascade.Examples.Standin.R, 3, none⟩))) "ask"]

open Form.JointSlotsDemo Form.JointPotentialDemo in
/-- Equivalent constraint lists through `Cascade.ask` (`Form.JointPotentialDemo`): each pair or
group holds together under every reading at every situation meeting the other conditions, and
receives one answer. -/
def presentationCases : List (String × Bool) :=
  let yes := "Cascade.Verdict.determined (Cascade.Ans.yes) by joint/completion-relative"
  let unf (ps : List (String × List Nat)) := s!"refused: joint/progress Cascade.Answer.Decline.outsideClass, joint/completion-relative Cascade.Answer.Decline.missingMeaning (the supplied meaning leaves its contract at {reprStr ps}, where it matters on the potential-admission stratum)"
  [caseLine "resolution of two clauses beside the slot: as the separate listing (packaging_classes)"
     yes (jointKind (ask (.joint ⟨Jpack cRes, qAttr⟩))) "ask",
   caseLine "De Morgan form of the packaged conjunction (packaging_classes)"
     yes (jointKind (ask (.joint ⟨Jpack cDM, qAttr⟩))) "ask",
   caseLine "the separate listing reordered (packaging_classes)"
     yes (jointKind (ask (.joint ⟨Jpack cRev, qAttr⟩))) "ask",
   caseLine "the packaged conjunction with the attribute repeated (packaging_classes)"
     yes (jointKind (ask (.joint ⟨Jpack cRed, qAttr⟩))) "ask",
   caseLine "S ∧ ¬S: no member under any reading, an adequate empty family (inconsistent_routes)"
     "Cascade.Verdict.noAdmissible by joint/completion-relative"
     (jointKind (ask (.joint ⟨Jpack cInc, qAttr⟩))) "ask",
   caseLine "… ff beside S: the same (inconsistent_routes)"
     "Cascade.Verdict.noAdmissible by joint/completion-relative"
     (jointKind (ask (.joint ⟨Jpack cIncF, qAttr⟩))) "ask",
   caseLine "a presupposition that fails everywhere: inapplicable, not noAdmissible (noAdmissible_not_inapplicable)"
     "Cascade.Verdict.determined (Cascade.Ans.inapplicable) by joint/completion-relative"
     (jointKind (ask (.joint ⟨Jpack cSplit, ⟨.ff, .tt⟩⟩))) "ask",
   caseLine "an idle slot T ∨ ¬T whose supplied meaning leaves its contract: no effect (idle_routes)"
     yes (jointKind (ask (.joint ⟨JpackT cIdle, qAttr⟩))) "ask",
   caseLine "… without the idle slot (idle_routes)"
     yes (jointKind (ask (.joint ⟨JpackT cJoined, qAttr⟩))) "ask",
   caseLine "the slot written at description 0 (occ_routes)"
     yes (jointKind (ask (.joint ⟨Jocc cOcc0, qAttr⟩))) "ask",
   caseLine "… at description 1, which refers where 0 does (occ_routes)"
     yes (jointKind (ask (.joint ⟨Jocc cOcc1, qAttr⟩))) "ask",
   caseLine "two slots, T unfaithful where S fails: refused, naming T alone (two_slots, culprits_two_slots)"
     (unf [("T", [0])]) (jointKind (ask (.joint ⟨J2 .ff, qAttr⟩))) "ask",
   caseLine "… T supplied faithfully: yes or no (two_slots)"
     "Cascade.Verdict.underdetermined { yes := true, no := true, inap := false } by joint/completion-relative"
     (jointKind (ask (.joint ⟨J2 .tt, qAttr⟩))) "ask",
   caseLine "… neither slot with an effect: yes or no whatever T means (two_slots)"
     "Cascade.Verdict.underdetermined { yes := true, no := true, inap := false } by joint/completion-relative"
     (jointKind (ask (.joint ⟨J2 .ff [.or S (.or T (.not T))], qAttr⟩))) "ask",
   caseLine "the packaged list with the meaning ff on the same stratum: refused (pack_unfaithful)"
     (unf [("S", [0])]) (jointKind (ask (.joint ⟨{ Jpack cJoined with meanings := [⟨"S", .ff⟩] }, qAttr⟩))) "ask",
   caseLine "the circular meaning, trivial question: its verdict agrees, still refused (agreement_not_faithfulness)"
     (unf [("S", [0])]) (jointKind (ask (.joint ⟨Jself mAttr, ⟨.tt, .tt⟩⟩))) "ask",
   caseLine "a meaning outside what any faithful reading admits: refused, never noAdmissible (restricted_projection_misses)"
     (unf [("S", [0])]) (jointKind (ask (.joint ⟨JK, Form.JointPotentialDemo.qTT⟩))) "ask",
   caseLine "a question slot beside an idle constraint slot: as without it (jbq_idle_routes)"
     "Cascade.Verdict.underdetermined { yes := true, no := true, inap := false } by joint/completion-relative"
     (jointKind (ask (.joint ⟨JBqIdle, qOr⟩))) "ask"]

open Form.JointSlotsDemo Form.JointPotentialDemo in
/-- The supply a joint question needs, through `Cascade.ask` (`Form.JointPotentialDemo` §9–§15):
idle mentions of unsupplied slots, needed supplies missing or unusable, type content read through a
needed or an idle meaning, the two boundaries of the invariance theorem (an ill-formed or an
uninterpreted idle conjunct, an idle role reading without its binding), culprits, a discarded idle
supply, and an answer the global contract audit would refuse. -/
def supplyCases : List (String × Bool) :=
  let yes := "Cascade.Verdict.determined (Cascade.Ans.yes) by joint/completion-relative"
  let obl (s : String) := s!"refused: joint/progress Cascade.Answer.Decline.outsideClass, joint/completion-relative Cascade.Answer.Decline.missingMeaning (obligations {s})"
  [caseLine "T contracted, no meaning, not written: yes (supply_needed_not_written)"
     yes (jointKind (ask (.joint ⟨JnoT cJoined, qAttr⟩))) "ask",
   caseLine "… T written idle (T ∨ ¬T), still no meaning: yes, its meaning is not needed (supply_needed_not_written)"
     yes (jointKind (ask (.joint ⟨JnoT cIdle, qAttr⟩))) "ask",
   caseLine "… the instances it needs: S at the referent alone (supply_needed_not_written)"
     (reprStr [("S", [0])]) (reprStr ((JnoT cIdle).neededInsts qAttr)) "procedure Form.Joint.JInput.neededInsts",
   caseLine "… the written gate of the listed standard: refused for want of T's meaning (supply_needed_not_written)"
     (reprStr (Form.Joint.JInput.SlotAdqOut.blocked [.meaning "T"])) (reprStr ((JnoT cIdle).listedAdequacy qAttr))
     "procedure Form.Joint.JInput.listedAdequacy (written gate)",
   caseLine "… T idle in a De Morgan form, repeated and placed first: yes (supply_needed_presentations)"
     yes (jointKind (ask (.joint ⟨JnoT cIdleDM, qAttr⟩))) "ask",
   caseLine "… T idle with neither meaning nor contract: yes (supply_needed_presentations)"
     yes (jointKind (ask (.joint ⟨JnoTK cIdleDM, qAttr⟩))) "ask",
   caseLine "… T idle beside an inconsistent list: an adequate empty family (supply_needed_empty_inapplicable)"
     "Cascade.Verdict.noAdmissible by joint/completion-relative"
     (jointKind (ask (.joint ⟨JnoT [.ff, .or T (.not T)], qAttr⟩))) "ask",
   caseLine "… T idle, a presupposition failing everywhere: inapplicable (supply_needed_empty_inapplicable)"
     "Cascade.Verdict.determined (Cascade.Ans.inapplicable) by joint/completion-relative"
     (jointKind (ask (.joint ⟨JnoT cIdle, ⟨.ff, .tt⟩⟩))) "ask",
   caseLine "S needed, no meaning: an obligation, never false (needed_supply_refused, needed_supply_not_false)"
     (obl (reprStr [Form.Joint.JInput.JNeed.meaning "S"])) (jointKind (ask (.joint ⟨JnoS, qAttr⟩))) "ask",
   caseLine "S needed, no contract (needed_supply_refused)"
     "refused: joint/progress Cascade.Answer.Decline.outsideClass, joint/completion-relative Cascade.Answer.Decline.missingMeaning (no contract for [S])"
     (jointKind (ask (.joint ⟨JnoSK, qAttr⟩))) "ask",
   caseLine "S needed, a contract naming an argument its instance lacks (needed_supply_refused)"
     "refused: joint/progress Cascade.Answer.Decline.outsideClass, joint/completion-relative Cascade.Answer.Decline.missingMeaning (unusable contract at [(\"S\", [0])])"
     (jointKind (ask (.joint ⟨JbadSK, qAttr⟩))) "ask",
   caseLine "T idle, its meaning reading an untyped membership: yes, the type content is not needed (pipe_routes)"
     yes (jointKind (ask (.joint ⟨JPipe cIdle, qAttr⟩))) "ask",
   caseLine "… T needed: refused for the type content its meaning reads (pipe_routes)"
     (obl (reprStr [Form.Joint.JInput.JNeed.typeContent 0 "Pipe"])) (jointKind (ask (.joint ⟨JPipe [.and A S, T], qAttr⟩))) "ask",
   caseLine "an idle conjunct naming an undeclared description: refused by validation (malformed_written_form)"
     "refused by validation: Cascade.Answer.Decline.malformed" (jointKind (ask (.joint ⟨Jpack cMal, qAttr⟩))) "ask",
   caseLine "… without it: yes (malformed_written_form)"
     yes (jointKind (ask (.joint ⟨Jpack cJoined, qAttr⟩))) "ask",
   caseLine "an idle untyped membership: refused, a need from no slot judged as written (membership_written_form)"
     (obl (reprStr [Form.Joint.JInput.JNeed.typeContent 0 "Pipe"])) (jointKind (ask (.joint ⟨JPipeF cMem, qAttr⟩))) "ask",
   caseLine "… without it: yes (membership_written_form)"
     yes (jointKind (ask (.joint ⟨JPipeF cJoined, qAttr⟩))) "ask",
   caseLine "an idle role reading without its binding: refused for the binding (role_written_form)"
     (obl (reprStr [Form.Joint.JInput.JNeed.binding 0 "Pipe"])) (jointKind (ask (.joint ⟨JRole (cRole 1), qAttr⟩))) "ask",
   caseLine "… with the binding supplied: yes (role_written_form)"
     yes (jointKind (ask (.joint ⟨JRoleB (cRole 1), qAttr⟩))) "ask",
   caseLine "… a role reading outside its type: refused by validation (role_written_form)"
     "refused by validation: Cascade.Answer.Decline.malformed" (jointKind (ask (.joint ⟨JRole (cRole 2), qAttr⟩))) "ask",
   caseLine "the culprits of two slots, by the analysis: T alone (culprits_two_slots)"
     (reprStr (Form.Joint.JInput.SlotAdqOut.unfaithful [("T", [0])])) (reprStr ((J2 .ff).slotAdequacy qAttr))
     "procedure Form.Joint.JInput.slotAdequacy",
   caseLine "the idle slot's supply discarded: the same answer (discard_idle_supply)"
     yes (jointKind (ask (.joint ⟨JpackTdrop, qAttr⟩))) "ask",
   caseLine "an idle slot supplied against its contract: answered; the data is not globally faithful (idle_rival_refuses)"
     yes (jointKind (ask (.joint ⟨JpackT cJoined, qAttr⟩))) "ask",
   caseLine "T needed only under readings S's contract excludes, supplied outside its contract: refused, conservatively (conservative_unfaithful)"
     "refused: joint/progress Cascade.Answer.Decline.outsideClass, joint/completion-relative Cascade.Answer.Decline.missingMeaning (the supplied meaning leaves its contract at [(\"T\", [0])], where it matters on the potential-admission stratum)"
     (jointKind (ask (.joint ⟨Jrel [⟨"T", .ff⟩], qAttr⟩))) "ask",
   caseLine "… T supplied within its contract: underdetermined (needed_not_contract_relative)"
     "Cascade.Verdict.underdetermined { yes := true, no := true, inap := false } by joint/completion-relative"
     (jointKind (ask (.joint ⟨Jrel [⟨"T", .tt⟩], qAttr⟩))) "ask"]

/-! Execution cases (printed in Part C): ordering, `which`, allowances, fallback, validation. -/

def mustReferD (N K : Nat) : List (List (Option Nat)) := List.replicate N ((List.range K).map some)
def neqD (i j : Nat) : Fml := .not (.coref (.d i) (.d j))
/-- A complete binary tree of disequalities over three bearers, constraints breadth-first. -/
def treeBfsD (N : Nat) : Input :=
  ⟨N, mustReferD N 3, Cascade.Answer.Examples.fanOrg 3, [], [], (List.range N).tail.map (fun i => neqD ((i - 1) / 2) i), []⟩
/-- The same constraints, reversed. -/
def treeRevD (N : Nat) : Input := { treeBfsD N with constraints := (treeBfsD N).constraints.reverse }
def cliqueD (N K : Nat) : Input :=
  ⟨N, mustReferD N K, Cascade.Answer.Examples.fanOrg K, [], [],
    (List.range N).flatMap (fun i => (List.range N).filterMap (fun j => if i < j then some (neqD i j) else none)), []⟩
/-- An input on which the relevance closure holds 104 frontier states and the reference evaluator 62. -/
def fallbackD : Input :=
  ⟨4, List.replicate 4 [some 0, some 1, some 2], Cascade.Answer.Examples.fanOrg 3, [], [],
    [neqD 0 1, .or (.constituent 1 (.d 0)) (.not (.coref (.d 0) (.d 3))), neqD 1 0,
     .or (.not (.attrIs 0 (.d 2) true)) (.attrIs 0 (.d 1) false), .or (.coref (.d 0) (.d 3)) (.attrIs 0 (.d 0) true),
     .or (.constituent 1 (.d 2)) (.not (.coref (.d 2) (.d 3))), neqD 0 1,
     .or (.constituent 1 (.d 1)) (.not (.coref (.d 1) (.d 3)))], []⟩
/-- A deterministic shuffle (linear congruential generator, Fisher–Yates). -/
def shuffleD {α} (l : List α) (seed : Nat) : List α := Id.run do
  let mut a := l.toArray
  let mut s := seed
  for i in [0:a.size] do
    let j := a.size - 1 - i
    s := (s * 1103515245 + 12345) % 2147483648
    a := a.swapIfInBounds j (s % (j + 1))
  return a.toList
/-- The tree's constraints in a shuffled order. -/
def treeShufD (N seed : Nat) : Input := { treeBfsD N with constraints := shuffleD (treeBfsD N).constraints seed }
/-- The tree on descriptions `1 … N`, listed breadth-first, beside a question about description `0`:
the tree is the rest of the input, searched for satisfiability only. -/
def treeRestD (N : Nat) : Input :=
  ⟨N + 1, mustReferD (N + 1) 3, Cascade.Answer.Examples.fanOrg 3, [], [],
    (List.range N).tail.map (fun i => neqD ((i - 1) / 2 + 1) (i + 1)), []⟩
/-- A containment cycle `0 ⊃ 1 ⊃ 2 ⊃ 0`, the last blob placing bearer 0. -/
def cyclicD : Input :=
  ⟨1, [[none, some 0]], ⟨3, ⟨fun x => if x.val = 0 then [⟨1, by decide⟩] else if x.val = 1 then [⟨2, by decide⟩]
      else [⟨0, by decide⟩], fun _ _ => 0, []⟩, fun x => if x.val = 2 then [0] else []⟩, [], [], [], []⟩
def whichKindD (r : Reply) : String :=
  match r with
  | .which (.answered st rt) => s!"{st.length} statuses by {rt.label}"
  | .which (.refused (.invalid d)) => s!"refused by validation: {declineKind d}"
  | .which (.refused (.allDeclined t)) =>
    s!"refused: {", ".intercalate ((t.filter (fun x : WhichRoute × Decline => !(x.2 matches .outsideClass _))).map
      fun (x : WhichRoute × Decline) => s!"{x.1.label} {match x.2 with | .resource s k => s!"resource ({s}, {k})" | d => declineKind d}")}"
  | _ => "other"
def wideD (K : Nat) : Input := ⟨4, List.replicate 4 [none, some 0, some 1], Cascade.Answer.Examples.fanOrg K, [], [], [], []⟩
def qRegionD : Question := ⟨.tt, .constituent 1 (.d 0)⟩

def polarKindD (r : Reply) : String :=
  match r with
  | .polar (.answered v rt) => s!"{reprStr v} by {rt.label}"
  | .polar (.refused (.invalid d)) => s!"refused by validation: {declineKind d}"
  | .polar (.refused (.allDeclined t)) =>
    s!"refused: {", ".intercalate ((t.filter (fun x : PolarRoute × Decline => !(x.2 matches .outsideClass _))).map
      fun (x : PolarRoute × Decline) => s!"{x.1.label} {match x.2 with | .resource s k => s!"resource ({s}, {k})" | d => declineKind d}")}"
  | _ => "other"

def executionCases : List (String × Bool) :=
  let ud := "Cascade.Verdict.underdetermined { yes := true, no := true, inap := false }"
  [caseLine "a binary tree of disequalities, 63 descriptions, listed breadth-first: answered"
     s!"{ud} by polar/relevance-closure" (polarKindD (ask (.polar ⟨treeBfsD 63, qRegionD⟩))) "ask",
   caseLine "… the same constraints reversed: the same answer"
     s!"{ud} by polar/relevance-closure" (polarKindD (ask (.polar ⟨treeRevD 63, qRegionD⟩))) "ask",
   caseLine "which over a free fan of 12 descriptions: every status, by the closure route"
     "12 statuses, each yes or no"
     (match ask (.which ⟨Cascade.Answer.Examples.freeFan 12 12, .tt, .constituent 1 (.v 0)⟩) with
       | .which (.answered st rt) =>
         if st.length == 12 && st.all (fun e => e.2 == .underdetermined ⟨true, true, false⟩) && rt == .status then
           "12 statuses, each yes or no"
         else reprStr st
       | r => s!"{reprStr (match r with | .which o => some o | _ => none)}") "ask",
   caseLine "nine descriptions pairwise distinct over nine bearers, work allowance 1000000: refused at counted work by both searches"
     "refused: polar/relevance-closure resource (closure search (answer block or separated guard): counted work, 1000000), polar/reference resource (reference search: counted work, 1000000)"
     (polarKindD (askWith { AskPolicy.default with work := 1000000 } (.polar ⟨cliqueD 9 9, qRegionD⟩))) "askWith work := 1000000",
   caseLine "an input where the closure holds 104 states and the reference 62: under allowance 64 the reference fallback answers"
     "Cascade.Verdict.determined (Cascade.Ans.no) by polar/reference"
     (polarKindD (askWith { AskPolicy.default with states := 64 } (.polar ⟨fallbackD, ⟨.tt, .coref (.d 0) (.d 1)⟩⟩))) "askWith states := 64",
   caseLine "… the strict policy, without the fallback, refuses it"
     "refused: polar/relevance-closure resource (closure search (answer block or separated guard), 64)"
     (polarKindD (askWith { AskPolicy.strict with states := 64 } (.polar ⟨fallbackD, ⟨.tt, .coref (.d 0) (.d 1)⟩⟩))) "askWith strict, states := 64",
   caseLine "a flat organization of 3200 atomic blobs: validated and answered"
     s!"{ud} by polar/one-description" (polarKindD (ask (.polar ⟨wideD 3200, qRegionD⟩))) "ask",
   caseLine "… with two atomic blobs placing the same bearer: refused by validation, not answered"
     "refused by validation: Cascade.Answer.Decline.malformed"
     (polarKindD (ask (.polar ⟨{ wideD 3200 with org := { (wideD 3200).org with μ := fun x => if x.val = 0 then [] else if x.val = 2 then [0] else [x.val - 1] } }, qRegionD⟩))) "ask",
   caseLine "the same 3200-blob input checked once, then asked two questions: the replies of ask"
     s!"{ud} by polar/one-description; Cascade.Verdict.determined (Cascade.Ans.no) by polar/one-description"
     (match (wideD 3200).checked with
       | some C => s!"{polarKindD (C.askPolar AskPolicy.default qRegionD)}; {polarKindD (C.askPolar AskPolicy.default ⟨.tt, .constituent 3000 (.d 0)⟩)}"
       | none => "not checked") "CheckedInput.askPolar",
   caseLine "… the mutated organization has no checked input"
     "none" (match ({ wideD 3200 with org := { (wideD 3200).org with μ := fun x => if x.val = 0 then [] else if x.val = 2 then [0] else [x.val - 1] } } : Input).checked with
       | some _ => "some" | none => "none") "Input.checked",
   caseLine "… over the checked organization, a constraint naming blob 3300 is refused by the remaining checks"
     "none" (match (wideD 3200).org.checked with
       | some O => match O.input 4 (List.replicate 4 [none, some 0, some 1]) [] [] [.constituent 3300 (.d 0)] [] with
         | some _ => "some" | none => "none"
       | none => "organization not checked") "CheckedOrg.input",
   caseLine "the binary tree, 255 descriptions, listed breadth-first: answered"
     s!"{ud} by polar/relevance-closure" (polarKindD (ask (.polar ⟨treeBfsD 255, qRegionD⟩))) "ask",
   caseLine "… the same constraints in a shuffled order: the same answer"
     s!"{ud} by polar/relevance-closure" (polarKindD (ask (.polar ⟨treeShufD 255 7, qRegionD⟩))) "ask",
   caseLine "a 63-description tree listed breadth-first as the rest of the input, beside the question: answered"
     s!"{ud} by polar/relevance-closure" (polarKindD (ask (.polar ⟨treeRestD 63, qRegionD⟩))) "ask",
   caseLine "which over the fan with one coupling: every status, by the closure route"
     "12 statuses by which/status"
     (whichKindD (ask (.which ⟨{ Cascade.Answer.Examples.freeFan 12 12 with constraints := [neqD 0 1] }, .tt, .constituent 1 (.v 0)⟩))) "ask",
   caseLine "… under the strict policy: the same"
     "12 statuses by which/status"
     (whichKindD (askWith AskPolicy.strict (.which ⟨{ Cascade.Answer.Examples.freeFan 12 12 with constraints := [neqD 0 1] }, .tt, .constituent 1 (.v 0)⟩))) "askWith strict",
   caseLine "which over eight pairwise distinct descriptions, allowance 100: refused by the closure and the reference fallback"
     "refused: which/status resource (status search of description 0, 100), which/reference resource (status search of description 0, 100)"
     (whichKindD (askWith { AskPolicy.default with states := 100 } (.which ⟨cliqueD 8 8, .tt, .constituent 1 (.v 0)⟩))) "askWith states := 100",
   caseLine "a containment cycle: refused by validation (compiled acyclicity check)"
     "refused by validation: Cascade.Answer.Decline.malformed" (polarKindD (ask (.polar ⟨cyclicD, qRegionD⟩))) "ask"]

/-! ## Part E — questions over families of finite relational structures, through `Cascade.ask`

Coded forms of the cases of `Cascade.Language.Examples` (incidence; a ternary relation; correlation;
mixed polarity), with sorts and relation symbols numbered. -/

def relOut : Reply → String
  | .relational (.answered v r) => s!"answered {reprStr v} by {r.label}"
  | .relational (.refused (.invalid d)) => s!"refused by validation: {kindOf (reprStr d)}"
  | .relational (.refused (.allDeclined t)) => s!"refused: {t.map (fun p => p.1.label ++ " " ++ kindOf (reprStr p.2))}"
  | _ => "a reply in another setting"

namespace RelCases
open Cascade.Language

/-- Incidence, coded: sort `0` participants, sort `1` wholes; symbol `0` relates a participant
and a whole. -/
def incAr : ℕ → List ℕ := fun _ => [0, 1]
def incSorts : ℕ → Option ℕ := fun c => if c < 10 then some 0 else some 1
abbrev IS := Cascade.Answer.codedSig incAr

def incKnown (ts : List (List ℕ)) : Table IS := ⟨fun s => if s = 0 then [0, 1, 2] else [10, 11], fun c => some c, fun _ => ts⟩
def incOpen : List (ℕ × List ℕ) := [(0, [2, 10]), (0, [2, 11])]
def inc (p w : Term) : Formula IS := .rel 0 [p, w]
def overlap : Language.Question IS :=
  ⟨.tt, .ex 0 0 (.and (inc (.var 0) (.const 10)) (inc (.var 0) (.const 11)))⟩
def included : Language.Question IS :=
  ⟨.tt, .all 0 0 (.or (.not (inc (.var 0) (.const 10))) (inc (.var 0) (.const 11)))⟩
def exactlyOne : Formula IS :=
  .and (.or (inc (.const 2) (.const 10)) (inc (.const 2) (.const 11)))
    (.not (.and (inc (.const 2) (.const 10)) (inc (.const 2) (.const 11))))
def incAsk (V : IntervalSpec IS) (q : Language.Question IS) : Ask :=
  .relational ⟨incAr, incSorts, .interval V, q⟩
def base : IntervalSpec IS := ⟨incKnown [[0, 10], [1, 11]], incOpen, []⟩

/-- Ternary, coded: one sort, symbol `0` of arity three. -/
def terAr : ℕ → List ℕ := fun _ => [0, 0, 0]
abbrev TS := Cascade.Answer.codedSig terAr
def ter (ts : List (List ℕ)) : Table TS := ⟨fun _ => [0, 1], fun c => some c, fun _ => ts⟩
def terL : Language.Listed TS :=
  ⟨[ter [[0, 0, 0], [0, 1, 1], [1, 0, 1], [1, 1, 0]],
    ter [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]], []⟩
def terAsk (q : Language.Question TS) : Ask := .relational ⟨terAr, fun _ => some 0, .listed terL, q⟩

/-- Binary, coded: one sort, symbol `0` of arity two. -/
def binAr : ℕ → List ℕ := fun _ => [0, 0]
abbrev BS := Cascade.Answer.codedSig binAr
def bin (ts : List (List ℕ)) : Table BS := ⟨fun _ => [0, 1], fun c => some c, fun _ => ts⟩
def Rab : Formula BS := .rel 0 [.const 0, .const 1]
def Rba : Formula BS := .rel 0 [.const 1, .const 0]
def same : Language.Question BS := ⟨.tt, .or (.and Rab Rba) (.and (.not Rab) (.not Rba))⟩
def binAsk (F : Cascade.Answer.RelationalFamily binAr) (q : Language.Question BS) : Ask :=
  .relational ⟨binAr, fun _ => some 0, F, q⟩
def together : Cascade.Answer.RelationalFamily binAr := .listed ⟨[bin [[0, 1], [1, 0]], bin []], []⟩
def apart : Cascade.Answer.RelationalFamily binAr := .listed ⟨[bin [[0, 1]], bin [[1, 0]]], []⟩
def bothOpen : Cascade.Answer.RelationalFamily binAr := .interval ⟨bin [], [(0, [0, 1]), (0, [1, 0])], []⟩

end RelCases

open RelCases in
def relationalCases : List (String × Bool) :=
  [caseLine "incidence: do wholes 10 and 11 overlap? two open tuples (Incidence.overlap_extremal)"
     s!"answered {reprStr (Verdict.underdetermined ⟨true, true, false⟩)} by relational/extremal"
     (relOut (ask (incAsk base overlap))) "ask",
   caseLine "incidence: is every participant of 10 one of 11? mixed polarity (Incidence.included_refused_then_enumerated)"
     s!"answered {reprStr (Verdict.determined .no)} by relational/enumerated"
     (relOut (ask (incAsk base included))) "ask",
   caseLine "incidence: overlap under 'participant 2 is in exactly one whole' (Incidence.constrained_overlap)"
     s!"answered {reprStr (Verdict.determined .no)} by relational/enumerated"
     (relOut (ask (incAsk { base with constraints := [exactlyOne] } overlap))) "ask",
   caseLine "incidence: … each open tuple still possible under the constraint (Incidence.constrained_overlap)"
     s!"answered {reprStr (Verdict.underdetermined ⟨true, true, false⟩)} by relational/enumerated"
     (relOut (ask (incAsk { base with constraints := [exactlyOne] } ⟨.tt, inc (.const 2) (.const 10)⟩))) "ask",
   caseLine "incidence: both tuples supplied as known: overlap determined (Incidence.supply_variation)"
     s!"answered {reprStr (Verdict.determined .yes)} by relational/extremal"
     (relOut (ask (incAsk ⟨incKnown [[0, 10], [1, 11], [2, 10], [2, 11]], [], []⟩ overlap))) "ask",
   caseLine "incidence: both tuples removed from the open list: overlap determined false (Incidence.supply_variation)"
     s!"answered {reprStr (Verdict.determined .no)} by relational/extremal"
     (relOut (ask (incAsk ⟨incKnown [[0, 10], [1, 11]], [], []⟩ overlap))) "ask",
   caseLine "incidence: mixed polarity with an open-tuple allowance of 1: refused at the allowance (Incidence.over_allowance)"
     "refused: [relational/listed Cascade.Answer.Decline.outsideClass, relational/extremal Cascade.Answer.Decline.outsideClass, relational/implication Cascade.Answer.Decline.outsideClass, relational/enumerated Cascade.Answer.Decline.resource]"
     (relOut (askWith { AskPolicy.default with openTuples := 1 } (incAsk base included))) "askWith openTuples := 1",
   caseLine "incidence: a whole where a participant is expected: refused by validation (wellTyped)"
     "refused by validation: Cascade.Answer.Decline.malformed"
     (relOut (ask (incAsk base ⟨.tt, inc (.const 10) (.const 0)⟩))) "ask",
   caseLine "ternary: a pairwise projection is determined (Ternary.projections_do_not_determine)"
     s!"answered {reprStr (Verdict.determined .yes)} by relational/listed"
     (relOut (ask (terAsk ⟨.tt, .ex 0 0 (.rel 0 [.const 1, .const 1, .var 0])⟩))) "ask",
   caseLine "ternary: T(1,1,1) is open although every projection is determined (Ternary.projections_do_not_determine)"
     s!"answered {reprStr (Verdict.underdetermined ⟨true, true, false⟩)} by relational/listed"
     (relOut (ask (terAsk ⟨.tt, .rel 0 [.const 1, .const 1, .const 1]⟩))) "ask",
   caseLine "correlation: R(a,b) ↔ R(b,a) when the tuples go together (Correlation.atomic_fields_equal_joint_differs)"
     s!"answered {reprStr (Verdict.determined .yes)} by relational/listed"
     (relOut (ask (binAsk together same))) "ask",
   caseLine "correlation: … when exactly one holds (Correlation.atomic_fields_equal_joint_differs)"
     s!"answered {reprStr (Verdict.determined .no)} by relational/listed"
     (relOut (ask (binAsk apart same))) "ask",
   caseLine "correlation: R(a,b) has the same field in both families (Correlation.atomic_fields_equal_joint_differs)"
     s!"answered {reprStr (Verdict.underdetermined ⟨true, true, false⟩)} by relational/listed"
     (relOut (ask (binAsk apart ⟨.tt, Rab⟩))) "ask",
   caseLine "mixed polarity: R(a) ↔ R(b) with both tuples open: extremal declines, enumeration answers (MixedPolarity.mixed_polarity_counterexample)"
     s!"answered {reprStr (Verdict.underdetermined ⟨true, true, false⟩)} by relational/enumerated"
     (relOut (ask (binAsk bothOpen same))) "ask"]


/-! ## Part F — the settings of Book I added beside the presentation, joint and relational ones

Each case is asked through `Cascade.ask` (or `Cascade.askWith` with the policy named) and compared, as
a whole reply — answer with its route, or refusal with every route and its full reason — with the reply
the cited theorem establishes.  Five groups: the relational setting's implication route
(`Cascade.Language.Examples.Implication`, coded: `R` is symbol `0`, `S` is symbol `1`); leaf claims
(`Form.LeafClaimCases`); route questions through a split (`Form.Pres.Open.LocalCases`,
`Form.Pres.Open.Unresolved`); reference questions over declared suppliers
(`Cascade.Examples.Supplied`); questions about one node of a tree family (`Cascade.TreeFamily`). -/

/-- A whole reply, compared as printed. -/
def replyCase {ι α : Type} [Repr ι] [Repr α] (lbl : String) (expected : Out ι α) (computed : Option (Out ι α))
    (via : String := "ask") : String × Bool :=
  caseLine lbl (reprStr expected) (match computed with | some o => reprStr o | none => "a reply in another setting") via

def relationalOut : Reply → Option (Out RelationalRoute Verdict) | .relational o => some o | _ => none
def leafClaimOut : Reply → Option (Out LeafClaimRoute Verdict) | .leafClaim o => some o | _ => none
def splitOut : Reply → Option (Out SplitRoute Verdict) | .split o => some o | _ => none
def suppliedOut : Reply → Option (Out SuppliedRoute Verdict) | .supplied o => some o | _ => none
def treeOut : Reply → Option (Out TreeRoute (Cascade.Listed.Verdict ℕ)) | .tree o => some o | _ => none

namespace ImpCases
open Cascade.Language

def ar : ℕ → List ℕ := fun _ => [0]
abbrev US := Cascade.Answer.codedSig ar
def R (c : ℕ) : Formula US := .rel 0 [.const c]
def S (c : ℕ) : Formula US := .rel 1 [.const c]
def imp (a b : Formula US) : Formula US := .or (.not a) b
/-- One sort with elements `0, 1, 2`, each named by its number. -/
def input (known : ℕ → List (List ℕ)) (opn : List (ℕ × List ℕ)) (cs : List (Formula US))
    (q : Language.Question US) : Ask :=
  .relational ⟨ar, fun c => if c ≤ 2 then some 0 else none,
    .interval ⟨⟨fun _ => [0, 1, 2], fun c => if c ≤ 2 then some c else none, known⟩, opn, cs⟩, q⟩
def none' : ℕ → List (List ℕ) := fun _ => []
def same : Language.Question US := ⟨.tt, .or (.and (R 0) (R 1)) (.and (.not (R 0)) (.not (R 1)))⟩

end ImpCases

open ImpCases in
def implicationCases : List (String × Bool) :=
  let cls : Decline := .outsideClass "class test failed"
  [replyCase "implication: R(0) ↔ R(1), R(1) → S(2), S(2) impossible: R(0)? (Implication.Excluded.carries_exclusion)"
     (.answered (.determined .no) .implication)
     (relationalOut (ask (input none' [(0, [0]), (0, [1])] [imp (R 0) (R 1), imp (R 1) (R 0), imp (R 1) (S 2)] ⟨.tt, R 0⟩))),
   replyCase "implication: S(2) known, S(2) → R(1), R(0) ↔ R(1): R(0)? (Implication.Forced.carries_fact)"
     (.answered (.determined .yes) .implication)
     (relationalOut (ask (input (fun r => if r = 1 then [[2]] else []) [(0, [0]), (0, [1])]
       [imp (S 2) (R 1), imp (R 1) (R 0), imp (R 0) (R 1)] ⟨.tt, R 0⟩))),
   replyCase "implication: R(0) known, R(0) → R(1), R(1) impossible: no admissible situation (Implication.Guard.no_admissible)"
     (.answered .noAdmissible .implication)
     (relationalOut (ask (input (fun r => if r = 0 then [[0]] else []) [] [imp (R 0) (R 1)] ⟨.tt, .tt⟩))),
   replyCase "implication: given ¬R(0), S(1)? under R(0) → S(1): one-sided class (Implication.OneSided.answered)"
     (.answered (.underdetermined ⟨true, true, true⟩) .implication)
     (relationalOut (ask (input none' [(0, [0]), (1, [1])] [imp (R 0) (S 1)] ⟨.not (R 0), S 1⟩))),
   replyCase "implication: R(0) ↔ R(1)? under R(0) ↔ R(1): crossing, enumeration answers (Implication.Invisible.mixed_sees)"
     (.answered (.determined .yes) .enumerated)
     (relationalOut (ask (input none' [(0, [0]), (0, [1])] [imp (R 0) (R 1), imp (R 1) (R 0)] same))),
   replyCase "implication: R(0) ∧ ¬S(1)? under R(0) → S(1): crossing, enumeration answers (Implication.Crossing.refused_rightly)"
     (.answered (.determined .no) .enumerated)
     (relationalOut (ask (input none' [(0, [0]), (1, [1])] [imp (R 0) (S 1)] ⟨.tt, .and (R 0) (.not (S 1))⟩))),
   replyCase "implication: … under an open-tuple allowance of one: refused, every route with its reason (relationalImplication_declines_iff)"
     (.refused (.allDeclined [(.listed, cls), (.extremal, cls), (.implication, cls), (.enumerated, .resource "open tuples" 1)]))
     (relationalOut (askWith { AskPolicy.default with openTuples := 1 }
       (input none' [(0, [0]), (1, [1])] [imp (R 0) (S 1)] ⟨.tt, .and (R 0) (.not (S 1))⟩))) "askWith openTuples := 1",
   replyCase "implication: without constraints the extremal route answers first (extremal_within_implication)"
     (.answered (.underdetermined ⟨true, true, false⟩) .extremal)
     (relationalOut (ask (input none' [(0, [0]), (0, [1])] [] ⟨.tt, R 0⟩))),
   replyCase "implication: a constant of no sort: refused by validation (wellTyped)"
     (.refused (.invalid (.malformed "a question or constraint formula is not well typed")))
     (relationalOut (ask (input none' [(0, [0])] [imp (R 0) (R 1)] ⟨.tt, R 7⟩)))]

open Form.LeafClaim Form.LeafClaimCases in
def leafClaimCases : List (String × Bool) :=
  let std (P : Form.Pres) (φ : Claim) : Ask := .leafClaim ⟨P, φ.holderNames, φ⟩
  [replyCase "leaf: some leaf of the run reaches the drain and the furnace (Supply.shared_verdict)"
     (.answered (.underdetermined ⟨true, true, false⟩) .extremal) (leafClaimOut (ask (std Supply.P Supply.shared))),
   replyCase "leaf: some leaf reaches the drain and some leaf the furnace (Supply.independent_verdict)"
     (.answered (.determined .yes) .extremal) (leafClaimOut (ask (std Supply.P Supply.independent))),
   replyCase "leaf: a leaf of the whole is forced to reach the drain (Forced.leaf_forced)"
     (.answered (.determined .yes) .extremal) (leafClaimOut (ask (std Forced.P (Forced.reaches 1)))),
   replyCase "leaf: … which part it lies in stays open (Forced.identity_open)"
     (.answered (.underdetermined ⟨true, true, false⟩) .extremal) (leafClaimOut (ask (std Forced.P Forced.reachesWithin))),
   replyCase "leaf: every leaf of an unsettled holder reaches the drain: yes, no or inapplicable (Idle.std_verdict)"
     (.answered (.underdetermined ⟨true, true, true⟩) .extremal) (leafClaimOut (ask (std Idle.P Idle.allReach))),
   replyCase "leaf: … asked without presupposition: yes or no (Idle.bare_verdict)"
     (.answered (.underdetermined ⟨true, true, false⟩) .extremal) (leafClaimOut (ask (.leafClaim ⟨Idle.P, [], Idle.allReach⟩))),
   replyCase "leaf: every leaf of the whole reaches the drain: decided by a restricted top (Absent.verdict)"
     (.answered (.underdetermined ⟨true, true, false⟩) .extremal) (leafClaimOut (ask (std Absent.P Absent.allReach))),
   replyCase "leaf: an unresolved presentation, decided by its resolved alternatives (Mislead.bottom_misleads)"
     (.answered (.determined .yes) .extremal) (leafClaimOut (ask (std Mislead.P Mislead.partReaches))),
   replyCase "leaf: a negated claim: refused as unsupported, the named gap leaf-body (Mislead.negation_refused)"
     (.refused (.allDeclined [(.extremal, .unsupported
       "the body is neither positive existential nor a universal claim over a positive existential matrix")]))
     (leafClaimOut (ask (std Mislead.P (.not Mislead.partReaches)))),
   replyCase "leaf: a presentation with no completion: no admissible situation (LocalCases.Incompatible.no_admissible)"
     (.answered .noAdmissible .extremal)
     (leafClaimOut (ask (.leafClaim ⟨Form.Pres.Open.LocalCases.Incompatible.R, [], .reach (.names [1]) (.names [3]) 6⟩))),
   replyCase "leaf: a declaration mentions an undeclared referent: refused by validation"
     (.refused (.invalid (.malformed Form.Pres.msgMalformed)))
     (leafClaimOut (ask (std { Supply.P with parent := [(1, 9)] } Supply.shared))),
   replyCase "leaf: a presupposed holder that is not declared: refused by validation"
     (.refused (.invalid (.outOfScope "a presupposed holder, quantified holder or route endpoint is not a declared referent")))
     (leafClaimOut (ask (.leafClaim ⟨Supply.P, [9], Supply.shared⟩))),
   replyCase "leaf: an unbound leaf variable: refused by validation"
     (.refused (.invalid (.outOfScope "a leaf variable is unbound")))
     (leafClaimOut (ask (.leafClaim ⟨Supply.P, [], .reach (.var 0) (.names [2]) 1⟩)))]

open Form.Pres.Open Form.Pres.Open.LocalCases in
def splitCases : List (String × Bool) :=
  let sp (R : Form.Pres) (σ : Split) (S T : List Nat) (ℓ : Nat) : Ask := .split ⟨R, σ, S, T, ℓ⟩
  [replyCase "split: two excursions, both known: yes, inside the split (Sequence.both_known)"
     (.answered (.determined .yes) .inside) (splitOut (ask (sp Sequence.RK Sequence.σ [1] [3] 6))),
   replyCase "split: one excursion allowed: no (Sequence.one_allowed)"
     (.answered (.determined .no) .inside) (splitOut (ask (sp Alternatives.RA Sequence.σ [1] [3] 6))),
   replyCase "split: both allowed: yes or no (Sequence.both_allowed)"
     (.answered (.underdetermined ⟨true, true, false⟩) .inside) (splitOut (ask (sp Alternatives.RAB Sequence.σ [1] [3] 6))),
   replyCase "split: an inside endpoint of unsettled existence: the inside route declines it, the whole answers the presupposition-free reading (UnsettledEndpoint.local_declines, exact_eq)"
     (.answered (.underdetermined ⟨true, true, false⟩) .whole)
     (splitOut (ask (sp UnsettledEndpoint.R UnsettledEndpoint.σ [1] [5] 2))),
   replyCase "split: a remote inconsistency: no admissible situation (Remote.no_admissible)"
     (.answered .noAdmissible .inside) (splitOut (ask (sp Remote.R Remote.σ [1] [3] 6))),
   replyCase "split: an unresolved presentation where yes is possible: the inside route declines, the whole answers (Unresolved.determined_yes_or)"
     (.answered (.determined .yes) .whole) (splitOut (ask (sp Unresolved.R ⟨[1, 2, 3], [4, 5, 6]⟩ [1] [2, 3] 4))),
   caseLine "split: … the inside route's own decline on it (askLocal_answers needs a resolved presentation)"
     (reprStr (RouteOut.decline (.unsupported Form.Pres.msgUnresolved) : RouteOut Verdict))
     (reprStr (splitInsideExec ⟨Unresolved.R, ⟨[1, 2, 3], [4, 5, 6]⟩, [1], [2, 3], 4⟩))
     "procedure Cascade.Answer.splitInsideExec (the procedure of split/inside)",
   replyCase "split: an endpoint outside the split: outside the inside class, the whole answers (Reentry.global_eq)"
     (.answered (.underdetermined ⟨true, true, false⟩) .whole) (splitOut (ask (sp Reentry.R ⟨[1], [3]⟩ [1] [4] 4))),
   caseLine "split: … the inside route's class test fails on it"
     "false" (toString (splitInsideCls ⟨Reentry.R, ⟨[1], [3]⟩, [1], [4], 4⟩))
     "procedure Cascade.Answer.splitInsideCls (the class test of split/inside)",
   replyCase "split: an ill-declared presentation: refused by validation"
     (.refused (.invalid (.malformed Form.Pres.msgMalformed)))
     (splitOut (ask (sp { Sequence.RK with parent := [(1, 99)] } Sequence.σ [1] [3] 6))),
   replyCase "split: an undeclared endpoint: refused by validation"
     (.refused (.invalid (.outOfScope Split.msgUndeclared))) (splitOut (ask (sp Remote.R Remote.σ [1] [99] 6)))]

open Cascade.Examples.Supplied in
def suppliedCases : List (String × Bool) :=
  let sa (I : Reference.InputA) (F : Reference.SupplierFamily) (q : Question) : Ask := .supplied ⟨I, F, q⟩
  [replyCase "supplied: an incidence table leaves the room open (room_run)"
     (.answered (.underdetermined ⟨true, true, false⟩) .evaluator) (suppliedOut (ask (sa Iroom (.fixed Troom) qRoom))),
   replyCase "supplied: a listed family of two suppliers: the extended question is open (varying_run)"
     (.answered (.underdetermined ⟨true, true, false⟩) .evaluator) (suppliedOut (ask (sa Ione Fpair qExt))),
   replyCase "supplied: … under the extending table alone it is determined (extended_run)"
     (.answered (.determined .yes) .evaluator) (suppliedOut (ask (sa Ione (.fixed Text) qExt))),
   replyCase "supplied: an interval, two relevant open entries, allowance 2 (interval_run)"
     (.answered (.underdetermined ⟨true, true, false⟩) .evaluator)
     (suppliedOut (askWith { AskPolicy.default with openEntries := 2 } (sa Ione (.interval Vmix) qMix))) "askWith openEntries := 2",
   replyCase "supplied: … allowance 1: refused at the allowance (interval_run)"
     (.refused (.allDeclined [(.evaluator, .resource "relevant open entries" 1)]))
     (suppliedOut (askWith { AskPolicy.default with openEntries := 1 } (sa Ione (.interval Vmix) qMix))) "askWith openEntries := 1",
   replyCase "supplied: an empty listed family: no admissible situation (refusals)"
     (.answered .noAdmissible .evaluator) (suppliedOut (ask (sa Ione (.listed 2 []) qExt))),
   replyCase "supplied: an inconsistent constraint: no admissible situation (refusals)"
     (.answered .noAdmissible .evaluator) (suppliedOut (ask (sa Inone (.fixed Told) qExt))),
   caseLine "supplied: a table about an undeclared whole: refused as malformed (refusals)"
     "malformed" (match suppliedOut (ask (sa Ione (.fixed Tbad) qExt)) with
       | some (.refused (.invalid d)) => kindOf (reprStr d) |>.replace "Cascade.Answer.Decline." "" | o => reprStr o) "ask",
   caseLine "supplied: an interval with an entry known but not possible: refused as malformed (refusals)"
     "malformed" (match suppliedOut (ask (sa Ione (.interval Vcontra) qExt)) with
       | some (.refused (.invalid d)) => kindOf (reprStr d) |>.replace "Cascade.Answer.Decline." "" | o => reprStr o) "ask",
   caseLine "supplied: members declaring other wholes: refused as malformed (refusals)"
     "malformed" (match suppliedOut (ask (sa Ione Fmismatch qExt)) with
       | some (.refused (.invalid d)) => kindOf (reprStr d) |>.replace "Cascade.Answer.Decline." "" | o => reprStr o) "ask",
   replyCase "supplied: a law that is not supplied: a missing meaning (refusals)"
     (.refused (.invalid (.missingMeaning "the question calls a law that is not supplied, or with another arity")))
     (suppliedOut (ask (sa Ione (.fixed Told) qLaw))),
   replyCase "supplied: an undeclared whole: out of scope (refusals)"
     (.refused (.invalid (.outOfScope "the question mentions an undeclared description or whole, or an unbound variable")))
     (suppliedOut (ask (sa Ione (.fixed Told) qFar)))]

open Cascade.TreeFamily in
def treeCases : List (String × Bool) :=
  let nq (T : Cascade.TreeFamily.Tree ℕ) (p : List ℕ) : Ask := .tree ⟨T, p, id⟩
  [replyCase "tree: a leaf of the shared witness is open over {0, 1, 2} (Witness.correlated)"
     (.answered (.underdetermined [0, 1, 2]) .localField) (treeOut (ask (nq Witness.tree [0]))),
   replyCase "tree: … evidence at the witness determines it (Witness.correlated)"
     (.answered (.determined 2) .localField) (treeOut (ask (nq (Witness.tree.update [] (fun _ => [2])) [1]))),
   replyCase "tree: a leaf of a star of six leaves (Star.large_family_small_messages)"
     (.answered (.underdetermined [0, 1]) .localField) (treeOut (ask (nq (Star.tree 6) [2]))),
   replyCase "tree: … evidence at the root determines every leaf (Star.evidence_at_root)"
     (.answered (.determined 0) .localField) (treeOut (ask (nq ((Star.tree 6).update [] (fun _ => [0])) [3]))),
   replyCase "tree: nonempty local values, no admissible assignment: no admissible situation (Witness.empty_detected)"
     (.answered .noAdmissible .localField) (treeOut (ask (nq ⟨[0], .cons Witness.same [1] .nil .nil⟩ []))),
   replyCase "tree: a path that names no node: refused by validation (treeLocalField_declines_iff)"
     (.refused (.invalid (.malformed "the path names no node of the tree"))) (treeOut (ask (nq Witness.tree [5])))]

/-! ## Part G — one inference over varying interpretations that uses organization

The landing of an occurrence over a declared family of suppliers whose members are, at the question's
keys, cell organizations of two overlapping classifications (`Cascade.Examples.SuppliedLanding`):
asked through `Cascade.ask` in the setting of supplied structural relations, with every premise
deleted in turn, the readings the inference is discriminated from (union, intersection, the
perspectives apart, the combination fact and its union), and the same question through the higraph
settings — listed organizations, one organization, and the product presentation refused. -/

open Cascade.Examples.SuppliedLanding in
/-- The landing over a declared family of cell-organization suppliers
(`Cascade.Examples.SuppliedLanding`): the inference, each premise deleted, the readings it is
discriminated from, and the same question through the higraph settings. -/
def landingCases : List (String × Bool) :=
  let sa (P : Premises) : Ask := .supplied (landingAsk P)
  let fixedAsk (T : Reference.AtomTable) : Ask := .supplied ⟨input .full, .fixed T, qLand⟩
  let opn : Out SuppliedRoute Verdict := .answered (.underdetermined ⟨true, true, false⟩) .evaluator
  let names := ["licensing", "identification", "A's record", "A's assembly", "p₃ outside supply",
    "the interior law", "B's record", "B's assembly", "p₁ not body"]
  [replyCase "landing: over the interval of cell-organization suppliers, lands on p₂ (landing_determined)"
     (.answered (.determined .yes) .evaluator) (suppliedOut (ask (sa .full)))] ++
  ((List.finRange 9).map fun i =>
    replyCase s!"landing: {names.getD i.val ""} deleted: open (drop_each {i.val})" opn
      (suppliedOut (ask (sa (Premises.full.drop i))))) ++
  [replyCase "landing: allowance 6 on open entries, seven relevant: refused at the allowance (landing_relevantOpen)"
     (.refused (.allDeclined [(.evaluator, .resource "relevant open entries" 6)]))
     (suppliedOut (askWith { AskPolicy.default with openEntries := 6 } (sa .full))) "askWith openEntries := 6",
   replyCase "landing: the union of the members, one table: the same (union_agrees)"
     (.answered (.determined .yes) .evaluator) (suppliedOut (ask (fixedAsk (upper .full)))),
   replyCase "landing: … with licensing deleted, the union is open as the family is (union_agrees)" opn
     (suppliedOut (ask (.supplied ⟨input (Premises.full.drop 0), .fixed (upper (Premises.full.drop 0)), qLand⟩))),
   replyCase "landing: the intersection of the members: no admissible situation (intersection_differs)"
     (.answered .noAdmissible .evaluator) (suppliedOut (ask (fixedAsk lower))),
   replyCase "landing: perspective A apart: open (perspectives_apart)" opn (suppliedOut (ask (sa sideA))),
   replyCase "landing: perspective B apart, B's landing: open (perspectives_apart)" opn
     (suppliedOut (ask (.supplied ⟨input sideB, family sideB, qLand1⟩))),
   replyCase "landing: the combination fact in place of the three laws, 432 tables: lands on p₂ (combListed_landing)"
     (.answered (.determined .yes) .evaluator) (suppliedOut (ask (.supplied ⟨input .full, combListed, qLand⟩))),
   replyCase "landing: … the union of that family: open (combination_union_differs)" opn
     (suppliedOut (ask (fixedAsk combUpper))),
   replyCase "landing: the 128 listed cell organizations, higraph setting: lands on p₂ (orgs_landing)"
     (.answered (.determined .yes) .listed) (orgsReply (ask (.orgs (orgsAsk .full)))),
   polarCase "landing: the base cell organization, polar setting (polar_landing)"
     (.verdict (.determined .yes)) (inputOrg .full baseOrg) qLand,
   caseLine "landing: perspectives as orthogonal components: refused as malformed (product_refused)"
     "malformed" (refusalKind (ask (.polar ⟨inputOrg .full (spec [0, 1] [1, 2]).prodOrg, qLand⟩))) "ask"]

#eval do
  let partA := coreCases ++ formCases ++ openCases ++ familyCases ++ edgeCases ++ routeCases
  let partB := answerCases ++ entryCases ++ closureCases ++ requestCases ++ standinCases ++
    jointSlotCases ++ candidateCases
  let partC := presentationCases ++ executionCases
  let partD := supplyCases
  IO.println "== Part A: inference, open presentations, families, organizations, admitted requests"
  for p in partA do IO.println p.1
  IO.println "== Part B: the answering layer"
  for p in partB do IO.println p.1
  IO.println "== Part C: equivalent constraint lists; execution"
  for p in partC do IO.println p.1
  IO.println "== Part D: the supply a joint question needs; diagnostics; boundaries"
  for p in partD do IO.println p.1
  let okA := (partA.filter (fun p : String × Bool => p.2)).length
  let okB := (partB.filter (fun p : String × Bool => p.2)).length
  let okC := (partC.filter (fun p : String × Bool => p.2)).length
  let okD := (partD.filter (fun p : String × Bool => p.2)).length
  IO.println "== Part E: families of finite relational structures"
  for p in relationalCases do IO.println p.1
  let okE := (relationalCases.filter (fun p : String × Bool => p.2)).length
  let partF := implicationCases ++ leafClaimCases ++ splitCases ++ suppliedCases ++ treeCases
  IO.println "== Part F: the implication route; leaf claims; route questions through a split; supplied structural relations; tree families"
  for p in partF do IO.println p.1
  let okF := (partF.filter (fun p : String × Bool => p.2)).length
  IO.println "== Part G: one inference over varying cell-organization suppliers"
  for p in landingCases do IO.println p.1
  let okG := (landingCases.filter (fun p : String × Bool => p.2)).length
  IO.println s!"PART A: {okA}/{partA.length}; PART B: {okB}/{partB.length}; PART C: {okC}/{partC.length}; PART D: {okD}/{partD.length}; PART E: {okE}/{relationalCases.length}; PART F: {okF}/{partF.length}; PART G: {okG}/{landingCases.length}"
  IO.println s!"CASE BANK: {okA + okB + okC + okD + okE + okF + okG}/{partA.length + partB.length + partC.length + partD.length + relationalCases.length + partF.length + landingCases.length} executed outcomes equal the expected ones"
