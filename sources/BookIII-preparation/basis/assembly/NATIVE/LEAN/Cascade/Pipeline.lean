import Cascade.Frontier
import Cascade.Chain
import Std.Data.HashMap

/-!
# Cascade.Pipeline — the reference evaluator and the end-to-end theorem

`Cascade.Reference.run I Q budget : Outcome` is the **reference evaluator**: the executable form
of the declarative answer `Cascade.semanticAnswer`, proved equal to it.  It is the standard
against which every question-directed route is checked, the procedure behind the explicit,
budgeted reference fallback of `Cascade.ask`, and a diagnostic; it is not the way an ordinary
question is asked (that is `Cascade.ask`).  Its stages:

1. **validate** — `Input.checkWF` (organisation acyclic + printed σ⁺ disjointness + atomic
   disjointness; candidate table length; report descriptions declared).  Failure →
   `unsupported (malformed …)`.
2. **dispatch** — `Query.which` → `unsupported (unsupportedQuestion …)`.
3. **ground** — reference-domain, existence, constraint, report-policy and answer constraints
   (`Input.problemWith`); Harel atoms become bearer sets (`Cascade.compile`).
4. **order** — a hash-based variable ordering, *checked* (`fastOK`); if the check fails, a
   proved fallback ordering is used instead.
5. **solve** — the frontier program (`Cascade.Frontier.Problem.run`), with an optional state
   budget → `exhausted`.  A budget `some b` stops the search after the first variable step whose
   frontier holds more than `b` distinct states; it bounds nothing else — not validation,
   grounding or ordering, not the work of the step that crosses it, and not machine time.
6. **answer** — read the possible output values and classify them (`Verdict.ofPoss`).

**End-to-end theorems** (`Reference.run_sound`, `Reference.run_complete`,
`Reference.run_eq_semanticAnswer`):

* every `verdict v` returned (with any budget) equals `semanticAnswer I q`;
* without a budget, every well-formed input and polar question yields
  `verdict (semanticAnswer I q)`.

Neither `checkWF` nor the polar-question restriction mentions answers or the procedure.
-/

namespace Cascade
open G Frontier Frontier.Problem

namespace Input
variable (I : Input)

/-- `attr a` of bearer `b` has value `v`. -/
def valIs (a b : Nat) (v : Bool) : G := if v then .bit (.val a b) else mkNot (.bit (.val a b))

/-- Existence of referents: `ref d = b+1 → ex b`. -/
def existG (d b : Nat) : G := mkOr (mkNot (refTest I d b)) (.bit (.ex b))

def existList : List G :=
  (List.range I.nDesc).flatMap (fun d => (I.bearers d).map (I.existG d))

/-- A report under its source's explicit policy. -/
def reportG (r : Report) : G :=
  match I.policyOf r.source with
  | .record => .tt
  | .ifDenotes => andList ((I.bearers r.desc).map (fun b =>
      mkOr (mkNot (refTest I r.desc b)) (valIs r.attr b r.claim)))
  | .strict => orList ((I.bearers r.desc).map (fun b =>
      mkAnd (refTest I r.desc b) (valIs r.attr b r.claim)))

/-- The answer constraint: `ans` is the code of the answer in this assignment. -/
def ansG (P B : G) : G :=
  .or (.and (.inSet .ans [0]) (mkAnd P B))
    (.or (.and (.inSet .ans [1]) (mkAnd P (mkNot B))) (.and (.inSet .ans [2]) (mkNot P)))

def constraintsG (q : Question) : List G :=
  ansG (compile I I.laws [] q.presup) (compile I I.laws [] q.body) ::
    (I.existList ++ I.constraints.map (compile I I.laws []) ++ I.reports.map I.reportG)

def gdom : GV → List Nat
  | .ref d => I.refDom d
  | .ex _ => [0, 1]
  | .val _ _ => [0, 1]
  | .ans => [0, 1, 2]
  | .aux _ => [0, 1]

def refVars : List GV := (List.range I.nDesc).map GV.ref

/-- All variables, in the preferred order (answer, question, constraints, references). -/
def allVars (q : Question) : List GV :=
  .ans :: ((I.constraintsG q).flatMap G.vars ++ I.refVars)

def problemWith (q : Question) (vs : List GV) : Problem :=
  { vars := vs, dom := I.gdom, cs := I.constraintsG q, out := fun u => u == .ans }

/-- Term is a declared description literal or a variable bound within depth `dep`. -/
def tmOK (dep : Nat) : Tm → Bool
  | .d i => decide (i < I.nDesc)
  | .v k => decide (k < dep)

/-- Purely syntactic scope check of a formula: closed terms (variables bound within `dep`),
declared descriptions, in-range blob names, law calls only to laws `< nL` with matching arity. -/
def fmlOK (nL : Nat) : Nat → Fml → Bool
  | _, .tt => true
  | _, .ff => true
  | dep, .not p => fmlOK nL dep p
  | dep, .and p q => fmlOK nL dep p && fmlOK nL dep q
  | dep, .or p q => fmlOK nL dep p && fmlOK nL dep q
  | dep, .denotes t => I.tmOK dep t
  | _, .exists_ _ => true
  | dep, .refIs t _ => I.tmOK dep t
  | dep, .coref t u => I.tmOK dep t && I.tmOK dep u
  | dep, .attrIs _ t _ => I.tmOK dep t
  | dep, .constituent X t => decide (X < I.org.n) && I.tmOK dep t
  | dep, .member X t => decide (X < I.org.n) && I.tmOK dep t
  | dep, .inComponent X _ t => decide (X < I.org.n) && I.tmOK dep t
  | dep, .reaches t Y _ => decide (Y < I.org.n) && I.tmOK dep t
  | dep, .law i args => decide (i < nL) && args.all (I.tmOK dep) &&
      (match I.laws[i]? with | some lw => args.length == lw.arity | none => false)
  | dep, .allQ κ p => fmlOK nL (dep + 1) κ && fmlOK nL (dep + 1) p
  | dep, .someQ κ p => fmlOK nL (dep + 1) κ && fmlOK nL (dep + 1) p

/-- Well-formedness (executable).  It concerns the input only: organisation, candidate table,
report descriptions, and the scope of every constraint and law body (law `i` may call only laws
`< i`, its body may use only its own `arity` parameters). -/
def checkWF : Bool :=
  I.org.wellFormed && I.cands.length == I.nDesc && I.reports.all (fun r => r.desc < I.nDesc) &&
    I.constraints.all (I.fmlOK I.laws.length 0) &&
    (List.range I.laws.length).all (fun i => match I.laws[i]? with
      | some lw => I.fmlOK i lw.arity lw.body
      | none => true)

/-- **Supported** (executable, purely syntactic): the question's presupposition and body pass
the scope check.  It does not mention answers or the procedure. -/
def checkQ (q : Question) : Bool :=
  I.fmlOK I.laws.length 0 q.presup && I.fmlOK I.laws.length 0 q.body

/-! ### Accumulator-chain form of qualified quantifier questions (see `Cascade.Chain`) -/

/-- Neutral element of the chain operation (`ff` for ∃, `tt` for ∀). -/
def isUnit (o : Bool) : G → Bool
  | .ff => o
  | .tt => !o
  | _ => false

/-- The per-description parts of a top-level qualified quantifier body. -/
def bodyParts (q : Question) : Option (Bool × List G) :=
  match q.body with
  | .someQ κ p => some (true, (List.range I.nDesc).map (fun x =>
      mkAnd (compile I I.laws [x] κ) (compile I I.laws [x] p)))
  | .allQ κ p => some (false, (List.range I.nDesc).map (fun x =>
      mkOr (mkNot (compile I I.laws [x] κ)) (compile I I.laws [x] p)))
  | _ => none

/-- Parts after dropping neutral elements (descriptions whose qualification cannot hold). -/
def chainParts (q : Question) : Option (Bool × List G) :=
  match I.bodyParts q with
  | some (o, gs) =>
    let gs' := gs.filter (fun g => !isUnit o g)
    if gs'.isEmpty then none else some (o, gs')
  | none => none

def restG : List G :=
  I.existList ++ I.constraints.map (compile I I.laws []) ++ I.reports.map I.reportG

/-- The constraints actually solved. -/
def constraintsG2 (q : Question) : List G :=
  match I.chainParts q with
  | none => I.constraintsG q
  | some (o, gs) => ansG (compile I I.laws [] q.presup) (.bit (.aux (gs.length - 1))) ::
      (Chain.chain o 0 (Chain.unitG o) gs ++ I.restG)

def allVars2 (q : Question) : List GV :=
  .ans :: ((I.constraintsG2 q).flatMap G.vars ++ (I.constraintsG q).flatMap G.vars ++ I.refVars)

def problemWith2 (q : Question) (vs : List GV) : Problem :=
  { vars := vs, dom := I.gdom, cs := I.constraintsG2 q, out := fun u => u == .ans }

end Input

/-! ## Variable ordering: fast (hash-based, checked) or fallback (proved) -/

/-- Locality keys of a ground constraint (heuristics): its largest / smallest referenced
description.  Keying by the largest schedules a coupling constraint with the *later* subsystem it
couples (a hub then adds one frontier variable, not all its spokes); keying by the smallest is
sometimes narrower on densely shared local problems.  Correctness never depends on the key. -/
def refKeyMax (c : G) : Nat :=
  c.vars.foldl (fun m u => match u with | .ref d => max m d | _ => m) 0

def refKeyMin (c : G) : Nat :=
  c.vars.foldl (fun m u => match u with | .ref d => min m d | _ => m) (2 ^ 62)

/-- A *preferred* variable order (a heuristic; correctness is proved for every ordering):
the output, the question's variables, then the remaining constraints' variables with the
constraints sorted by the locality key, then all reference variables. -/
def orderedVarsBy (key : G → Nat) (I : Input) (q : Question) : List GV :=
  match I.constraintsG2 q with
  | [] => .ans :: I.refVars
  | a :: rest =>
    let keyed := (rest.map (fun c => (key c, c))).mergeSort (fun x y => x.1 ≤ y.1)
    .ans :: (a.vars ++ keyed.flatMap (fun p => p.2.vars) ++ I.refVars)

def orderedVars (I : Input) (q : Question) : List GV := orderedVarsBy refKeyMax I q

/-- First-occurrence de-duplication with a hash set. -/
def nubFast (l : List GV) : List GV :=
  (l.foldl (fun (acc : Std.HashMap GV Unit × Array GV) u =>
    if acc.1.contains u then acc else (acc.1.insert u (), acc.2.push u)) ({}, #[])).2.toList

def posMap (vs : List GV) : Std.HashMap GV Nat :=
  (vs.foldl (fun (acc : Std.HashMap GV Nat × Nat) u => (acc.1.insert u acc.2, acc.2 + 1))
    ({}, 0)).1

def lastMap (cm : List (G × Nat)) : Std.HashMap GV Nat :=
  cm.foldl (fun m p => p.1.vars.foldl (fun m u => m.insert u (max (m.getD u 0) p.2)) m) {}

/-- Width estimate of an ordering (heuristic, unverified, never trusted for correctness): the
largest frontier length over the frontier sequence, simulated without states. -/
def estWidth (I : Input) (q : Question) (vs : List GV) : Nat :=
  let pb := I.problemWith2 q vs
  let pmap := posMap vs
  let pos : GV → Nat := fun u => pmap.getD u 0
  let lmap := lastMap (pb.annotate pos)
  let last : GV → Nat := fun u => lmap.getD u 0
  (vs.foldl (fun (acc : List GV × Nat × Nat) v =>
    let F' := (acc.1 ++ [v]).filter (fun u => pb.out u || decide (acc.2.1 + 1 ≤ last u))
    (F', acc.2.1 + 1, max acc.2.2 F'.length))
    ([], 0, 0)).2.2

/-- Choose between the two heuristic orderings by estimated width. -/
def chooseOrder (I : Input) (q : Question) : List GV :=
  let a := nubFast (orderedVarsBy refKeyMax I q)
  let b := nubFast (orderedVarsBy refKeyMin I q)
  if estWidth I q a ≤ estWidth I q b then a else b

def checkPos (pos : GV → Nat) : Nat → List GV → Bool
  | _, [] => true
  | i, u :: l => pos u == i && checkPos pos (i + 1) l

theorem checkPos_spec (pos : GV → Nat) : ∀ (i : Nat) (l : List GV), checkPos pos i l = true →
    ∀ (j : Nat) (h : j < l.length), pos l[j] = i + j
  | _, [], _, j, h => by simp at h
  | i, u :: l, hc, j, h => by
    simp only [checkPos, Bool.and_eq_true, beq_iff_eq] at hc
    cases j with
    | zero => simpa using hc.1
    | succ j =>
      have := checkPos_spec pos (i + 1) l hc.2 j (by simpa using h)
      simp only [List.getElem_cons_succ]; omega

/-- Executable check of the ordering premises (fast path): positions, coverage of the list
`need` of required variables, and last-use bounds. -/
def fastOK (pb : Problem) (need : List GV) (pos lastPos : GV → Nat) : Bool :=
  let arr := pb.vars.toArray
  checkPos pos 0 pb.vars &&
  need.all (fun u => arr[pos u]? == some u) &&
  (pb.annotate pos).all (fun p => p.1.vars.all (fun u => decide (p.2 ≤ lastPos u)))

theorem fastOK_cover {pb : Problem} {need : List GV} {pos lastPos : GV → Nat}
    (h : fastOK pb need pos lastPos = true) : ∀ u ∈ need, u ∈ pb.vars := by
  simp only [fastOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.getElem?_toArray] at h
  intro u hu; exact List.mem_of_getElem? (h.1.2 u hu)

theorem posOK_of_fastOK {pb : Problem} {need : List GV} {pos lastPos : GV → Nat}
    (h : fastOK pb need pos lastPos = true) (hneed : ∀ c ∈ pb.cs, ∀ u ∈ c.vars, u ∈ need) :
    pb.PosOK pos lastPos := by
  have hcov := fastOK_cover h
  simp only [fastOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.getElem?_toArray] at h
  obtain ⟨⟨hpos, -⟩, hlast⟩ := h
  have hpe : ∀ (i : Nat) (h : i < pb.vars.length), pos pb.vars[i] = i := fun i h' => by
    simpa using checkPos_spec pos 0 pb.vars hpos i h'
  refine ⟨?_, fun c hc u hu => hcov u (hneed c hc u hu), hpe, ?_⟩
  · rw [List.nodup_iff_injective_get]
    intro i j hij
    have h1 := hpe i i.2
    have h2 := hpe j j.2
    simp only [List.get_eq_getElem] at hij
    exact Fin.ext (by rw [← h1, ← h2, hij])
  · intro c hc u hu
    exact hlast (c, maxPos pos c) (List.mem_map_of_mem hc) u hu

/-- Fallback ordering, proved correct. -/
def slowPos (vs : List GV) (u : GV) : Nat := vs.idxOf u

def slowLast (pb : Problem) (pos : GV → Nat) (u : GV) : Nat :=
  maxL ((pb.cs.filter (fun c => c.vars.contains u)).map (maxPos pos))

theorem posOK_slow (vs : List GV) (hnd : vs.Nodup) (cs : List G) (dom out)
    (hcov : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ vs) :
    let pb : Problem := ⟨vs, dom, cs, out⟩
    pb.PosOK (slowPos vs) (slowLast pb (slowPos vs)) := by
  intro pb
  refine ⟨hnd, hcov, fun i h => ?_, ?_⟩
  · have hm : vs[i] ∈ vs := List.getElem_mem h
    have hlt : vs.idxOf vs[i] < vs.length := List.idxOf_lt_length_of_mem hm
    have he : vs[vs.idxOf vs[i]] = vs[i] := List.getElem_idxOf hlt
    exact (hnd.getElem_inj_iff).mp he
  intro c hc u hu
  apply le_maxL
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hc, by simpa using hu⟩)

/-! ## The reference evaluator -/

namespace Reference

structure Stats where
  nVars : Nat
  nConstraints : Nat
  constraintSize : Nat
  ops : Nat
  maxStates : Nat
  fastPath : Bool
  deriving Repr

/-- Classify the final states. -/
def possOf (F : List GV) (S : List (List Nat)) : Poss :=
  ⟨S.any (fun s => look .ans F s == 0), S.any (fun s => look .ans F s == 1),
   S.any (fun s => look .ans F s == 2)⟩

def finishRun (budget : Option Nat) (res : Problem.Result) (st : Nat → Nat → Stats) :
    Outcome × Stats :=
  match res with
  | .done F S ops mx => (.verdict (Verdict.ofPoss (possOf F S)), st ops mx)
  | .exhausted i ops => (.exhausted (budget.getD 0) i, st ops 0)

theorem finishRun_verdict {budget res st v x} (h : finishRun budget res st = (.verdict v, x)) :
    ∃ F S ops mx, res = .done F S ops mx ∧ Verdict.ofPoss (possOf F S) = v := by
  unfold finishRun at h
  split at h
  · rename_i F S ops mx
    simp only [Prod.mk.injEq, Outcome.verdict.injEq] at h
    exact ⟨F, S, ops, mx, rfl, h.1⟩
  · simp at h

theorem finishRun_fst_verdict {budget res st v} (h : (finishRun budget res st).1 = .verdict v) :
    ∃ F S ops mx, res = .done F S ops mx ∧ Verdict.ofPoss (possOf F S) = v :=
  finishRun_verdict (x := (finishRun budget res st).2) (by rw [← h])

theorem finishRun_not_unsupported (budget res st r) : (finishRun budget res st).1 ≠ .unsupported r := by
  unfold finishRun; split <;> simp

/-- Ordering, solving and classification.  The proved fallback ordering is computed only on
the branch where the hash-based ordering fails its check. -/
def runPolar (I : Input) (q : Question) (budget : Option Nat) : Outcome × Stats :=
  let vsF := chooseOrder I q
  let pbF := I.problemWith2 q vsF
  let pmap := posMap vsF
  let posF : GV → Nat := fun u => pmap.getD u 0
  let lmap := lastMap (pbF.annotate posF)
  let lastF : GV → Nat := fun u => lmap.getD u 0
  let cs := I.constraintsG2 q
  if fastOK pbF (I.allVars2 q) posF lastF then
    finishRun budget (pbF.run posF lastF budget)
      (fun ops mx => ⟨vsF.length, cs.length, (cs.map G.size).sum, ops, mx, true⟩)
  else
    let vsS := (I.allVars2 q).dedup
    let pbS := I.problemWith2 q vsS
    let posS := slowPos vsS
    let lastS := slowLast pbS posS
    finishRun budget (pbS.run posS lastS budget)
      (fun ops mx => ⟨vsS.length, cs.length, (cs.map G.size).sum, ops, mx, false⟩)

/-- The reference search under a counted-work allowance `work` as well as the state allowance. -/
def runPolarW (I : Input) (q : Question) (budget work : Option Nat) : Outcome × Stats :=
  let vsF := chooseOrder I q
  let pbF := I.problemWith2 q vsF
  let pmap := posMap vsF
  let posF : GV → Nat := fun u => pmap.getD u 0
  let lmap := lastMap (pbF.annotate posF)
  let lastF : GV → Nat := fun u => lmap.getD u 0
  let cs := I.constraintsG2 q
  if fastOK pbF (I.allVars2 q) posF lastF then
    finishRun budget (pbF.runW posF lastF budget work)
      (fun ops mx => ⟨vsF.length, cs.length, (cs.map G.size).sum, ops, mx, true⟩)
  else
    let vsS := (I.allVars2 q).dedup
    let pbS := I.problemWith2 q vsS
    let posS := slowPos vsS
    let lastS := slowLast pbS posS
    finishRun budget (pbS.runW posS lastS budget work)
      (fun ops mx => ⟨vsS.length, cs.length, (cs.map G.size).sum, ops, mx, false⟩)

/-- **A work allowance only adds stops** to the reference search. -/
theorem runPolarW_verdict {I : Input} {q : Question} {budget work : Option Nat} {v : Verdict}
    (h : (runPolarW I q budget work).1 = .verdict v) : (runPolar I q budget).1 = .verdict v := by
  unfold runPolarW at h
  unfold runPolar
  simp only at h ⊢
  split at h
  · rename_i hf
    rw [ite_eq_left hf]
    obtain ⟨F, S, ops, mx, hr, hv⟩ := finishRun_verdict (Prod.ext_iff.mpr ⟨h, rfl⟩ :
      finishRun budget _ _ = (.verdict v, _))
    rw [Problem.runW_done hr]
    simp [finishRun, hv]
  · rename_i hf
    rw [ite_eq_right hf]
    obtain ⟨F, S, ops, mx, hr, hv⟩ := finishRun_verdict (Prod.ext_iff.mpr ⟨h, rfl⟩ :
      finishRun budget _ _ = (.verdict v, _))
    rw [Problem.runW_done hr]
    simp [finishRun, hv]

/-- **The reference evaluator**, with statistics. -/
def runStats (I : Input) (Q : Query) (budget : Option Nat) : Outcome × Stats :=
  match Q with
  | .which _ _ =>
      (.unsupported (.unsupportedQuestion "which questions are outside the polar core's \
        supported fragment; some are not partition questions"), ⟨0, 0, 0, 0, 0, false⟩)
  | .polar q =>
      if I.checkWF then
        if I.checkQ q then runPolar I q budget
        else (.unsupported (.outOfScope "question out of scope: unbound variable, undeclared \
          description, blob out of range, or law call out of range / wrong arity"),
          ⟨0, 0, 0, 0, 0, false⟩)
      else (.unsupported (.malformed "input not well formed: organization (σ acyclicity, printed σ⁺ \
        orthogonal disjointness, atomic disjointness), candidate table length, report \
        description out of range, or a constraint / law body out of scope"), ⟨0, 0, 0, 0, 0, false⟩)

/-- **The reference evaluator.**  `Reference.run I (.polar q) none` is `semanticAnswer I q` on
well-formed input and in-scope questions (`Reference.run_eq_semanticAnswer`). -/
def run (I : Input) (Q : Query) (budget : Option Nat) : Outcome := (runStats I Q budget).1

/-- **The reference evaluator under a counted-work allowance** as well, with statistics: the same
validation, the work-bounded search (`runPolarW`). -/
def runWStats (I : Input) (Q : Query) (budget work : Option Nat) : Outcome × Stats :=
  match Q with
  | .polar q => if I.checkWF && I.checkQ q then runPolarW I q budget work else runStats I Q budget
  | Q => runStats I Q budget

theorem runWStats_verdict {I : Input} {q : Question} {budget work : Option Nat} {v : Verdict}
    (h : (runWStats I (.polar q) budget work).1 = .verdict v) : run I (.polar q) budget = .verdict v := by
  simp only [runWStats] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    simp only [run, runStats, hc.1, hc.2, ite_true]
    exact runPolarW_verdict h
  · exact h

end Reference

/-! ## Correctness of the grounding -/

namespace Input
variable (I : Input)

theorem eval_valIs (w : GV → Nat) (a b : Nat) (v : Bool) :
    (valIs a b v).eval w = true ↔ (decode w).val a b = v := by
  cases v <;> simp [valIs, eval, decode]

theorem reportG_correct {w : GV → Nat} (hw : I.InDom w) (r : Report) :
    (I.reportG r).eval w = true ↔ reportHolds (decode w) r (I.policyOf r.source) := by
  unfold reportG
  split
  · rename_i h; rw [h]; simp [eval, reportHolds]
  · rename_i h; rw [h]
    simp only [eval_andList, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, eval_mkOr, eval_mkNot, Bool.or_eq_true, Bool.not_eq_true',
      reportHolds]
    constructor
    · intro hall b hb
      have := hall b (I.mem_bearers_of_ref hw hb)
      rcases this with h1 | h1
      · have : (refTest I r.desc b).eval w = true := (refTest_iff I hw _ _).mpr hb
        simp_all
      · exact (eval_valIs w _ _ _).mp h1
    · intro hall b _
      cases hrt : (refTest I r.desc b).eval w
      · exact Or.inl rfl
      · exact Or.inr ((eval_valIs w _ _ _).mpr (hall b ((refTest_iff I hw _ _).mp hrt)))
  · rename_i h; rw [h]
    simp only [eval_orList, List.mem_map, exists_exists_and_eq_and, eval_mkAnd,
      Bool.and_eq_true, reportHolds, refTest_iff I hw, eval_valIs]
    constructor
    · rintro ⟨b, _, h1, h2⟩; exact ⟨b, h1, h2⟩
    · rintro ⟨b, h1, h2⟩; exact ⟨b, I.mem_bearers_of_ref hw h1, h1, h2⟩

theorem existList_correct {w : GV → Nat} (hw : I.InDom w) :
    (∀ g ∈ I.existList, g.eval w = true) ↔
      ∀ d b, d < I.nDesc → (decode w).ref d = some b → (decode w).ex b = true := by
  simp only [existList, List.mem_flatMap, List.mem_range, List.mem_map, forall_exists_index,
    and_imp]
  constructor
  · intro h d b hd hb
    have := h _ d hd b (I.mem_bearers_of_ref hw hb) rfl
    simp only [existG, eval_mkOr, eval_mkNot, Bool.or_eq_true, Bool.not_eq_true',
      (refTest_iff I hw _ _).mpr hb] at this
    simpa [eval, decode] using this
  · rintro h g d hd b _ rfl
    simp only [existG, eval_mkOr, eval_mkNot, Bool.or_eq_true, Bool.not_eq_true']
    cases hrt : (refTest I d b).eval w
    · exact Or.inl rfl
    · right
      have := h d b hd ((refTest_iff I hw _ _).mp hrt)
      simpa [eval, decode] using this

theorem ansG_correct (w : GV → Nat) (P B : G) (hw : w .ans ∈ [0, 1, 2]) :
    (ansG P B).eval w = true ↔
      w .ans = (if P.eval w then (if B.eval w then Ans.yes else Ans.no) else Ans.inapplicable).code := by
  simp only [ansG, eval, eval_mkAnd, eval_mkNot, List.contains_iff_mem, List.mem_singleton]
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
  cases hP : P.eval w <;> cases hB : B.eval w <;> rcases hw with h | h | h <;>
    simp [h, Ans.code, decide_eq_true_eq]

/-- Every constraint mentions only allowed variables or the output variable. -/
theorem constraintsG_vars (q : Question) :
    ∀ c ∈ I.constraintsG q, ∀ u ∈ c.vars, u.Allowed I ∨ u = .ans := by
  intro c hc u hu
  simp only [constraintsG, List.mem_cons, List.mem_append, List.mem_map] at hc
  rcases hc with rfl | ((hc | ⟨φ, _, rfl⟩) | ⟨r, _, rfl⟩)
  · simp only [ansG, G.vars, List.mem_append, List.mem_singleton] at hu
    rcases hu with ((rfl | hu) | (rfl | hu) | (rfl | hu))
    · exact Or.inr rfl
    · rcases vars_mkAnd _ _ u hu with h | h
      · exact Or.inl (compile_vars I _ _ _ u h)
      · exact Or.inl (compile_vars I _ _ _ u h)
    · exact Or.inr rfl
    · rcases vars_mkAnd _ _ u hu with h | h
      · exact Or.inl (compile_vars I _ _ _ u h)
      · exact Or.inl (compile_vars I _ _ _ u (vars_mkNot _ u h))
    · exact Or.inr rfl
    · exact Or.inl (compile_vars I _ _ _ u (vars_mkNot _ u hu))
  · simp only [existList, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨d, _, b, _, rfl⟩ := hc
    rcases vars_mkOr _ _ u hu with h | h
    · exact Or.inl (mkIn_ref_allowed I _ _ u (vars_mkNot _ u h))
    · simp only [G.vars, List.mem_singleton] at h; subst h; exact Or.inl trivial
  · exact Or.inl (compile_vars I _ _ _ u hu)
  · left
    unfold reportG at hu
    split at hu
    · simp [G.vars] at hu
    · obtain ⟨g, hg, hu⟩ := vars_andList _ u hu
      simp only [List.mem_map] at hg
      obtain ⟨b, _, rfl⟩ := hg
      rcases vars_mkOr _ _ u hu with h | h
      · exact mkIn_ref_allowed I _ _ u (vars_mkNot _ u h)
      · unfold valIs at h; split at h
        · simp only [G.vars, List.mem_singleton] at h; subst h; trivial
        · have := vars_mkNot _ u h; simp only [G.vars, List.mem_singleton] at this
          subst this; trivial
    · obtain ⟨g, hg, hu⟩ := vars_orList _ u hu
      simp only [List.mem_map] at hg
      obtain ⟨b, _, rfl⟩ := hg
      rcases vars_mkAnd _ _ u hu with h | h
      · exact mkIn_ref_allowed I _ _ u h
      · unfold valIs at h; split at h
        · simp only [G.vars, List.mem_singleton] at h; subst h; trivial
        · have := vars_mkNot _ u h; simp only [G.vars, List.mem_singleton] at this
          subst this; trivial

theorem mem_cG_ans (q : Question) :
    ansG (compile I I.laws [] q.presup) (compile I I.laws [] q.body) ∈ I.constraintsG q := by
  simp [constraintsG]

theorem mem_cG_exist (q : Question) {g : G} (h : g ∈ I.existList) : g ∈ I.constraintsG q :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem mem_cG_cons (q : Question) {φ : Fml} (h : φ ∈ I.constraints) :
    compile I I.laws [] φ ∈ I.constraintsG q :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h)))

theorem mem_cG_rep (q : Question) {r : Report} (h : r ∈ I.reports) :
    I.reportG r ∈ I.constraintsG q :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem h))

/-- Force undeclared descriptions to code `0` (non-denoting). -/
def normalize (w : GV → Nat) : GV → Nat
  | .ref d => if d < I.nDesc then w (.ref d) else 0
  | u => w u

theorem normalize_agree (w : GV → Nat) {u : GV} (hu : u.Allowed I ∨ u = .ans) :
    I.normalize w u = w u := by
  rcases hu with hu | rfl
  · cases u with
    | ref d => simp only [GV.Allowed] at hu; simp [normalize, hu]
    | ex b => rfl
    | val a b => rfl
    | ans => exact absurd hu id
    | aux k => exact absurd hu id
  · rfl

/-- **Bridge: ground solutions ↔ admissible interpretations with a given answer.** -/
theorem ground_iff_semantic (q : Question) (vs : List GV)
    (hvs : ∀ u ∈ I.allVars q, u ∈ vs) (hc : I.org.H.acyclicCheck = true) (a : Ans) :
    (∃ w, (∀ u ∈ vs, w u ∈ I.gdom u) ∧ (∀ c ∈ I.constraintsG q, c.eval w = true) ∧
        w .ans = a.code) ↔ PossibleAns I q a := by
  have hrefv : ∀ d < I.nDesc, GV.ref d ∈ vs := fun d hd =>
    hvs _ (by simp [allVars, refVars, hd])
  constructor
  · rintro ⟨w, hdom, hcs, hans⟩
    let w' := I.normalize w
    have hag : ∀ c ∈ I.constraintsG q, c.eval w' = c.eval w := fun c hc' =>
      eval_congr c (fun u hu => normalize_agree I w (constraintsG_vars I q c hc' u hu))
    have hcs' : ∀ c ∈ I.constraintsG q, c.eval w' = true := fun c hc' =>
      (hag c hc').trans (hcs c hc')
    have hw' : I.InDom w' := by
      intro d
      by_cases hd : d < I.nDesc
      · simp only [w', normalize, hd, ite_true]; exact hdom _ (hrefv d hd)
      · simp [w', normalize, hd, refDom, candOf, codeOpt]
    refine ⟨decode w', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro d
      have := hw' d
      simp only [refDom, List.mem_map] at this
      obtain ⟨o, ho, he⟩ := this
      simp only [decode, ← he, decOpt_codeOpt]; exact ho
    · exact (I.existList_correct hw').mp (fun g hg => hcs' g (I.mem_cG_exist q hg))
    · intro c hcin
      exact (compile_correct I hc hw' _ _ c).mp (hcs' _ (I.mem_cG_cons q hcin))
    · intro r hr
      exact (I.reportG_correct hw' r).mp (hcs' _ (I.mem_cG_rep q hr))
    · have hansdom : w' .ans ∈ [0, 1, 2] := hdom .ans (hvs _ (by simp [allVars]))
      have := (Input.ansG_correct w' _ _ hansdom).mp (hcs' _ (I.mem_cG_ans q))
      have hans' : w' .ans = a.code := hans
      rw [hans'] at this
      have e := Ans.code_injective this
      rw [e]
      simp only [answerOf]
      rw [← compile_correct I hc hw' _ _ q.presup, ← compile_correct I hc hw' _ _ q.body]
      cases (compile I I.laws [] q.presup).eval w' <;>
        cases (compile I I.laws [] q.body).eval w' <;> simp
  · rintro ⟨W, hW, hans⟩
    let w := encode W a.code
    have hdecw : decode w = W := decode_encode W a.code
    have hw : I.InDom w := by
      intro d; simp only [w, encode, refDom]; exact List.mem_map_of_mem (hW.dom d)
    refine ⟨w, ?_, ?_, rfl⟩
    · intro u _
      cases u with
      | ref d => exact hw d
      | ex b => simp only [w, encode, gdom]; split <;> simp
      | val a' b => simp only [w, encode, gdom]; split <;> simp
      | ans => simp only [w, encode, gdom]; cases a <;> simp [Ans.code]
      | aux k => simp [w, encode, gdom]
    · intro c hc'
      simp only [constraintsG, List.mem_cons, List.mem_append, List.mem_map] at hc'
      rcases hc' with rfl | ((hc' | ⟨φ, hφ, rfl⟩) | ⟨r, hr, rfl⟩)
      · have hansdom : w .ans ∈ [0, 1, 2] := by simp only [w, encode]; cases a <;> simp [Ans.code]
        rw [Input.ansG_correct w _ _ hansdom]
        have e1 := compile_correct I hc hw I.laws [] q.presup
        have e2 := compile_correct I hc hw I.laws [] q.body
        rw [hdecw] at e1 e2
        have hA : (if (compile I I.laws [] q.presup).eval w = true then
            (if (compile I I.laws [] q.body).eval w = true then Ans.yes else Ans.no)
            else Ans.inapplicable) = a := by
          rw [← hans]; unfold answerOf
          by_cases h1 : fsem I W I.laws [] q.presup <;>
            by_cases h2 : fsem I W I.laws [] q.body <;> simp [h1, h2, e1, e2]
        exact congrArg Ans.code hA.symm
      · exact (I.existList_correct hw).mpr (by rw [hdecw]; exact hW.exist) c hc'
      · exact (compile_correct I hc hw _ _ φ).mpr (by rw [hdecw]; exact hW.cons φ hφ)
      · exact (I.reportG_correct hw r).mpr (by rw [hdecw]; exact hW.rep r hr)

/-! ### Correctness of the accumulator-chain form -/

theorem eval_of_isUnit {o : Bool} {g : G} (h : isUnit o g = true) (w : GV → Nat) :
    g.eval w = Chain.unitB o := by
  cases g <;> cases o <;> simp_all [isUnit, eval, Chain.unitB]

theorem foldl_opB_true (a : Bool) : ∀ bs : List Bool, bs.foldl (Chain.opB true) a = (a || bs.any id)
  | [] => by simp
  | b :: bs => by
    simp only [List.foldl_cons, List.any_cons, id]
    rw [foldl_opB_true]; simp [Chain.opB, Bool.or_assoc]

theorem foldl_opB_false (a : Bool) : ∀ bs : List Bool, bs.foldl (Chain.opB false) a = (a && bs.all id)
  | [] => by simp
  | b :: bs => by
    simp only [List.foldl_cons, List.all_cons, id]
    rw [foldl_opB_false]; simp [Chain.opB, Bool.and_assoc]

theorem parts_filter (o : Bool) (w : GV → Nat) : ∀ gs : List G,
    Chain.accB o (Chain.unitB o) ((gs.filter (fun g => !isUnit o g)).map (·.eval w)) =
      Chain.accB o (Chain.unitB o) (gs.map (·.eval w))
  | [] => rfl
  | g :: gs => by
    have ih := parts_filter o w gs
    by_cases hu : isUnit o g = true
    · simp only [List.filter_cons, hu, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [ih]
      have hg := eval_of_isUnit hu w
      cases o
      · simp only [Chain.accB, List.map_cons, List.foldl_cons, foldl_opB_false] at ih ⊢
        simp [hg, Chain.opB, Chain.unitB]
      · simp only [Chain.accB, List.map_cons, List.foldl_cons, foldl_opB_true] at ih ⊢
        simp [hg, Chain.opB, Chain.unitB]
    · have hu' : isUnit o g = false := by simpa using hu
      simp only [List.filter_cons, hu', Bool.not_false, ite_true, List.map_cons]
      cases o
      · simp only [Chain.accB, List.foldl_cons, foldl_opB_false] at ih ⊢
        simp only [Chain.unitB, Bool.not_false, Chain.opB, Bool.false_eq_true, ite_false,
          Bool.true_and] at ih ⊢
        rw [ih]
      · simp only [Chain.accB, List.foldl_cons, foldl_opB_true] at ih ⊢
        simp only [Chain.unitB, Bool.not_true, Chain.opB, ite_true, Bool.false_or] at ih ⊢
        rw [ih]

theorem eval_orList_any (w : GV → Nat) : ∀ gs : List G, (orList gs).eval w = gs.any (·.eval w)
  | [] => rfl
  | g :: gs => by
    simp only [orList, List.foldr_cons, List.any_cons] at *
    rw [eval_mkOr]; congr 1; exact eval_orList_any w gs

theorem eval_andList_all (w : GV → Nat) : ∀ gs : List G, (andList gs).eval w = gs.all (·.eval w)
  | [] => rfl
  | g :: gs => by
    simp only [andList, List.foldr_cons, List.all_cons] at *
    rw [eval_mkAnd]; congr 1; exact eval_andList_all w gs

theorem body_eval (q : Question) {o : Bool} {gs : List G} (h : I.bodyParts q = some (o, gs))
    (w : GV → Nat) :
    (compile I I.laws [] q.body).eval w = Chain.accB o (Chain.unitB o) (gs.map (·.eval w)) := by
  unfold bodyParts at h
  split at h
  · rename_i κ p hb
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hb, compile, eval_orList_any, Chain.accB, foldl_opB_true]
    simp [Chain.unitB, List.any_map]
  · rename_i κ p hb
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hb, compile, eval_andList_all, Chain.accB, foldl_opB_false]
    simp [Chain.unitB, List.all_map]
  · cases h

theorem bodyParts_vars (q : Question) {o : Bool} {gs : List G} (h : I.bodyParts q = some (o, gs)) :
    ∀ g ∈ gs, ∀ u ∈ g.vars, u.Allowed I := by
  unfold bodyParts at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro g hg u hu
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨x, _, rfl⟩ := hg
    rcases vars_mkAnd _ _ u hu with h | h
    · exact compile_vars I _ _ _ u h
    · exact compile_vars I _ _ _ u h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro g hg u hu
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨x, _, rfl⟩ := hg
    rcases vars_mkOr _ _ u hu with h | h
    · exact compile_vars I _ _ _ u (vars_mkNot _ u h)
    · exact compile_vars I _ _ _ u h
  · cases h

theorem not_aux_of_allowed {u : GV} (h : u.Allowed I ∨ u = .ans) (j : Nat) : u ≠ .aux j := by
  rintro rfl; rcases h with h | h
  · exact h
  · cases h

theorem ansG_eval_congr (w1 w2 : GV → Nat) (P X Y : G) (hP : P.eval w1 = P.eval w2)
    (hXY : X.eval w1 = Y.eval w2) (ha : w1 .ans = w2 .ans) :
    (ansG P X).eval w1 = (ansG P Y).eval w2 := by
  simp only [ansG, eval, eval_mkAnd, eval_mkNot, hP, hXY, ha]

/-- **The chain form preserves possible output values.** -/
theorem chain_equiv (vs : List GV) (dom : GV → List Nat) (hdomaux : ∀ j, dom (.aux j) = [0, 1])
    (o : Bool) (P B : G) (gs rest : List G) (hne : gs ≠ [])
    (hP : ∀ u ∈ P.vars, ∀ j, u ≠ .aux j) (hgs : ∀ g ∈ gs, ∀ u ∈ g.vars, ∀ j, u ≠ .aux j)
    (hrest : ∀ c ∈ rest, ∀ u ∈ c.vars, ∀ j, u ≠ .aux j)
    (hB : ∀ w, B.eval w = Chain.accB o (Chain.unitB o) (gs.map (·.eval w))) (k : Nat) :
    (∃ w, (∀ u ∈ vs, w u ∈ dom u) ∧ (∀ c ∈ ansG P B :: rest, c.eval w = true) ∧ w .ans = k) ↔
    (∃ w, (∀ u ∈ vs, w u ∈ dom u) ∧
      (∀ c ∈ ansG P (.bit (.aux (gs.length - 1))) :: (Chain.chain o 0 (Chain.unitG o) gs ++ rest),
        c.eval w = true) ∧ w .ans = k) := by
  have hidx : 0 + gs.length - 1 = gs.length - 1 := by omega
  constructor
  · rintro ⟨w, hd, hc, hk⟩
    let w' := Chain.ext o 0 (Chain.unitG o) gs w
    have hag : ∀ u, (∀ j, u ≠ .aux j) → w' u = w u := fun u hu =>
      Chain.ext_agree o gs 0 _ w u (fun j hj => absurd hj (hu j))
    have hch : ∀ c ∈ Chain.chain o 0 (Chain.unitG o) gs, c.eval w' = true :=
      Chain.ext_chain o gs 0 _ w (fun u hu => by cases o <;> simp [Chain.unitG, G.vars] at hu)
        (fun g hg u hu j hj => absurd hj (hgs g hg u hu j))
    have hgeq : gs.map (·.eval w') = gs.map (·.eval w) := List.map_congr_left (fun g hg =>
      eval_congr g (fun u hu => hag u (hgs g hg u hu)))
    have hlast := Chain.chain_sound o w' gs 0 (Chain.unitG o) hne hch
    rw [hidx, Chain.eval_unitG, hgeq, ← hB] at hlast
    refine ⟨w', ?_, ?_, ?_⟩
    · intro u hu
      by_cases hx : ∃ j, u = .aux j
      · obtain ⟨j, rfl⟩ := hx
        rcases Chain.ext_bit o gs 0 (Chain.unitG o) w (.aux j) with h | h
        · show Chain.ext o 0 (Chain.unitG o) gs w (.aux j) ∈ dom (.aux j)
          rw [h]; exact hd _ hu
        · show Chain.ext o 0 (Chain.unitG o) gs w (.aux j) ∈ dom (.aux j)
          rw [hdomaux]; exact h
      · push_neg at hx; rw [hag u hx]; exact hd u hu
    · intro c hcm
      rcases List.mem_cons.mp hcm with rfl | hcm
      · rw [← hc _ List.mem_cons_self]
        apply ansG_eval_congr
        · exact eval_congr P (fun u hu => hag u (hP u hu))
        · simp only [eval]; exact hlast
        · exact hag .ans (fun j h => by cases h)
      · rcases List.mem_append.mp hcm with h | h
        · exact hch c h
        · rw [eval_congr c (fun u hu => hag u (hrest c h u hu))]
          exact hc c (List.mem_cons_of_mem _ h)
    · rw [hag .ans (fun j h => by cases h)]; exact hk
  · rintro ⟨w, hd, hc, hk⟩
    have hch : ∀ c ∈ Chain.chain o 0 (Chain.unitG o) gs, c.eval w = true := fun c h =>
      hc c (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    have hlast := Chain.chain_sound o w gs 0 (Chain.unitG o) hne hch
    rw [hidx, Chain.eval_unitG, ← hB] at hlast
    refine ⟨w, hd, ?_, hk⟩
    intro c hcm
    rcases List.mem_cons.mp hcm with rfl | hcm
    · rw [← hc _ List.mem_cons_self]
      apply ansG_eval_congr _ _ _ _ _ rfl _ rfl
      simp only [eval]; exact hlast.symm
    · exact hc c (List.mem_cons_of_mem _ (List.mem_append_right _ hcm))

theorem restG_vars : ∀ c ∈ I.restG, ∀ u ∈ c.vars, u.Allowed I ∨ u = .ans := by
  intro c hc u hu
  exact I.constraintsG_vars ⟨.tt, .tt⟩ c (List.mem_cons_of_mem _ hc) u hu

/-- **Bridge for the solved constraints**: ground solutions of the (possibly chained)
constraints ↔ admissible interpretations with the given answer. -/
theorem ground2_iff_semantic (q : Question) (vs : List GV)
    (hvs : ∀ u ∈ I.allVars2 q, u ∈ vs) (hc : I.org.H.acyclicCheck = true) (a : Ans) :
    (∃ w, (∀ u ∈ vs, w u ∈ I.gdom u) ∧ (∀ c ∈ I.constraintsG2 q, c.eval w = true) ∧
        w .ans = a.code) ↔ PossibleAns I q a := by
  have hvs1 : ∀ u ∈ I.allVars q, u ∈ vs := by
    intro u hu
    apply hvs
    simp only [allVars, allVars2, List.mem_cons, List.mem_append] at hu ⊢
    rcases hu with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr h)
  rw [← I.ground_iff_semantic q vs hvs1 hc a]
  unfold constraintsG2
  split
  · exact Iff.rfl
  · rename_i o gs hcp
    unfold chainParts at hcp
    split at hcp
    · rename_i o0 gs0 hbp
      simp only at hcp
      split at hcp
      · cases hcp
      · rename_i hne
        simp only [Option.some.injEq, Prod.mk.injEq] at hcp
        obtain ⟨rfl, rfl⟩ := hcp
        have hne' : gs0.filter (fun g => !isUnit o0 g) ≠ [] := by
          intro e; apply hne; rw [e]; rfl
        symm
        apply chain_equiv vs I.gdom (fun j => rfl) o0 _ _ _ I.restG hne'
        · intro u hu j
          exact I.not_aux_of_allowed (Or.inl (compile_vars I _ _ _ u hu)) j
        · intro g hg u hu j
          exact I.not_aux_of_allowed (Or.inl (I.bodyParts_vars q hbp g (List.mem_filter.mp hg).1 u hu)) j
        · intro c hc' u hu j
          exact I.not_aux_of_allowed (I.restG_vars c hc' u hu) j
        · intro w
          rw [I.body_eval q hbp w, parts_filter]
    · cases hcp

end Input

/-! ## End-to-end -/

theorem allVars2_cover (I : Input) (q : Question) :
    ∀ c ∈ I.constraintsG2 q, ∀ u ∈ c.vars, u ∈ I.allVars2 q := by
  intro c hc u hu
  simp only [Input.allVars2, List.mem_cons, List.mem_append, List.mem_flatMap]
  exact Or.inr (Or.inl (Or.inl ⟨c, hc, hu⟩))

namespace Reference

theorem possOf_has {pb : Problem} {pos lastPos : GV → Nat} (hp : pb.PosOK pos lastPos)
    {budget F S ops mx} (h : pb.run pos lastPos budget = .done F S ops mx)
    (hout : pb.out = fun u => u == .ans) (hans : GV.ans ∈ pb.vars) (a : Ans) :
    (possOf F S).has a = true ↔
      ∃ w, (∀ u ∈ pb.vars, w u ∈ pb.dom u) ∧ (∀ c ∈ pb.cs, c.eval w = true) ∧
        w .ans = a.code := by
  rw [← pb.run_output hp h (by simp [hout]) hans a.code]
  cases a <;> simp [possOf, Poss.has, Ans.code]

/-- Correctness of `Reference.runPolar` for one chosen ordering. -/
theorem runPolar_ordering (I : Input) (q : Question) (hc : I.org.H.acyclicCheck = true)
    (vs : List GV) (hvs : ∀ u ∈ I.allVars2 q, u ∈ vs) {pos lastPos : GV → Nat}
    (hp : (I.problemWith2 q vs).PosOK pos lastPos) {budget F S ops mx}
    (h : (I.problemWith2 q vs).run pos lastPos budget = .done F S ops mx) :
    Verdict.ofPoss (possOf F S) = semanticAnswer I q := by
  rw [semanticAnswer]
  congr 1
  have key : ∀ a, (possOf F S).has a = (possSem I q).has a := by
    intro a
    rw [Bool.eq_iff_iff, possOf_has hp h rfl (hvs _ (by simp [Input.allVars2])) a,
      possSem_has]
    exact I.ground2_iff_semantic q vs hvs hc a
  have k1 := key .yes; have k2 := key .no; have k3 := key .inapplicable
  simp only [Poss.has] at k1 k2 k3
  cases h' : possOf F S; cases h'' : possSem I q
  simp_all

end Reference

theorem checkWF_wellFormed {I : Input} (h : I.checkWF = true) : I.org.wellFormed = true := by
  unfold Input.checkWF at h
  revert h; cases I.org.wellFormed <;> simp

theorem checkWF_acyclic {I : Input} (h : I.checkWF = true) : I.org.H.acyclicCheck = true :=
  Org.acyclic_of_wellFormed _ (checkWF_wellFormed h)

namespace Reference

/-- **End-to-end soundness.** Whatever budget is used, any verdict returned by the public
evaluator for a polar question is the declarative semantic answer. -/
theorem run_sound (I : Input) (q : Question) (budget : Option Nat) (v : Verdict)
    (h : run I (.polar q) budget = .verdict v) : v = semanticAnswer I q := by
  simp only [run, runStats] at h
  split at h
  · rename_i hwf
    have hc := checkWF_acyclic hwf
    split at h
    · simp only [runPolar] at h
      split at h
      · rename_i _ hfast
        obtain ⟨F, S, ops, mx, hres, rfl⟩ := finishRun_fst_verdict h
        exact runPolar_ordering I q hc _ (fastOK_cover hfast)
          (posOK_of_fastOK hfast (allVars2_cover I q)) hres
      · obtain ⟨F, S, ops, mx, hres, rfl⟩ := finishRun_fst_verdict h
        exact runPolar_ordering I q hc _ (fun u hu => List.mem_dedup.mpr hu)
          (posOK_slow _ (List.nodup_dedup _) _ _ _
            (fun c hc' u hu => List.mem_dedup.mpr (allVars2_cover I q c hc' u hu))) hres
    · simp at h
  · simp at h

end Reference

end Cascade

namespace Cascade
open G Frontier Frontier.Problem

theorem problem_run_none_done (pb : Problem) (pos lastPos : GV → Nat) :
    ∃ F S ops mx, pb.run pos lastPos none = .done F S ops mx := by
  obtain ⟨F, S, ops, mx, h⟩ := pb.loop_done lastPos 0 (pb.sortedAnnot pos) pb.vars [] _ 0 1
  exact ⟨F, S, ops, mx, h⟩

namespace Reference

/-- **End-to-end completeness.** Without a state budget, every well-formed input and every
polar question receive a verdict. -/
theorem run_complete (I : Input) (q : Question) (hwf : I.checkWF = true)
    (hq : I.checkQ q = true) : ∃ v, run I (.polar q) none = .verdict v := by
  simp only [run, runStats, hwf, hq, ite_true, runPolar]
  split
  · obtain ⟨F, S, ops', mx, h⟩ := problem_run_none_done (Input.problemWith2 I q _) _ _
    rw [h]; exact ⟨_, rfl⟩
  · obtain ⟨F, S, ops', mx, h⟩ := problem_run_none_done (Input.problemWith2 I q _) _ _
    rw [h]; exact ⟨_, rfl⟩

/-- **THE CENTRAL END-TO-END THEOREM.**  For every input and every polar question: if the
input is well formed (`checkWF`) and the question is supported (`checkQ`, a syntactic scope
check), the reference evaluator (unbudgeted) returns exactly the declarative semantic answer. -/
theorem run_eq_semanticAnswer (I : Input) (q : Question) (hwf : I.checkWF = true)
    (hq : I.checkQ q = true) : run I (.polar q) none = .verdict (semanticAnswer I q) := by
  obtain ⟨v, hv⟩ := run_complete I q hwf hq
  rw [hv, run_sound I q none v hv]

/-- Budgeted form: whatever the budget, the outcome is either the semantic verdict or
`exhausted`; it is never a wrong verdict and never `unsupported` on supported input. -/
theorem run_budget_cases (I : Input) (q : Question) (hwf : I.checkWF = true)
    (hq : I.checkQ q = true) (b : Option Nat) :
    run I (.polar q) b = .verdict (semanticAnswer I q) ∨
      ∃ k i, run I (.polar q) b = .exhausted k i := by
  cases h : run I (.polar q) b with
  | verdict v => exact Or.inl (by rw [run_sound I q b v h])
  | unsupported r =>
    exfalso
    simp only [run, runStats, hwf, hq, ite_true, runPolar] at h
    split at h
    · exact finishRun_not_unsupported _ _ _ _ h
    · exact finishRun_not_unsupported _ _ _ _ h
  | exhausted k i => exact Or.inr ⟨k, i, rfl⟩

/-- Unsupported question kinds are always declined (dispatch boundary). -/
theorem run_which (I : Input) (κ p : Fml) (b : Option Nat) :
    ∃ r, run I (.which κ p) b = .unsupported r := ⟨_, rfl⟩

/-- Malformed inputs are declined, never answered. -/
theorem run_malformed (I : Input) (q : Question) (b : Option Nat) (h : I.checkWF = false) :
    ∃ r, run I (.polar q) b = .unsupported r := by
  simp only [run, runStats, h]; exact ⟨_, rfl⟩

/-- Out-of-scope questions are declined, never answered. -/
theorem run_outOfScope (I : Input) (q : Question) (b : Option Nat) (h : I.checkQ q = false) :
    ∃ r, run I (.polar q) b = .unsupported r := by
  simp only [run, runStats, h]; split <;> exact ⟨_, rfl⟩

/-- **The refusal reasons of the core are distinct.**  A `which` question is refused as an
unsupported kind of question; an input that is not well formed as malformed; a well-formed input
with a question outside its vocabulary as out of scope. -/
theorem run_which_reason (I : Input) (κ p : Fml) (b : Option Nat) :
    ∃ s, run I (.which κ p) b = .unsupported (.unsupportedQuestion s) := ⟨_, rfl⟩

theorem run_malformed_reason (I : Input) (q : Question) (b : Option Nat) (h : I.checkWF = false) :
    ∃ s, run I (.polar q) b = .unsupported (.malformed s) := by
  simp only [run, runStats, h]; exact ⟨_, rfl⟩

theorem run_outOfScope_reason (I : Input) (q : Question) (b : Option Nat) (hwf : I.checkWF = true)
    (h : I.checkQ q = false) : ∃ s, run I (.polar q) b = .unsupported (.outOfScope s) := by
  simp only [run, runStats, hwf, h]; exact ⟨_, rfl⟩

end Reference

/-- `unsupported` and `exhausted` are different constructors from `verdict`: the procedure never
reports them as (or maps them to) a semantic verdict such as `underdetermined`.  That an
`unsupported` outcome carries no information about the semantic answer is `Reference.run_which` (it is
returned for every input). -/
theorem unsupported_ne_verdict (r : Reason) (v : Verdict) :
    Outcome.unsupported r ≠ Outcome.verdict v := fun h => by cases h

theorem exhausted_ne_verdict (k i : Nat) (v : Verdict) :
    Outcome.exhausted k i ≠ Outcome.verdict v := fun h => by cases h

end Cascade
