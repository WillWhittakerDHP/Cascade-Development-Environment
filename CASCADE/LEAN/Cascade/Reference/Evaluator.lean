import Cascade.Reference.Compile
import Cascade.Reference.Search
import Mathlib.Data.List.Dedup

/-!
# Cascade.Reference.Evaluator — the reference evaluator over a certified supplier

`Supplied.run I D Q budget : Outcome` answers a reference question about the input `I` when the
four structural relations are supplied by a decider `D`.  Its stages:

1. **validate** — `Supplied.checkWF I D.wholes` (candidate table length, report descriptions
   declared, every constraint and law body in scope: declared descriptions, declared whole names,
   bound variables, calls only of earlier laws with matching arity).  Failure →
   `unsupported (malformed …)`.  The question must pass the same scope check (`Supplied.checkQ`),
   otherwise `unsupported (outOfScope …)`.  A `which` query → `unsupported (unsupportedQuestion …)`.
2. **ground** — reference-domain, existence, constraint, report-policy and answer constraints
   (`Supplied.constraintsG`); structural atoms become bearer tests of `D` (`Supplied.compile`);
   a top-level qualified quantifier body is put in accumulator-chain form (`Supplied.constraintsG2`).
3. **order** — a hash-based variable ordering whose premises are *checked* (`fastOK`); a proved
   fallback ordering otherwise.
4. **solve** — the frontier program (`Cascade.Frontier`), with an optional state budget →
   `exhausted`.
5. **answer** — the possible output values, classified (`Verdict.ofPoss`).

**End-to-end theorems.**  For every decider `D` that decides a supplier `A`
(`Reference.Decider.Decides`): every verdict returned, under any budget, is
`semanticAnswerA A I q` (`Supplied.run_sound`); without a budget every well-formed input and
in-scope polar question receives a verdict (`Supplied.run_complete`), so
`Supplied.run I D (.polar q) none = .verdict (semanticAnswerA A I q)`
(`Supplied.run_eq_semanticAnswerA`).  The procedure never consults `A`: it reads the structural
relations only through `D.test`.  Over an atom table the supplier is `AtomTable.toAtoms`
(`Supplied.runTable_eq_semanticAnswerA`).
-/

namespace Cascade

namespace Supplied
open Reference G Frontier Frontier.Problem

section Definitions
variable (I : InputA) (D : Decider)

/-- Existence of referents: `ref d = b+1 → ex b`. -/
def existG (d b : Nat) : G := mkOr (mkNot (refTest I d b)) (.bit (.ex b))

def existList : List G :=
  (List.range I.nDesc).flatMap (fun d => (I.bearers d).map (existG I d))

/-- A report under its source's explicit policy. -/
def reportG (r : Report) : G :=
  match I.policyOf r.source with
  | .record => .tt
  | .ifDenotes => andList ((I.bearers r.desc).map (fun b =>
      mkOr (mkNot (refTest I r.desc b)) (valIs r.attr b r.claim)))
  | .strict => orList ((I.bearers r.desc).map (fun b =>
      mkAnd (refTest I r.desc b) (valIs r.attr b r.claim)))

/-- The ground constraints of a question: the answer constraint first. -/
def constraintsG (q : Question) : List G :=
  ansG (compile I D I.laws [] q.presup) (compile I D I.laws [] q.body) ::
    (existList I ++ I.constraints.map (compile I D I.laws []) ++ I.reports.map (reportG I))

/-- The domains of the ground variables. -/
def gdom : GV → List Nat
  | .ref d => I.refDom d
  | .ex _ => [0, 1]
  | .val _ _ => [0, 1]
  | .ans => [0, 1, 2]
  | .aux _ => [0, 1]

def refVars : List GV := (List.range I.nDesc).map GV.ref

/-- All variables, in the preferred order (answer, question, constraints, references). -/
def allVars (q : Question) : List GV :=
  .ans :: ((constraintsG I D q).flatMap G.vars ++ refVars I)

def problemWith (q : Question) (vs : List GV) : Problem :=
  { vars := vs, dom := gdom I, cs := constraintsG I D q, out := fun u => u == .ans }

/-- Term is a declared description literal or a variable bound within depth `dep`. -/
def tmOK (dep : Nat) : Tm → Bool
  | .d i => decide (i < I.nDesc)
  | .v k => decide (k < dep)

/-- Purely syntactic scope check of a formula: closed terms (variables bound within `dep`),
declared descriptions, declared whole names (below `wholes`), law calls only to laws `< nL` with
matching arity. -/
def fmlOK (wholes nL : Nat) : Nat → Fml → Bool
  | _, .tt => true
  | _, .ff => true
  | dep, .not p => fmlOK wholes nL dep p
  | dep, .and p q => fmlOK wholes nL dep p && fmlOK wholes nL dep q
  | dep, .or p q => fmlOK wholes nL dep p && fmlOK wholes nL dep q
  | dep, .denotes t => tmOK I dep t
  | _, .exists_ _ => true
  | dep, .refIs t _ => tmOK I dep t
  | dep, .coref t u => tmOK I dep t && tmOK I dep u
  | dep, .attrIs _ t _ => tmOK I dep t
  | dep, .constituent X t => decide (X < wholes) && tmOK I dep t
  | dep, .member X t => decide (X < wholes) && tmOK I dep t
  | dep, .inComponent X _ t => decide (X < wholes) && tmOK I dep t
  | dep, .reaches t Y _ => decide (Y < wholes) && tmOK I dep t
  | dep, .law i args => decide (i < nL) && args.all (tmOK I dep) &&
      (match I.laws[i]? with | some lw => args.length == lw.arity | none => false)
  | dep, .allQ κ p => fmlOK wholes nL (dep + 1) κ && fmlOK wholes nL (dep + 1) p
  | dep, .someQ κ p => fmlOK wholes nL (dep + 1) κ && fmlOK wholes nL (dep + 1) p

/-- **Well-formedness of a reference input** for declared whole names below `wholes`
(executable).  It concerns the input only: candidate table, report descriptions, and the scope of
every constraint and law body (law `i` may call only laws `< i`, its body may use only its own
`arity` parameters). -/
def checkWF (wholes : Nat) : Bool :=
  I.cands.length == I.nDesc && I.reports.all (fun r => r.desc < I.nDesc) &&
    I.constraints.all (fmlOK I wholes I.laws.length 0) &&
    (List.range I.laws.length).all (fun i => match I.laws[i]? with
      | some lw => fmlOK I wholes i lw.arity lw.body
      | none => true)

/-- **Supported** (executable, purely syntactic): the question's presupposition and body pass
the scope check.  It does not mention answers or the procedure. -/
def checkQ (wholes : Nat) (q : Question) : Bool :=
  fmlOK I wholes I.laws.length 0 q.presup && fmlOK I wholes I.laws.length 0 q.body

/-- The per-description parts of a top-level qualified quantifier body. -/
def bodyParts (q : Question) : Option (Bool × List G) :=
  match q.body with
  | .someQ κ p => some (true, (List.range I.nDesc).map (fun x =>
      mkAnd (compile I D I.laws [x] κ) (compile I D I.laws [x] p)))
  | .allQ κ p => some (false, (List.range I.nDesc).map (fun x =>
      mkOr (mkNot (compile I D I.laws [x] κ)) (compile I D I.laws [x] p)))
  | _ => none

/-- Parts after dropping neutral elements (descriptions whose qualification cannot hold). -/
def chainParts (q : Question) : Option (Bool × List G) :=
  match bodyParts I D q with
  | some (o, gs) =>
    let gs' := gs.filter (fun g => !isUnit o g)
    if gs'.isEmpty then none else some (o, gs')
  | none => none

def restG : List G :=
  existList I ++ I.constraints.map (compile I D I.laws []) ++ I.reports.map (reportG I)

/-- The constraints actually solved. -/
def constraintsG2 (q : Question) : List G :=
  match chainParts I D q with
  | none => constraintsG I D q
  | some (o, gs) => ansG (compile I D I.laws [] q.presup) (.bit (.aux (gs.length - 1))) ::
      (Chain.chain o 0 (Chain.unitG o) gs ++ restG I D)

def allVars2 (q : Question) : List GV :=
  .ans :: ((constraintsG2 I D q).flatMap G.vars ++ (constraintsG I D q).flatMap G.vars ++ refVars I)

def problemWith2 (q : Question) (vs : List GV) : Problem :=
  { vars := vs, dom := gdom I, cs := constraintsG2 I D q, out := fun u => u == .ans }

/-- A *preferred* variable order (a heuristic; correctness is proved for every ordering):
the output, the question's variables, then the remaining constraints' variables with the
constraints sorted by the locality key, then all reference variables. -/
def orderedVarsBy (key : G → Nat) (q : Question) : List GV :=
  match constraintsG2 I D q with
  | [] => .ans :: refVars I
  | a :: rest =>
    let keyed := (rest.map (fun c => (key c, c))).mergeSort (fun x y => x.1 ≤ y.1)
    .ans :: (a.vars ++ keyed.flatMap (fun p => p.2.vars) ++ refVars I)

/-- Width estimate of an ordering (heuristic, unverified, never trusted for correctness). -/
def estWidth (q : Question) (vs : List GV) : Nat :=
  let pb := problemWith2 I D q vs
  let pmap := posMap vs
  let pos : GV → Nat := fun u => pmap.getD u 0
  let lmap := lastMap (pb.annotate pos)
  let last : GV → Nat := fun u => lmap.getD u 0
  (vs.foldl (fun (acc : List GV × Nat × Nat) v =>
    let F' := (acc.1 ++ [v]).filter (fun u => pb.out u || decide (acc.2.1 + 1 ≤ last u))
    (F', acc.2.1 + 1, max acc.2.2 F'.length))
    ([], 0, 0)).2.2

/-- Choose between the two heuristic orderings by estimated width. -/
def chooseOrder (q : Question) : List GV :=
  let a := nubFast (orderedVarsBy I D refKeyMax q)
  let b := nubFast (orderedVarsBy I D refKeyMin q)
  if estWidth I D q a ≤ estWidth I D q b then a else b

/-- Ordering, solving and classification.  The proved fallback ordering is computed only on
the branch where the hash-based ordering fails its check. -/
def runPolar (q : Question) (budget : Option Nat) : Outcome × Reference.Stats :=
  let vsF := chooseOrder I D q
  let pbF := problemWith2 I D q vsF
  let pmap := posMap vsF
  let posF : GV → Nat := fun u => pmap.getD u 0
  let lmap := lastMap (pbF.annotate posF)
  let lastF : GV → Nat := fun u => lmap.getD u 0
  let cs := constraintsG2 I D q
  if fastOK pbF (allVars2 I D q) posF lastF then
    Reference.finishRun budget (pbF.run posF lastF budget)
      (fun ops mx => ⟨vsF.length, cs.length, (cs.map G.size).sum, ops, mx, true⟩)
  else
    let vsS := (allVars2 I D q).dedup
    let pbS := problemWith2 I D q vsS
    let posS := slowPos vsS
    let lastS := slowLast pbS posS
    Reference.finishRun budget (pbS.run posS lastS budget)
      (fun ops mx => ⟨vsS.length, cs.length, (cs.map G.size).sum, ops, mx, false⟩)

/-- The search under a counted-work allowance `work` as well as the state allowance. -/
def runPolarW (q : Question) (budget work : Option Nat) : Outcome × Reference.Stats :=
  let vsF := chooseOrder I D q
  let pbF := problemWith2 I D q vsF
  let pmap := posMap vsF
  let posF : GV → Nat := fun u => pmap.getD u 0
  let lmap := lastMap (pbF.annotate posF)
  let lastF : GV → Nat := fun u => lmap.getD u 0
  let cs := constraintsG2 I D q
  if fastOK pbF (allVars2 I D q) posF lastF then
    Reference.finishRun budget (pbF.runW posF lastF budget work)
      (fun ops mx => ⟨vsF.length, cs.length, (cs.map G.size).sum, ops, mx, true⟩)
  else
    let vsS := (allVars2 I D q).dedup
    let pbS := problemWith2 I D q vsS
    let posS := slowPos vsS
    let lastS := slowLast pbS posS
    Reference.finishRun budget (pbS.runW posS lastS budget work)
      (fun ops mx => ⟨vsS.length, cs.length, (cs.map G.size).sum, ops, mx, false⟩)

/-- **The reference evaluator over a decider**, with statistics. -/
def runStats (Q : Query) (budget : Option Nat) : Outcome × Reference.Stats :=
  match Q with
  | .which _ _ =>
      (.unsupported (.unsupportedQuestion "which questions are outside the polar core's \
        supported fragment; some are not partition questions"), ⟨0, 0, 0, 0, 0, false⟩)
  | .polar q =>
      if checkWF I D.wholes then
        if checkQ I D.wholes q then runPolar I D q budget
        else (.unsupported (.outOfScope "question out of scope: unbound variable, undeclared \
          description, undeclared whole, or law call out of range / wrong arity"),
          ⟨0, 0, 0, 0, 0, false⟩)
      else (.unsupported (.malformed "input not well formed: candidate table length, report \
        description out of range, or a constraint / law body out of scope"), ⟨0, 0, 0, 0, 0, false⟩)

/-- **The reference evaluator over a decider.** -/
def run (Q : Query) (budget : Option Nat) : Outcome := (runStats I D Q budget).1

/-- The evaluator under a counted-work allowance as well: the same validation, the work-bounded
search. -/
def runWStats (Q : Query) (budget work : Option Nat) : Outcome × Reference.Stats :=
  match Q with
  | .polar q => if checkWF I D.wholes && checkQ I D.wholes q then runPolarW I D q budget work
      else runStats I D Q budget
  | Q => runStats I D Q budget

end Definitions

/-- **A work allowance only adds stops.** -/
theorem runPolarW_verdict {I : InputA} {D : Decider} {q : Question} {budget work : Option Nat}
    {v : Verdict} (h : (runPolarW I D q budget work).1 = .verdict v) :
    (runPolar I D q budget).1 = .verdict v := by
  unfold runPolarW at h
  unfold runPolar
  simp only at h ⊢
  split at h
  · rename_i hf
    rw [ite_eq_left hf]
    obtain ⟨F, S, ops, mx, hr, hv⟩ := Reference.finishRun_verdict (Prod.ext_iff.mpr ⟨h, rfl⟩ :
      Reference.finishRun budget _ _ = (.verdict v, _))
    rw [Problem.runW_done hr]
    simp [Reference.finishRun, hv]
  · rename_i hf
    rw [ite_eq_right hf]
    obtain ⟨F, S, ops, mx, hr, hv⟩ := Reference.finishRun_verdict (Prod.ext_iff.mpr ⟨h, rfl⟩ :
      Reference.finishRun budget _ _ = (.verdict v, _))
    rw [Problem.runW_done hr]
    simp [Reference.finishRun, hv]

theorem runWStats_verdict {I : InputA} {D : Decider} {q : Question} {budget work : Option Nat}
    {v : Verdict} (h : (runWStats I D (.polar q) budget work).1 = .verdict v) :
    run I D (.polar q) budget = .verdict v := by
  simp only [runWStats] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    simp only [run, runStats, hc.1, hc.2, ite_true]
    exact runPolarW_verdict h
  · exact h

/-! ## Correctness of the grounding -/

section Correctness
variable (I : InputA) (D : Decider)

theorem reportG_correct {w : GV → Nat} (hw : I.InDom w) (r : Report) :
    (reportG I r).eval w = true ↔ reportHolds (decode w) r (I.policyOf r.source) := by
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
    (∀ g ∈ existList I, g.eval w = true) ↔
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

/-- Every constraint mentions only allowed variables or the output variable. -/
theorem constraintsG_vars (q : Question) :
    ∀ c ∈ constraintsG I D q, ∀ u ∈ c.vars, Allowed I u ∨ u = .ans := by
  intro c hc u hu
  simp only [constraintsG, List.mem_cons, List.mem_append, List.mem_map] at hc
  rcases hc with rfl | ((hc | ⟨φ, _, rfl⟩) | ⟨r, _, rfl⟩)
  · simp only [ansG, G.vars, List.mem_append, List.mem_singleton] at hu
    rcases hu with ((rfl | hu) | (rfl | hu) | (rfl | hu))
    · exact Or.inr rfl
    · rcases vars_mkAnd _ _ u hu with h | h
      · exact Or.inl (compile_vars I D _ _ _ u h)
      · exact Or.inl (compile_vars I D _ _ _ u h)
    · exact Or.inr rfl
    · rcases vars_mkAnd _ _ u hu with h | h
      · exact Or.inl (compile_vars I D _ _ _ u h)
      · exact Or.inl (compile_vars I D _ _ _ u (vars_mkNot _ u h))
    · exact Or.inr rfl
    · exact Or.inl (compile_vars I D _ _ _ u (vars_mkNot _ u hu))
  · simp only [existList, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨d, _, b, _, rfl⟩ := hc
    rcases vars_mkOr _ _ u hu with h | h
    · exact Or.inl (mkIn_ref_allowed I _ _ u (vars_mkNot _ u h))
    · simp only [G.vars, List.mem_singleton] at h; subst h; exact Or.inl trivial
  · exact Or.inl (compile_vars I D _ _ _ u hu)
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
    ansG (compile I D I.laws [] q.presup) (compile I D I.laws [] q.body) ∈ constraintsG I D q := by
  simp [constraintsG]

theorem mem_cG_exist (q : Question) {g : G} (h : g ∈ existList I) : g ∈ constraintsG I D q :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem mem_cG_cons (q : Question) {φ : Fml} (h : φ ∈ I.constraints) :
    compile I D I.laws [] φ ∈ constraintsG I D q :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h)))

theorem mem_cG_rep (q : Question) {r : Report} (h : r ∈ I.reports) :
    reportG I r ∈ constraintsG I D q :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem h))

/-- Force undeclared descriptions to code `0` (non-denoting). -/
def normalize (w : GV → Nat) : GV → Nat
  | .ref d => if d < I.nDesc then w (.ref d) else 0
  | u => w u

theorem normalize_agree (w : GV → Nat) {u : GV} (hu : Allowed I u ∨ u = .ans) :
    normalize I w u = w u := by
  rcases hu with hu | rfl
  · cases u with
    | ref d => simp only [Allowed] at hu; simp [normalize, hu]
    | ex b => rfl
    | val a b => rfl
    | ans => exact absurd hu id
    | aux k => exact absurd hu id
  · rfl

/-- **Bridge: ground solutions ↔ admissible interpretations with a given answer.** -/
theorem ground_iff_semantic {A : Atoms} (hD : D.Decides A) (q : Question) (vs : List GV)
    (hvs : ∀ u ∈ allVars I D q, u ∈ vs) (a : Ans) :
    (∃ w, (∀ u ∈ vs, w u ∈ gdom I u) ∧ (∀ c ∈ constraintsG I D q, c.eval w = true) ∧
        w .ans = a.code) ↔ PossibleAnsA A I q a := by
  have hrefv : ∀ d < I.nDesc, GV.ref d ∈ vs := fun d hd =>
    hvs _ (by simp [allVars, refVars, hd])
  constructor
  · rintro ⟨w, hdom, hcs, hans⟩
    let w' := normalize I w
    have hag : ∀ c ∈ constraintsG I D q, c.eval w' = c.eval w := fun c hc' =>
      eval_congr c (fun u hu => normalize_agree I w (constraintsG_vars I D q c hc' u hu))
    have hcs' : ∀ c ∈ constraintsG I D q, c.eval w' = true := fun c hc' =>
      (hag c hc').trans (hcs c hc')
    have hw' : I.InDom w' := by
      intro d
      by_cases hd : d < I.nDesc
      · simp only [w', normalize, hd, ite_true]; exact hdom _ (hrefv d hd)
      · simp [w', normalize, hd, InputA.refDom, InputA.candOf, codeOpt]
    refine ⟨decode w', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro d
      have := hw' d
      simp only [InputA.refDom, List.mem_map] at this
      obtain ⟨o, ho, he⟩ := this
      simp only [decode, ← he, decOpt_codeOpt]; exact ho
    · exact (existList_correct I hw').mp (fun g hg => hcs' g (mem_cG_exist I D q hg))
    · intro c hcin
      exact (compile_correct I hD hw' _ _ c).mp (hcs' _ (mem_cG_cons I D q hcin))
    · intro r hr
      exact (reportG_correct I hw' r).mp (hcs' _ (mem_cG_rep I D q hr))
    · have hansdom : w' .ans ∈ [0, 1, 2] := hdom .ans (hvs _ (by simp [allVars]))
      have := (ansG_correct w' _ _ hansdom).mp (hcs' _ (mem_cG_ans I D q))
      have hans' : w' .ans = a.code := hans
      rw [hans'] at this
      have e := Ans.code_injective this
      rw [e]
      simp only [answerOfA]
      rw [← compile_correct I hD hw' _ _ q.presup, ← compile_correct I hD hw' _ _ q.body]
      cases (compile I D I.laws [] q.presup).eval w' <;>
        cases (compile I D I.laws [] q.body).eval w' <;> simp
  · rintro ⟨W, hW, hans⟩
    let w := encode W a.code
    have hdecw : decode w = W := decode_encode W a.code
    have hw : I.InDom w := by
      intro d; simp only [w, encode, InputA.refDom]; exact List.mem_map_of_mem (hW.dom d)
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
        rw [ansG_correct w _ _ hansdom]
        have e1 := compile_correct I hD hw I.laws [] q.presup
        have e2 := compile_correct I hD hw I.laws [] q.body
        rw [hdecw] at e1 e2
        have hA : (if (compile I D I.laws [] q.presup).eval w = true then
            (if (compile I D I.laws [] q.body).eval w = true then Ans.yes else Ans.no)
            else Ans.inapplicable) = a := by
          rw [← hans]; unfold answerOfA
          by_cases h1 : fsemA A I.nDesc W I.laws [] q.presup <;>
            by_cases h2 : fsemA A I.nDesc W I.laws [] q.body <;> simp [h1, h2, e1, e2]
        exact congrArg Ans.code hA.symm
      · exact (existList_correct I hw).mpr (by rw [hdecw]; exact hW.exist) c hc'
      · exact (compile_correct I hD hw _ _ φ).mpr (by rw [hdecw]; exact hW.cons φ hφ)
      · exact (reportG_correct I hw r).mpr (by rw [hdecw]; exact hW.rep r hr)

/-! ### Correctness of the accumulator-chain form -/

theorem body_eval (q : Question) {o : Bool} {gs : List G} (h : bodyParts I D q = some (o, gs))
    (w : GV → Nat) :
    (compile I D I.laws [] q.body).eval w = Chain.accB o (Chain.unitB o) (gs.map (·.eval w)) := by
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

theorem bodyParts_vars (q : Question) {o : Bool} {gs : List G} (h : bodyParts I D q = some (o, gs)) :
    ∀ g ∈ gs, ∀ u ∈ g.vars, Allowed I u := by
  unfold bodyParts at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro g hg u hu
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨x, _, rfl⟩ := hg
    rcases vars_mkAnd _ _ u hu with h | h
    · exact compile_vars I D _ _ _ u h
    · exact compile_vars I D _ _ _ u h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro g hg u hu
    simp only [List.mem_map, List.mem_range] at hg
    obtain ⟨x, _, rfl⟩ := hg
    rcases vars_mkOr _ _ u hu with h | h
    · exact compile_vars I D _ _ _ u (vars_mkNot _ u h)
    · exact compile_vars I D _ _ _ u h
  · cases h

theorem not_aux_of_allowed {u : GV} (h : Allowed I u ∨ u = .ans) (j : Nat) : u ≠ .aux j := by
  rintro rfl; rcases h with h | h
  · exact h
  · cases h

theorem restG_vars : ∀ c ∈ restG I D, ∀ u ∈ c.vars, Allowed I u ∨ u = .ans := by
  intro c hc u hu
  exact constraintsG_vars I D ⟨.tt, .tt⟩ c (List.mem_cons_of_mem _ hc) u hu

/-- **Bridge for the solved constraints**: ground solutions of the (possibly chained)
constraints ↔ admissible interpretations with the given answer. -/
theorem ground2_iff_semantic {A : Atoms} (hD : D.Decides A) (q : Question) (vs : List GV)
    (hvs : ∀ u ∈ allVars2 I D q, u ∈ vs) (a : Ans) :
    (∃ w, (∀ u ∈ vs, w u ∈ gdom I u) ∧ (∀ c ∈ constraintsG2 I D q, c.eval w = true) ∧
        w .ans = a.code) ↔ PossibleAnsA A I q a := by
  have hvs1 : ∀ u ∈ allVars I D q, u ∈ vs := by
    intro u hu
    apply hvs
    simp only [allVars, allVars2, List.mem_cons, List.mem_append] at hu ⊢
    rcases hu with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr h)
  rw [← ground_iff_semantic I D hD q vs hvs1 a]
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
        apply chain_equiv vs (gdom I) (fun j => rfl) o0 _ _ _ (restG I D) hne'
        · intro u hu j
          exact not_aux_of_allowed I (Or.inl (compile_vars I D _ _ _ u hu)) j
        · intro g hg u hu j
          exact not_aux_of_allowed I
            (Or.inl (bodyParts_vars I D q hbp g (List.mem_filter.mp hg).1 u hu)) j
        · intro c hc' u hu j
          exact not_aux_of_allowed I (restG_vars I D c hc' u hu) j
        · intro w
          rw [body_eval I D q hbp w, parts_filter]
    · cases hcp

theorem allVars2_cover (q : Question) :
    ∀ c ∈ constraintsG2 I D q, ∀ u ∈ c.vars, u ∈ allVars2 I D q := by
  intro c hc u hu
  simp only [allVars2, List.mem_cons, List.mem_append, List.mem_flatMap]
  exact Or.inr (Or.inl (Or.inl ⟨c, hc, hu⟩))

end Correctness

/-! ## End-to-end -/

/-- Correctness of `Supplied.runPolar` for one chosen ordering. -/
theorem runPolar_ordering (I : InputA) (D : Decider) {A : Atoms} (hD : D.Decides A) (q : Question)
    (vs : List GV) (hvs : ∀ u ∈ allVars2 I D q, u ∈ vs) {pos lastPos : GV → Nat}
    (hp : (problemWith2 I D q vs).PosOK pos lastPos) {budget F S ops mx}
    (h : (problemWith2 I D q vs).run pos lastPos budget = .done F S ops mx) :
    Verdict.ofPoss (Reference.possOf F S) = semanticAnswerA A I q := by
  rw [semanticAnswerA]
  congr 1
  have key : ∀ a, (Reference.possOf F S).has a = (possSemA A I q).has a := by
    intro a
    rw [Bool.eq_iff_iff, Reference.possOf_has hp h rfl (hvs _ (by simp [allVars2])) a,
      possSemA_has]
    exact ground2_iff_semantic I D hD q vs hvs a
  have k1 := key .yes; have k2 := key .no; have k3 := key .inapplicable
  simp only [Poss.has] at k1 k2 k3
  cases h' : Reference.possOf F S; cases h'' : possSemA A I q
  simp_all

/-- Correctness of the solving stage: every verdict of `runPolar`, under any budget, is the
semantic verdict. -/
theorem runPolar_sound (I : InputA) (D : Decider) {A : Atoms} (hD : D.Decides A) (q : Question)
    (budget : Option Nat) (v : Verdict) (h : (runPolar I D q budget).1 = .verdict v) :
    v = semanticAnswerA A I q := by
  simp only [runPolar] at h
  split at h
  · rename_i hfast
    obtain ⟨F, S, ops, mx, hres, rfl⟩ := Reference.finishRun_fst_verdict h
    exact runPolar_ordering I D hD q _ (fastOK_cover hfast)
      (posOK_of_fastOK hfast (allVars2_cover I D q)) hres
  · obtain ⟨F, S, ops, mx, hres, rfl⟩ := Reference.finishRun_fst_verdict h
    exact runPolar_ordering I D hD q _ (fun u hu => List.mem_dedup.mpr hu)
      (posOK_slow _ (List.nodup_dedup _) _ _ _
        (fun c hc' u hu => List.mem_dedup.mpr (allVars2_cover I D q c hc' u hu))) hres

/-- Without a budget the solving stage always returns a verdict. -/
theorem runPolar_complete (I : InputA) (D : Decider) (q : Question) :
    ∃ v, (runPolar I D q none).1 = .verdict v := by
  simp only [runPolar]
  split
  · obtain ⟨F, S, ops', mx, h⟩ := problem_run_none_done (problemWith2 I D q _) _ _
    rw [h]; exact ⟨_, rfl⟩
  · obtain ⟨F, S, ops', mx, h⟩ := problem_run_none_done (problemWith2 I D q _) _ _
    rw [h]; exact ⟨_, rfl⟩

/-- The solving stage never refuses: it returns a verdict or stops at its budget. -/
theorem runPolar_not_unsupported (I : InputA) (D : Decider) (q : Question) (budget : Option Nat)
    (r : Reason) : (runPolar I D q budget).1 ≠ .unsupported r := by
  simp only [runPolar]
  split
  · exact Reference.finishRun_not_unsupported _ _ _ _
  · exact Reference.finishRun_not_unsupported _ _ _ _

/-- **End-to-end soundness.**  Whatever budget is used, any verdict returned for a polar question
is the semantic verdict under every supplier the decider decides. -/
theorem run_sound (I : InputA) (D : Decider) {A : Atoms} (hD : D.Decides A) (q : Question)
    (budget : Option Nat) (v : Verdict) (h : run I D (.polar q) budget = .verdict v) :
    v = semanticAnswerA A I q := by
  simp only [run, runStats] at h
  split at h
  · split at h
    · exact runPolar_sound I D hD q budget v h
    · simp at h
  · simp at h

/-- **End-to-end completeness.**  Without a budget, every well-formed input and in-scope polar
question receive a verdict. -/
theorem run_complete (I : InputA) (D : Decider) (q : Question) (hwf : checkWF I D.wholes = true)
    (hq : checkQ I D.wholes q = true) : ∃ v, run I D (.polar q) none = .verdict v := by
  simp only [run, runStats, hwf, hq, ite_true]
  exact runPolar_complete I D q

/-- **The reference evaluator over a certified supplier returns the semantic verdict.** -/
theorem run_eq_semanticAnswerA (I : InputA) (D : Decider) {A : Atoms} (hD : D.Decides A)
    (q : Question) (hwf : checkWF I D.wholes = true) (hq : checkQ I D.wholes q = true) :
    run I D (.polar q) none = .verdict (semanticAnswerA A I q) := by
  obtain ⟨v, hv⟩ := run_complete I D q hwf hq
  rw [hv, run_sound I D hD q none v hv]

/-- Budgeted form: whatever the budget, the outcome is the semantic verdict or `exhausted`. -/
theorem run_budget_cases (I : InputA) (D : Decider) {A : Atoms} (hD : D.Decides A) (q : Question)
    (hwf : checkWF I D.wholes = true) (hq : checkQ I D.wholes q = true) (b : Option Nat) :
    run I D (.polar q) b = .verdict (semanticAnswerA A I q) ∨
      ∃ k i, run I D (.polar q) b = .exhausted k i := by
  cases h : run I D (.polar q) b with
  | verdict v => exact Or.inl (by rw [run_sound I D hD q b v h])
  | unsupported r =>
    exfalso
    simp only [run, runStats, hwf, hq, ite_true] at h
    exact runPolar_not_unsupported I D q b r h
  | exhausted k i => exact Or.inr ⟨k, i, rfl⟩

/-- **The refusal reasons are distinct.**  A `which` question is refused as an unsupported kind
of question; an input that is not well formed as malformed; a well-formed input with a question
outside its vocabulary as out of scope. -/
theorem run_which_reason (I : InputA) (D : Decider) (κ p : Fml) (b : Option Nat) :
    ∃ s, run I D (.which κ p) b = .unsupported (.unsupportedQuestion s) := ⟨_, rfl⟩

theorem run_malformed_reason (I : InputA) (D : Decider) (q : Question) (b : Option Nat)
    (h : checkWF I D.wholes = false) : ∃ s, run I D (.polar q) b = .unsupported (.malformed s) := by
  simp only [run, runStats, h]; exact ⟨_, rfl⟩

theorem run_outOfScope_reason (I : InputA) (D : Decider) (q : Question) (b : Option Nat)
    (hwf : checkWF I D.wholes = true) (h : checkQ I D.wholes q = false) :
    ∃ s, run I D (.polar q) b = .unsupported (.outOfScope s) := by
  simp only [run, runStats, hwf, h]; exact ⟨_, rfl⟩

/-! ## Atom tables -/

/-- **The reference evaluator over an atom table**: the table is admitted first; a table with an
entry outside its declared wholes is refused as malformed, never repaired. -/
def runTable (I : InputA) (T : AtomTable) (Q : Query) (budget : Option Nat) : Outcome :=
  if T.problems.isEmpty then run I T.decider Q budget
  else .unsupported (.malformed "atom table: an entry names a whole outside the declared wholes")

/-- A table that fails admission is refused, for every question. -/
theorem runTable_malformed (I : InputA) (T : AtomTable) (Q : Query) (budget : Option Nat)
    (h : ¬ T.InVocabulary) : ∃ s, runTable I T Q budget = .unsupported (.malformed s) := by
  have : T.problems.isEmpty = false := by
    cases e : T.problems.isEmpty
    · rfl
    · exact absurd ((T.problems_eq_nil_iff).1 (List.isEmpty_iff.1 e)) h
  simp only [runTable, this]; exact ⟨_, rfl⟩

/-- Over an admitted atom table the evaluator returns the semantic verdict under the table's
supplier. -/
theorem runTable_eq_semanticAnswerA (I : InputA) (T : AtomTable) (q : Question)
    (hT : T.InVocabulary) (hwf : checkWF I T.wholes = true) (hq : checkQ I T.wholes q = true) :
    runTable I T (.polar q) none = .verdict (semanticAnswerA T.toAtoms I q) := by
  have : T.problems.isEmpty = true := List.isEmpty_iff.2 ((T.problems_eq_nil_iff).2 hT)
  simp only [runTable, this, ite_true]
  exact run_eq_semanticAnswerA I T.decider T.decides q hwf hq

end Supplied
end Cascade
