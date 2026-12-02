import Inquiry.Basic
import Cascade.Answer.Field

/-!
# Inquiry.Schema — proposed observations, the answer–outcome field, and discrimination

**Observation schema** (`Obs`).  Supplied from *outside* the theory (a consumer, an inspector's
method, an instrument description).  It declares finitely many outcomes `0 … outs.length-1` and,
for each outcome `o`, a formula `outs[o]` meaning *"in this interpretation, `o` is a
possible result of performing the observation"*.  The relation is **set-valued**: an
interpretation may predict several outcomes (unreliable / underspecified instrument), exactly one
(deterministic), or none (the schema says the observation cannot be performed / has no modeled
result there).  The theory does not represent whether the observation can actually be performed,
whether the declared outcomes are physically exhaustive, or whether the formulas are physically
right: those are the supplier's obligations.

**A schema is a proposal, never an observation.**  Nothing in this file restricts the admissible
family of the input.  Everything is *hypothetical conditioning*: "were outcome `o` supplied and
accepted as accurate, which answers would remain possible?"

**Field.**  `Field I q m a o` — some admissible interpretation answers `a` to `q` *and* predicts
outcome `o` of `m`.  This joint relation is not determined by the verdict of `q`
(`Inquiry.Examples.same_verdict_different_field`).  The verdict's possible-answer set is recovered
as a projection when the schema is total on the family (`poss_of_total`), and *exactly* for the
trivial schema (`trivialObs`).

**Discrimination guarantees** (`Analysis`): for a schema relative to a question,
* `someSplit` — some feasible outcome would exclude some currently possible answer;
* `allReduce` — every feasible outcome would exclude at least one possible answer;
* `allResolve` — after every feasible outcome at most one answer remains;
* `covers` — every currently possible answer survives under some outcome (projection law);
each proved equivalent to its semantic statement (`analysis_sound`).
-/

namespace Inquiry
open Cascade

/-- A proposed observation schema. -/
structure Obs where
  name : String
  outs : List Fml
  deriving Repr, Inhabited

/-- The formula of outcome `o` (`ff` when out of range). -/
def Obs.out (m : Obs) (o : Nat) : Fml := m.outs.getD o .ff

/-- In interpretation `W`, outcome `o` is a predicted possible result of observation `m`. -/
def Obs.Predicts (I : Input) (m : Obs) (W : World) (o : Nat) : Prop :=
  o < m.outs.length ∧ fsem I W I.laws [] (m.out o)

/-- **The answer–outcome field.** -/
def Field (I : Input) (q : Question) (m : Obs) (a : Ans) (o : Nat) : Prop :=
  ∃ W, Admissible I W ∧ answerOf I q W = a ∧ m.Predicts I W o

/-- Outcome `o` is predicted by some admissible interpretation. -/
def Feasible (I : Input) (m : Obs) (o : Nat) : Prop :=
  ∃ W, Admissible I W ∧ m.Predicts I W o

theorem feasible_iff_field (I : Input) (q : Question) (m : Obs) (o : Nat) :
    Feasible I m o ↔ ∃ a, Field I q m a o :=
  ⟨fun ⟨W, h1, h2⟩ => ⟨_, W, h1, rfl, h2⟩, fun ⟨_, W, h1, _, h2⟩ => ⟨W, h1, h2⟩⟩

theorem field_possible {I : Input} {q : Question} {m : Obs} {a : Ans} {o : Nat}
    (h : Field I q m a o) : PossibleAns I q a :=
  let ⟨W, h1, h2, _⟩ := h; ⟨W, h1, h2⟩

/-- **The answer–outcome field is an answer field**: that of the pair (answer, predicted outcome)
over the admissible interpretations with each of their predicted outcomes. -/
theorem field_iff_answerField (I : Input) (q : Question) (m : Obs) (a : Ans) (o : Nat) :
    Field I q m a o ↔
      (a, o) ∈ Cascade.Answer.Field {p : World × Nat | Admissible I p.1 ∧ m.Predicts I p.1 p.2}
        (fun p => (answerOf I q p.1, p.2)) := by
  rw [Cascade.Answer.Field.mem_iff]
  constructor
  · rintro ⟨W, h1, h2, h3⟩
    exact ⟨(W, o), ⟨h1, h3⟩, by rw [h2]⟩
  · rintro ⟨⟨W, o'⟩, ⟨h1, h3⟩, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨h2, rfl⟩ := he
    exact ⟨W, h1, h2, h3⟩

/-- The schema predicts at least one outcome in every admissible interpretation. -/
def Total (I : Input) (m : Obs) : Prop := ∀ W, Admissible I W → ∃ o, m.Predicts I W o

/-- **Projection law.**  For a total schema the possible-answer set of `q` is the union of the
outcome slices. -/
theorem poss_of_total {I : Input} {q : Question} {m : Obs} (ht : Total I m) (a : Ans) :
    PossibleAns I q a ↔ ∃ o, Field I q m a o := by
  constructor
  · rintro ⟨W, hW, ha⟩
    obtain ⟨o, ho⟩ := ht W hW
    exact ⟨o, W, hW, ha, ho⟩
  · rintro ⟨o, h⟩; exact field_possible h

/-- The trivial schema (one outcome, always predicted). -/
def trivialObs : Obs := ⟨"trivial", [.tt]⟩

theorem field_trivial_iff (I : Input) (q : Question) (a : Ans) :
    Field I q trivialObs a 0 ↔ PossibleAns I q a := by
  constructor
  · exact field_possible
  · rintro ⟨W, hW, ha⟩
    refine ⟨W, hW, ha, by decide, ?_⟩
    show fsem I W I.laws [] .tt
    rw [fsem]; trivial

/-- Field slices are possible answers of the conditioned input. -/
theorem field_iff_cond (I : Input) (q : Question) (m : Obs) (a : Ans) {o : Nat}
    (ho : o < m.outs.length) : Field I q m a o ↔ PossibleAns (cond I (m.out o)) q a := by
  rw [possibleAns_cond_iff]
  constructor
  · rintro ⟨W, h1, h2, _, h3⟩; exact ⟨W, h1, h3, h2⟩
  · rintro ⟨W, h1, h3, h2⟩; exact ⟨W, h1, h2, ho, h3⟩

/-! ## Executable slices -/

/-- Possible-answer set of a procedure outcome (`⊥` for non-verdicts; used only when all are
verdicts). -/
def outPoss : Outcome → Poss
  | .verdict v => v.poss
  | _ => ⟨false, false, false⟩

def isVerdict : Outcome → Bool
  | .verdict _ => true
  | _ => false

/-- A polar solver. -/
abbrev Solver := Input → Question → Option Nat → Outcome

/-- A solver is *sound* if every verdict it returns on validated input and a supported question is
the declarative semantic answer.  (No completeness is assumed.) -/
def Solver.Sound (σ : Solver) : Prop :=
  ∀ I q b v, I.checkWF = true → I.checkQ q = true → σ I q b = .verdict v → v = semanticAnswer I q

/-- The core polar procedure `Reference.runPolar`, without re-validation. -/
def polarSolver : Solver := fun I q b => (Reference.runPolar I q b).1

theorem polarSolver_sound : polarSolver.Sound := fun I q b v hwf hq h =>
  Reference.run_sound I q b v ((run_eq_runPolar I q b hwf hq).trans h)

/-- Run the question on every hypothetical outcome slice.  Caller has validated `I` once. -/
def slices (σ : Solver) (I : Input) (q : Question) (m : Obs) (b : Option Nat) :
    List (Nat × Outcome) :=
  (List.range m.outs.length).map fun o => (o, σ (cond I (m.out o)) q b)

/-- Preconditions under which slices are meaningful (all executable, none mentions answers). -/
def Ready (I : Input) (q : Question) (m : Obs) : Prop :=
  I.checkWF = true ∧ I.checkQ q = true ∧ scopeOK I m.outs = true

theorem scope_out {I : Input} {m : Obs} (hs : scopeOK I m.outs = true) (o : Nat) :
    I.fmlOK I.laws.length 0 (m.out o) = true := by
  unfold Obs.out
  by_cases ho : o < m.outs.length
  · rw [← List.getElem_eq_getD .ff (h := ho)]
    exact List.all_eq_true.mp hs _ (List.getElem_mem ho)
  · simp only [List.getD, List.getElem?_eq_none (by omega : m.outs.length ≤ o), Option.getD_none]; rfl

/-- The reference evaluator on a conditioned input equals the slice computation. -/
theorem run_cond_eq {I : Input} {q : Question} {m : Obs} (hr : Ready I q m) (o : Nat)
    (b : Option Nat) :
    Reference.run (cond I (m.out o)) (.polar q) b = (Reference.runPolar (cond I (m.out o)) q b).1 := by
  obtain ⟨hwf, hq, hs⟩ := hr
  apply run_eq_runPolar
  · rw [checkWF_cond, hwf, scope_out hs o]; rfl
  · exact (checkQ_condAll I [m.out o] q).trans hq

/-- **Slice soundness.**  A verdict computed for outcome `o` has exactly the answers of the field
slice at `o`. -/
theorem ready_cond {I : Input} {q : Question} {m : Obs} (hr : Ready I q m) (o : Nat) :
    (cond I (m.out o)).checkWF = true ∧ (cond I (m.out o)).checkQ q = true :=
  ⟨by rw [checkWF_cond, hr.1, scope_out hr.2.2 o]; rfl, (checkQ_condAll I [m.out o] q).trans hr.2.1⟩

theorem slice_sound {σ : Solver} (hσ : σ.Sound) {I : Input} {q : Question} {m : Obs}
    (hr : Ready I q m) {b : Option Nat}
    {o : Nat} (ho : o < m.outs.length) {v : Verdict}
    (hv : σ (cond I (m.out o)) q b = .verdict v) (a : Ans) :
    v.poss.has a = true ↔ Field I q m a o := by
  have h := hσ _ q b v (ready_cond hr o).1 (ready_cond hr o).2 hv
  rw [h, semanticAnswer_poss_has, field_iff_cond I q m a ho]

/-- Without a budget every slice is a verdict. -/
theorem slices_complete {I : Input} {q : Question} {m : Obs} (hr : Ready I q m) (o : Nat) :
    ∃ v, (Reference.runPolar (cond I (m.out o)) q none).1 = .verdict v := by
  have hwf : (cond I (m.out o)).checkWF = true := by
    rw [checkWF_cond, hr.1, scope_out hr.2.2 o]; rfl
  have hq : (cond I (m.out o)).checkQ q = true := (checkQ_condAll I [m.out o] q).trans hr.2.1
  obtain ⟨v, hv⟩ := Reference.run_complete _ q hwf hq
  exact ⟨v, (run_cond_eq hr o none).symm.trans hv⟩

/-! ## Discrimination analysis -/

def _root_.Cascade.Poss.any (p : Poss) : Bool := p.yes || p.no || p.inap

theorem Poss.any_iff (p : Poss) : p.any = true ↔ ∃ a, p.has a = true := by
  constructor
  · intro h
    rcases p with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all [Poss.any]
    all_goals first | exact ⟨.yes, rfl⟩ | exact ⟨.no, rfl⟩ | exact ⟨.inapplicable, rfl⟩
  · rintro ⟨a, ha⟩
    rcases p with ⟨_ | _, _ | _, _ | _⟩ <;> cases a <;> simp_all [Poss.any, Poss.has]

/-- What a schema would do for a question, computed from the base verdict and the slices. -/
structure Analysis where
  name : String
  base : Poss
  perOutcome : List (Nat × Outcome)
  allComputed : Bool
  feasible : List Nat
  someSplit : Bool
  allReduce : Bool
  allResolve : Bool
  covers : Bool
  /-- worst case, over feasible outcomes, of the number of answers left (objective for ranking) -/
  worst : Nat
  deriving Repr

def unionPoss (ps : List Poss) : Poss :=
  ⟨ps.any (·.yes), ps.any (·.no), ps.any (·.inap)⟩

theorem unionPoss_has (ps : List Poss) (a : Ans) :
    (unionPoss ps).has a = true ↔ ∃ p ∈ ps, p.has a = true := by
  cases a <;> simp [unionPoss, Poss.has]

def analyze (base : Poss) (m : Obs) (sl : List (Nat × Outcome)) : Analysis :=
  let ps := sl.map (fun e => outPoss e.2)
  { name := m.name, base := base, perOutcome := sl
    allComputed := sl.all (fun e => isVerdict e.2)
    feasible := (sl.filter (fun e => (outPoss e.2).any)).map Prod.fst
    someSplit := sl.any (fun e => (outPoss e.2).any && !(base.le (outPoss e.2)))
    allReduce := sl.all (fun e => !(outPoss e.2).any || !(base.le (outPoss e.2)))
    allResolve := sl.all (fun e => decide ((outPoss e.2).card ≤ 1))
    covers := base.le (unionPoss ps)
    worst := (sl.map (fun e => (outPoss e.2).card)).foldl max 0 }

/-- Analyze one schema (validated input assumed). -/
def analyzeObs (σ : Solver) (I : Input) (q : Question) (m : Obs) (b : Option Nat) (base : Poss) :
    Analysis :=
  analyze base m (slices σ I q m b)

/-- Semantic meaning of every computed slice. -/
theorem slices_poss {σ : Solver} (hσ : σ.Sound) {I : Input} {q : Question} {m : Obs}
    (hr : Ready I q m) {b : Option Nat}
    (hall : (slices σ I q m b).all (fun e => isVerdict e.2) = true) {o : Nat}
    (ho : o < m.outs.length) (a : Ans) :
    (outPoss (σ (cond I (m.out o)) q b)).has a = true ↔ Field I q m a o := by
  have hmem : (o, σ (cond I (m.out o)) q b) ∈ slices σ I q m b :=
    List.mem_map.mpr ⟨o, List.mem_range.mpr ho, rfl⟩
  have hv := List.all_eq_true.mp hall _ hmem
  revert hv
  cases e : σ (cond I (m.out o)) q b with
  | verdict v => intro _; exact slice_sound hσ hr ho e a
  | unsupported r => intro hv; simp [isVerdict] at hv
  | exhausted k i => intro hv; simp [isVerdict] at hv

/-- **Discrimination soundness.**  When the base verdict and every slice were computed, each
reported guarantee holds exactly when its semantic statement does. -/
theorem analysis_sound {σ : Solver} (hσ : σ.Sound) {I : Input} {q : Question} {m : Obs}
    (hr : Ready I q m) {b : Option Nat}
    {base : Poss} (hbase : ∀ a, base.has a = true ↔ PossibleAns I q a)
    (hall : (analyzeObs σ I q m b base).allComputed = true) :
    let A := analyzeObs σ I q m b base
    (A.someSplit = true ↔ ∃ o, Feasible I m o ∧ ∃ a, PossibleAns I q a ∧ ¬ Field I q m a o) ∧
    (A.allReduce = true ↔ ∀ o, Feasible I m o → ∃ a, PossibleAns I q a ∧ ¬ Field I q m a o) ∧
    (A.allResolve = true ↔ ∀ o a a', Field I q m a o → Field I q m a' o → a = a') ∧
    (A.covers = true ↔ ∀ a, PossibleAns I q a → ∃ o, Field I q m a o) := by
  intro A
  have hall' : (slices σ I q m b).all (fun e => isVerdict e.2) = true := hall
  have key := fun {o} (ho : o < m.outs.length) a => slices_poss hσ hr hall' ho a
  -- outcomes outside the declared range are never predicted
  have hout : ∀ o a, Field I q m a o → o < m.outs.length := fun o a ⟨_, _, _, h, _⟩ => h
  have hfeas : ∀ o (ho : o < m.outs.length),
      (outPoss (σ (cond I (m.out o)) q b)).any = true ↔ Feasible I m o := by
    intro o ho
    rw [Poss.any_iff, feasible_iff_field I q m o]
    exact exists_congr fun a => key ho a
  have hle : ∀ o (ho : o < m.outs.length),
      base.le (outPoss (σ (cond I (m.out o)) q b)) = true ↔
        ∀ a, PossibleAns I q a → Field I q m a o := by
    intro o ho
    rw [Poss.le_iff]
    exact forall_congr' fun a => by rw [hbase, key ho]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (slices σ I q m b).any _ = true ↔ _
    simp only [slices, List.any_map, List.any_eq_true, List.mem_range, Function.comp_def,
      Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨o, ho, hf, hn⟩
      refine ⟨o, (hfeas o ho).mp hf, ?_⟩
      by_contra hc
      push Not at hc
      exact absurd ((hle o ho).mpr hc) (by simp [hn])
    · rintro ⟨o, hf, a, hpa, hna⟩
      obtain ⟨W, hW, hp⟩ := hf
      have ho := hp.1
      refine ⟨o, ho, (hfeas o ho).mpr ⟨W, hW, hp⟩, ?_⟩
      cases h : base.le (outPoss (σ (cond I (m.out o)) q b))
      · rfl
      · exact absurd ((hle o ho).mp h a hpa) hna
  · show (slices σ I q m b).all _ = true ↔ _
    simp only [slices, List.all_map, List.all_eq_true, List.mem_range, Function.comp_def,
      Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro h o hf
      have ho := hf.choose_spec.2.1
      rcases h o ho with h1 | h1
      · exact absurd ((hfeas o ho).mpr hf) (by simp [h1])
      · by_contra hc
        push Not at hc
        exact absurd ((hle o ho).mpr hc) (by simp [h1])
    · intro h o ho
      by_cases hf : Feasible I m o
      · obtain ⟨a, hpa, hna⟩ := h o hf
        right
        cases e : base.le (outPoss (σ (cond I (m.out o)) q b))
        · rfl
        · exact absurd ((hle o ho).mp e a hpa) hna
      · left
        cases e : (outPoss (σ (cond I (m.out o)) q b)).any
        · rfl
        · exact absurd ((hfeas o ho).mp e) hf
  · show (slices σ I q m b).all _ = true ↔ _
    simp only [slices, List.all_map, List.all_eq_true, List.mem_range, Function.comp_def,
      decide_eq_true_eq]
    constructor
    · intro h o a a' h1 h2
      have ho := hout o a h1
      exact (Poss.card_le_one_iff _).mp (h o ho) a a' ((key ho a).mpr h1) ((key ho a').mpr h2)
    · intro h o ho
      exact (Poss.card_le_one_iff _).mpr fun a a' h1 h2 =>
        h o a a' ((key ho a).mp h1) ((key ho a').mp h2)
  · show base.le (unionPoss _) = true ↔ _
    rw [Poss.le_iff]
    refine forall_congr' fun a => ?_
    rw [hbase, unionPoss_has]
    refine imp_congr_right fun _ => ?_
    simp only [slices, List.map_map, List.mem_map, List.mem_range, Function.comp_def]
    constructor
    · rintro ⟨p, ⟨o, ho, rfl⟩, hp⟩; exact ⟨o, (key ho a).mp hp⟩
    · rintro ⟨o, hf⟩
      have ho := hout o a hf
      exact ⟨_, ⟨o, ho, rfl⟩, (key ho a).mpr hf⟩

end Inquiry
