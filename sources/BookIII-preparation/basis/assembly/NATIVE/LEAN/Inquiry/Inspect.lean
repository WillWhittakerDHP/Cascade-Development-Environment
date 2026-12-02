import Inquiry.Issue

/-!
# Inquiry.Inspect — the integrated inquiry-progress entry point

`inspect I (.polar q) catalogue budget` returns, without changing `Input`, `Query`, `Fml` or
`World`:

1. `verdict` — the guarded outcome of the core procedure (`inspect_verdict_eq_run`: *equal*
   to `Reference.run I (.polar q) none` for **every** input and polar question, malformed and unsupported
   ones included; with a budget, any verdict is the semantic answer, `inspect_verdict_sound`);
2. `needs` — the missing-supply request when the question cannot be interpreted (`Inquiry.Supply`);
3. `relevant` — the descriptions of a computed, checked, sufficient view (`Inquiry.Locality`);
4. per supplied schema: the per-outcome answer slices and discrimination guarantees
   (`inspect_schema_sound`), the world-exclusion probe (does an outcome exclude some admissible
   interpretation at all? — `probe_sound`), and on request the candidate-referent field of chosen
   descriptions per outcome (`refField_sound`), so that a supply can be seen to narrow the answer
   partition, the candidate bearers, neither, or both;
5. a ranking by a *declared* objective: worst case, over feasible outcomes, of the number of
   remaining possible answers (unweighted minimax; no probabilities are assumed).

Nothing here performs an observation or restricts the family.  The only update operation is
`Inquiry.accept`, applied by the caller when an outcome is actually supplied.
-/

namespace Inquiry
open Cascade

/-! ## A local-first sound and complete solver -/

def localSolver : Solver := fun I q b =>
  let s := relevanceSet I q
  match localVerdict I q (memP s) b with
  | some (.verdict v) => .verdict v
  | _ => (Reference.runPolar I q b).1

theorem localSolver_sound : localSolver.Sound := by
  intro I q b v hwf hq h
  unfold localSolver at h
  simp only at h
  split at h
  · rename_i v' e; cases h; exact local_eq_semanticAnswer I q _ b hwf e
  · exact polarSolver_sound I q b v hwf hq h

/-- Without a budget the local procedure never exhausts. -/
theorem localVerdict_none_ne_exhausted (I : Input) (q : Question) (P : GV → Bool) (k i : Nat) :
    localVerdict I q P none ≠ some (.exhausted k i) := by
  unfold localVerdict
  split
  · generalize e : (Reference.runPolar I guardQ none).1 = g
    cases g with
    | verdict v0 =>
      simp only
      split
      · simp
      · have hdone : ∃ F S ops mx, localRun I q P none = .done F S ops mx := by
          unfold localRun
          simp only
          split
          · exact problem_run_none_done _ _ _
          · exact problem_run_none_done _ _ _
        obtain ⟨F, S, ops, mx, h⟩ := hdone
        rw [h]; simp
    | unsupported r => simp
    | exhausted k' i' =>
      exfalso
      unfold Reference.runPolar at e
      simp only at e
      split at e
      · obtain ⟨F, S, ops, mx, h⟩ := problem_run_none_done (Input.problemWith2 I guardQ _) _ _
        rw [h] at e; simp [Reference.finishRun] at e
      · obtain ⟨F, S, ops, mx, h⟩ := problem_run_none_done (Input.problemWith2 I guardQ _) _ _
        rw [h] at e; simp [Reference.finishRun] at e
  · simp

theorem localSolver_complete (I : Input) (q : Question) (hwf : I.checkWF = true)
    (hq : I.checkQ q = true) : ∃ v, localSolver I q none = .verdict v := by
  unfold localSolver
  simp only
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨v, hv⟩ := Reference.run_complete I q hwf hq
    exact ⟨v, by rw [← run_eq_runPolar I q none hwf hq]; exact hv⟩

theorem localSolver_eq (I : Input) (q : Question) (hwf : I.checkWF = true)
    (hq : I.checkQ q = true) : localSolver I q none = Reference.run I (.polar q) none := by
  obtain ⟨v, hv⟩ := localSolver_complete I q hwf hq
  rw [hv, Reference.run_eq_semanticAnswer I q hwf hq, localSolver_sound I q none v hwf hq hv]

/-! ## Probes -/

/-- Does outcome formula `φ` exclude some admissible interpretation? (polar `⟨tt, φ⟩`; the
answer `no` is possible iff some admissible interpretation falsifies `φ`.) -/
def probeQ (φ : Fml) : Question := ⟨.tt, φ⟩

theorem probe_no_iff (I : Input) (φ : Fml) :
    PossibleAns I (probeQ φ) .no ↔ ∃ W, Admissible I W ∧ ¬ fsem I W I.laws [] φ := by
  unfold PossibleAns answerOf probeQ
  refine exists_congr fun W => and_congr_right fun _ => ?_
  have ht : fsem I W I.laws [] .tt := by rw [fsem]; trivial
  simp only [ht, if_true]
  by_cases h : fsem I W I.laws [] φ <;> simp [h]

theorem probe_sound {σ : Solver} (hσ : σ.Sound) {I : Input} {φ : Fml} {b : Option Nat}
    (hwf : I.checkWF = true) (hφ : I.fmlOK I.laws.length 0 φ = true) {v : Verdict}
    (h : σ I (probeQ φ) b = .verdict v) :
    v.poss.has .no = true ↔ ∃ W, Admissible I W ∧ ¬ fsem I W I.laws [] φ := by
  have hq : I.checkQ (probeQ φ) = true := by simp [Input.checkQ, probeQ, Input.fmlOK, hφ]
  rw [hσ I _ b v hwf hq h, semanticAnswer_poss_has, probe_no_iff]

/-- Candidate-referent formula: description `d` has referent option `c`. -/
def refFml (d : Nat) : Option Nat → Fml
  | some x => .refIs (.d d) x
  | none => .not (.denotes (.d d))

theorem fsem_refFml (I : Input) (W : World) (d : Nat) (c : Option Nat) :
    fsem I W I.laws [] (refFml d c) ↔ W.ref d = c := by
  cases c with
  | some x => simp only [refFml]; rw [fsem]; rfl
  | none => simp only [refFml]; rw [fsem, fsem]; simp [Tm.eval]

/-- The candidate-referent field of `d`: for each listed option, can `d` have it? -/
def refField (σ : Solver) (I : Input) (d : Nat) (b : Option Nat) : List (Option Nat × Outcome) :=
  (I.candOf d).map fun c => (c, σ I (probeQ (refFml d c)) b)

theorem probe_yes_iff (I : Input) (φ : Fml) :
    PossibleAns I (probeQ φ) .yes ↔ ∃ W, Admissible I W ∧ fsem I W I.laws [] φ := by
  unfold PossibleAns answerOf probeQ
  refine exists_congr fun W => and_congr_right fun _ => ?_
  have ht : fsem I W I.laws [] .tt := by rw [fsem]; trivial
  simp only [ht, if_true]
  by_cases h : fsem I W I.laws [] φ <;> simp [h]

theorem refField_sound {σ : Solver} (hσ : σ.Sound) {I : Input} {d : Nat} {b : Option Nat}
    (hwf : I.checkWF = true) (hd : d < I.nDesc) {c : Option Nat} {v : Verdict}
    (h : σ I (probeQ (refFml d c)) b = .verdict v) :
    v.poss.has .yes = true ↔ ∃ W, Admissible I W ∧ W.ref d = c := by
  have hq : I.checkQ (probeQ (refFml d c)) = true := by
    cases c <;> simp [Input.checkQ, probeQ, refFml, Input.fmlOK, Input.tmOK, hd]
  rw [hσ I _ b v hwf hq h, semanticAnswer_poss_has, probe_yes_iff]
  exact exists_congr fun W => and_congr_right fun _ => fsem_refFml I W d c

/-! ## The report -/

structure SchemaReport where
  name : String
  needs : List Need
  analysis : Option Analysis
  /-- per outcome: does accepting it exclude some admissible interpretation at all? -/
  excludes : List (Nat × Outcome)
  /-- per outcome: candidate-referent field of each focus description -/
  refFields : List (Nat × List (Nat × List (Option Nat × Outcome)))
  deriving Repr

structure InspectResult where
  verdict : Outcome
  needs : List Need
  relevant : List Nat
  baseRefFields : List (Nat × List (Option Nat × Outcome))
  schemas : List SchemaReport
  ranking : List (String × Nat)
  deriving Repr

def schemaReport (σ : Solver) (I : Input) (q : Question) (base : Option Poss) (focus : List Nat)
    (b : Option Nat) (m : Obs) : SchemaReport :=
  if base.isNone then
    { name := m.name, needs := [], analysis := none, excludes := [], refFields := [] }
  else if scopeOK I m.outs then
    { name := m.name, needs := []
      analysis := base.map (analyzeObs σ I q m b)
      excludes := (List.range m.outs.length).map fun o => (o, σ I (probeQ (m.out o)) b)
      refFields := (List.range m.outs.length).map fun o =>
        (o, focus.map fun d => (d, refField σ (cond I (m.out o)) d b)) }
  else
    { name := m.name, needs := m.outs.flatMap (needs I I.laws.length 0), analysis := none,
      excludes := [], refFields := [] }

def rank (rs : List SchemaReport) : List (String × Nat) :=
  let useful := rs.filterMap fun r => match r.analysis with
    | some A => if A.allComputed && A.someSplit then some (r.name, A.worst) else none
    | none => none
  useful.mergeSort (fun x y => decide (x.2 ≤ y.2))

def inspectPolar (σ : Solver) (I : Input) (q : Question) (cat : List Obs) (focus : List Nat)
    (b : Option Nat) : InspectResult :=
  if I.checkWF then
    if I.checkQ q then
      let v := σ I q b
      let base := if isVerdict v then some (outPoss v) else none
      let focus' := focus.filter (· < I.nDesc)
      let rs := cat.map (schemaReport σ I q base focus' b)
      { verdict := v, needs := [], relevant := relevantDescs I q
        baseRefFields := if base.isSome then focus'.map fun d => (d, refField σ I d b) else []
        schemas := rs, ranking := rank rs }
    else
      { verdict := Reference.run I (.polar q) b, needs := questionNeeds I q, relevant := []
        baseRefFields := [], schemas := [], ranking := [] }
  else
    { verdict := Reference.run I (.polar q) b, needs := [], relevant := [], baseRefFields := [],
      schemas := [], ranking := [] }

def inspect (I : Input) (q : Question) (cat : List Obs) (focus : List Nat) (b : Option Nat) :
    InspectResult :=
  inspectPolar localSolver I q cat focus b

/-! ## Correctness of the report -/

/-- **Agreement with the core procedure.**  For every input and every polar question — well formed
or not, supported or not — the verdict of the inquiry report *is* the outcome of
`Reference.run I (.polar q) none`. -/
theorem inspect_verdict_eq_run (I : Input) (q : Question) (cat : List Obs)
    (focus : List Nat) : (inspect I q cat focus none).verdict = Reference.run I (.polar q) none := by
  unfold inspect inspectPolar
  by_cases hwf : I.checkWF = true
  · rw [if_pos hwf]
    by_cases hq : I.checkQ q = true
    · rw [if_pos hq]; exact localSolver_eq I q hwf hq
    · rw [if_neg hq]
  · rw [if_neg hwf]

/-- With any budget, a verdict in the report is the semantic answer. -/
theorem inspect_verdict_sound (I : Input) (q : Question) (cat : List Obs) (focus : List Nat)
    (b : Option Nat) {v : Verdict} (h : (inspect I q cat focus b).verdict = .verdict v) :
    v = semanticAnswer I q := by
  unfold inspect inspectPolar at h
  by_cases hwf : I.checkWF = true
  · rw [if_pos hwf] at h
    by_cases hq : I.checkQ q = true
    · rw [if_pos hq] at h; exact localSolver_sound I q b v hwf hq h
    · rw [if_neg hq] at h; exact Reference.run_sound I q b v h
  · rw [if_neg hwf] at h; exact Reference.run_sound I q b v h

/-- **Schema soundness.**  Every analysis in the report whose slices were all computed carries
exactly the four semantic guarantees of `analysis_sound` for its schema. -/
theorem inspect_schema_sound (I : Input) (q : Question) (cat : List Obs) (focus : List Nat)
    (b : Option Nat) {r : SchemaReport} (hr : r ∈ (inspect I q cat focus b).schemas)
    {A : Analysis} (hA : r.analysis = some A) (hall : A.allComputed = true) :
    ∃ m ∈ cat, m.name = A.name ∧
      (A.someSplit = true ↔ ∃ o, Feasible I m o ∧ ∃ a, PossibleAns I q a ∧ ¬ Field I q m a o) ∧
      (A.allReduce = true ↔ ∀ o, Feasible I m o → ∃ a, PossibleAns I q a ∧ ¬ Field I q m a o) ∧
      (A.allResolve = true ↔ ∀ o a a', Field I q m a o → Field I q m a' o → a = a') ∧
      (A.covers = true ↔ ∀ a, PossibleAns I q a → ∃ o, Field I q m a o) := by
  unfold inspect inspectPolar at hr
  by_cases hwf : I.checkWF = true
  · rw [if_pos hwf] at hr
    by_cases hq : I.checkQ q = true
    · rw [if_pos hq] at hr
      simp only at hr
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
      by_cases hv : isVerdict (localSolver I q b) = true
      · simp only [hv, if_true] at hA
        unfold schemaReport at hA
        simp only [Option.isNone_some, Bool.false_eq_true, if_false] at hA
        by_cases hs : scopeOK I m.outs = true
        · rw [if_pos hs] at hA
          simp only [Option.map_some, Option.some.injEq] at hA
          subst hA
          have hbase : ∀ a, (outPoss (localSolver I q b)).has a = true ↔ PossibleAns I q a := by
            revert hv
            cases e : localSolver I q b with
            | verdict v =>
              intro _
              rw [outPoss, localSolver_sound I q b v hwf hq e]
              exact semanticAnswer_poss_has I q
            | unsupported _ => simp [isVerdict]
            | exhausted _ _ => simp [isVerdict]
          exact ⟨m, hm, rfl, analysis_sound localSolver_sound ⟨hwf, hq, hs⟩ hbase hall⟩
        · rw [if_neg hs] at hA; cases hA
      · simp only [hv, Bool.false_eq_true, if_false] at hA
        unfold schemaReport at hA
        simp at hA
    · rw [if_neg hq] at hr; cases hr
  · rw [if_neg hwf] at hr; cases hr

/-- With the empty catalogue and no focus descriptions the report carries no schema analyses and no
ranking: only the verdict (and any needs or relevance field). -/
theorem inspect_empty_catalogue (I : Input) (q : Question) (b : Option Nat) :
    (inspect I q [] [] b).schemas = [] ∧ (inspect I q [] [] b).ranking = [] := by
  unfold inspect inspectPolar
  split <;> [split <;> simp [rank]; simp]

/-! ## `which` inquiries -/

/-- The report of a `which` inquiry. -/
structure WhichResult where
  /-- `true`: the polar procedure `Cascade.Reference.run` reports this `which` question as unsupported; the
  fields below answer it by the `which` layer instead. -/
  polarUnsupported : Bool
  /-- per candidate bearer, the outcome of "does this candidate satisfy the question?" -/
  status : List (Nat × Outcome)
  /-- the outcome of "does some candidate satisfy it?" -/
  someAnswer : Outcome
  /-- the family of possible answer sets, when every status is a verdict -/
  family : Option (List (List Nat × Outcome))
  deriving Repr

def inspectWhich (I : Input) (κ p : Fml) (cap : Nat) (b : Option Nat) : Option WhichResult :=
  if I.checkWF && whichOK I κ p then
    let st := whichStatus I κ p b
    let C := (st.filter fun e => (outPoss e.2).yes).map Prod.fst
    let dis := (Reference.runPolar I ⟨.tt, .someQ κ p⟩ b).1
    some { polarUnsupported := true, status := st, someAnswer := dis
           family := if st.all (fun e => isVerdict e.2) then whichFamily I κ p C cap b else none }
  else none

/-- The candidate list built by `inspectWhich` contains every possible answer. -/
theorem which_candidates_complete (I : Input) (κ p : Fml) (hwf : I.checkWF = true)
    (hw : whichOK I κ p = true) {b : Option Nat}
    (hall : (whichStatus I κ p b).all (fun e => isVerdict e.2) = true) (W : World) (x : Nat)
    (hW : Admissible I W) (hx : WhichHolds I κ p W x) :
    x ∈ ((whichStatus I κ p b).filter fun e => (outPoss e.2).yes).map Prod.fst := by
  have hxn := hx.1
  have hmem : (x, (Reference.runPolar (withWhich I κ p) (whichQ I x) b).1) ∈ whichStatus I κ p b :=
    List.mem_map.mpr ⟨x, List.mem_range.mpr hxn, rfl⟩
  have hv := List.all_eq_true.mp hall _ hmem
  refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hmem, ?_⟩, rfl⟩
  revert hv
  cases e : (Reference.runPolar (withWhich I κ p) (whichQ I x) b).1 with
  | verdict v =>
    intro _
    have := (whichStatus_sound I κ p hwf hw hxn e).1.mpr ⟨W, hW, hx⟩
    simpa [outPoss, Poss.has] using this
  | unsupported _ => simp [isVerdict]
  | exhausted _ _ => simp [isVerdict]

end Inquiry
