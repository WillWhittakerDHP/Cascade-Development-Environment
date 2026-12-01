import Inquiry.Which
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Inquiry.Locality — a *computed and checked* query-relative sufficient view

The view theorem of `Cascade.Abstraction` takes a sufficient view as a hypothesis. Here the view is
**computed** (a connected component of the ground constraint hypergraph containing the answer
variable, found by an unverified hash-based search) and then **checked** (`sepOK`: every ground
constraint lies entirely inside or entirely outside the component). Soundness never depends on how
the component was found.

**What is proved** (`local_eq_semanticAnswer`): if the check passes, the possible answers are
exactly those of the component sub-problem — *provided the admissible family is non-empty*.
That proviso is essential: a remote inconsistency outside the component empties the whole family
(`Inquiry.Examples.drop_remote_unsound`).  The procedure therefore pairs the local solve with
a **global guard** — the question-independent polar question `⟨tt, tt⟩` on the whole input, whose
verdict is `noAdmissible` iff the family is empty.  The guard is a whole-input computation; its
cost is counted (it can be computed once and reused for every question and every hypothetical
observation slice on the same input, but no cache is claimed here).

**Relevance field.**  The descriptions whose reference variable is in the component.  It is a
*sufficient* view for this question on this input; it is not a claim that other descriptions are
non-existent or permanently irrelevant, and it is recomputed after every conditioning (an
observation formula can couple remote parts).
-/

namespace Inquiry
open Cascade G Frontier Frontier.Problem

/-! ## A ground separation lemma -/

def Sol (vs : List GV) (dom : GV → List Nat) (cs : List G) (w : GV → Nat) : Prop :=
  (∀ u ∈ vs, w u ∈ dom u) ∧ ∀ c ∈ cs, c.eval w = true

def inside (P : GV → Bool) (c : G) : Bool := c.vars.all P

def Separated (P : GV → Bool) (cs : List G) : Prop :=
  ∀ c ∈ cs, (∀ u ∈ c.vars, P u = true) ∨ (∀ u ∈ c.vars, P u = false)

/-- **Separation.**  A separated constraint system has a solution with output value `k` iff the
inside part has one and the outside part is satisfiable. -/
theorem sol_split (vs : List GV) (dom : GV → List Nat) (cs : List G) (P : GV → Bool)
    (hsep : Separated P cs) (u0 : GV) (hu0 : P u0 = true) (k : Nat) :
    (∃ w, Sol vs dom cs w ∧ w u0 = k) ↔
      (∃ w, Sol (vs.filter P) dom (cs.filter (inside P)) w ∧ w u0 = k) ∧
      (∃ w, Sol (vs.filter (fun u => !P u)) dom (cs.filter (fun c => !inside P c)) w) := by
  constructor
  · rintro ⟨w, ⟨hd, hc⟩, hk⟩
    refine ⟨⟨w, ⟨fun u hu => hd u (List.mem_filter.mp hu).1,
      fun c hc' => hc c (List.mem_filter.mp hc').1⟩, hk⟩,
      ⟨w, fun u hu => hd u (List.mem_filter.mp hu).1, fun c hc' => hc c (List.mem_filter.mp hc').1⟩⟩
  · rintro ⟨⟨w1, ⟨hd1, hc1⟩, hk⟩, ⟨w2, hd2, hc2⟩⟩
    let w : GV → Nat := fun u => if P u then w1 u else w2 u
    refine ⟨w, ⟨fun u hu => ?_, fun c hc => ?_⟩, by simp [w, hu0, hk]⟩
    · by_cases hp : P u = true
      · simp only [w, hp, if_true]; exact hd1 u (List.mem_filter.mpr ⟨hu, hp⟩)
      · have hp' : P u = false := by simpa using hp
        simp only [w, hp', if_false, Bool.false_eq_true]
        exact hd2 u (List.mem_filter.mpr ⟨hu, by simp [hp']⟩)
    · by_cases hin : inside P c = true
      · have hall : ∀ u ∈ c.vars, P u = true := fun u hu => List.all_eq_true.mp hin u hu
        rw [eval_congr c (w' := w1) (fun u hu => by simp [w, hall u hu])]
        exact hc1 c (List.mem_filter.mpr ⟨hc, hin⟩)
      · have hout : ∀ u ∈ c.vars, P u = false := by
          rcases hsep c hc with h | h
          · exact absurd (List.all_eq_true.mpr h) hin
          · exact h
        rw [eval_congr c (w' := w2) (fun u hu => by simp [w, hout u hu])]
        exact hc2 c (List.mem_filter.mpr ⟨hc, by simpa using hin⟩)

/-! ## The local procedure -/

section LocalDefs
variable (I : Cascade.Input)

/-- The executable separation check (and that the answer variable is inside). -/
def sepOK (q : Question) (P : GV → Bool) : Bool :=
  P .ans && (I.constraintsG2 q).all (fun c => c.vars.all P || c.vars.all (fun u => !P u))

theorem separated_of_sepOK {q : Question} {P : GV → Bool} (h : sepOK I q P = true) :
    Separated P (I.constraintsG2 q) ∧ P .ans = true := by
  simp only [sepOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  refine ⟨fun c hc => ?_, h.1⟩
  rcases h.2 c hc with h' | h'
  · exact Or.inl h'
  · exact Or.inr fun u hu => by simpa using h' u hu

/-- The component sub-problem over a given variable list. -/
def localProblemOn (q : Question) (P : GV → Bool) (vs : List GV) : Problem :=
  { vars := vs, dom := I.gdom, cs := (I.constraintsG2 q).filter (inside P),
    out := fun u => u == .ans }

/-- The core's heuristic variable ordering `chooseOrder` restricted to the component (unverified;
`localRun` checks it before use). -/
def localOrder (q : Question) (P : GV → Bool) : List GV := (chooseOrder I q).filter P

/-- Solve the component: fast checked ordering, else the proved fallback ordering. -/
def localRun (q : Question) (P : GV → Bool) (b : Option Nat) : Problem.Result :=
  let vs := localOrder I q P
  let pb := localProblemOn I q P vs
  let pmap := posMap vs
  let pos : GV → Nat := fun u => pmap.getD u 0
  let lmap := lastMap (pb.annotate pos)
  let last : GV → Nat := fun u => lmap.getD u 0
  if fastOK pb ((I.allVars2 q).filter P) pos last && vs.all P then pb.run pos last b
  else
    let vs' := ((I.allVars2 q).filter P).dedup
    let pb' := localProblemOn I q P vs'
    pb'.run (slowPos vs') (slowLast pb' (slowPos vs')) b

end LocalDefs

/-- Variables outside `allVars2` never have an empty domain. -/
theorem gdom_ne_nil_of_not_mem (I : Input) (q : Question) {u : GV} (hu : u ∉ I.allVars2 q) :
    I.gdom u ≠ [] := by
  cases u with
  | ref d =>
    by_cases hd : d < I.nDesc
    · exact absurd (by simp [Input.allVars2, Input.refVars, hd]) hu
    · simp [Input.gdom, Input.refDom, Input.candOf, hd]
  | ex b => simp [Input.gdom]
  | val a b => simp [Input.gdom]
  | ans => simp [Input.gdom]
  | aux k => simp [Input.gdom]

/-- **Local sufficiency** for any checked component variable list. -/
theorem local_poss_of (I : Input) (q : Question) (P : GV → Bool) (hc : I.org.H.acyclicCheck = true)
    (hs : sepOK I q P = true) (hne : ∃ W, Admissible I W) (vs : List GV)
    (hcov : ∀ u ∈ (I.allVars2 q).filter P, u ∈ vs) (hP : ∀ u ∈ vs, P u = true)
    {pos lastPos : GV → Nat} (hpos : (localProblemOn I q P vs).PosOK pos lastPos)
    {b F S ops mx} (h : (localProblemOn I q P vs).run pos lastPos b = .done F S ops mx) (a : Ans) :
    (Reference.possOf F S).has a = true ↔ PossibleAns I q a := by
  classical
  obtain ⟨hsep, hans⟩ := separated_of_sepOK I hs
  have hansA : GV.ans ∈ I.allVars2 q := by simp [Input.allVars2]
  have hansv : GV.ans ∈ (localProblemOn I q P vs).vars :=
    hcov _ (List.mem_filter.mpr ⟨hansA, hans⟩)
  rw [Reference.possOf_has hpos h rfl hansv a]
  rw [← I.ground2_iff_semantic q (I.allVars2 q) (fun u hu => hu) hc a]
  have hsplit := sol_split (I.allVars2 q) I.gdom (I.constraintsG2 q) P hsep .ans hans a.code
  simp only [Sol] at hsplit
  have hout : ∃ w, (∀ u ∈ (I.allVars2 q).filter (fun u => !P u), w u ∈ I.gdom u) ∧
      ∀ c ∈ (I.constraintsG2 q).filter (fun c => !inside P c), c.eval w = true := by
    obtain ⟨W, hW⟩ := hne
    obtain ⟨w, hd, hcs, _⟩ := (I.ground2_iff_semantic q (I.allVars2 q) (fun u hu => hu) hc
      (answerOf I q W)).mpr ⟨W, hW, rfl⟩
    exact ⟨w, fun u hu => hd u (List.mem_filter.mp hu).1,
      fun c hc' => hcs c (List.mem_filter.mp hc').1⟩
  constructor
  · rintro ⟨w, hd, hcs, hk⟩
    obtain ⟨w', ⟨h1, h2⟩, h3⟩ :=
      hsplit.mpr ⟨⟨w, ⟨fun u hu => hd u (hcov u hu), hcs⟩, hk⟩, hout⟩
    exact ⟨w', h1, h2, h3⟩
  · rintro ⟨w0, h1, h2, h3⟩
    obtain ⟨⟨w, ⟨hd, hcs⟩, hk⟩, _⟩ := hsplit.mp ⟨w0, ⟨h1, h2⟩, h3⟩
    let w' : GV → Nat := fun u => if u ∈ I.allVars2 q then w u else (I.gdom u).headD 0
    have hag : ∀ c ∈ (I.constraintsG2 q).filter (inside P), c.eval w' = c.eval w := fun c hc' =>
      eval_congr c (fun u hu => by
        simp [w', allVars2_cover I q c (List.mem_filter.mp hc').1 u hu])
    refine ⟨w', fun u hu => ?_, fun c hc' => (hag c hc').trans (hcs c hc'), by simp [w', hansA, hk]⟩
    by_cases hA : u ∈ I.allVars2 q
    · simp only [w', hA, if_true]
      exact hd u (List.mem_filter.mpr ⟨hA, hP u hu⟩)
    · simp only [w', hA, if_false]
      have := gdom_ne_nil_of_not_mem I q hA
      cases e : I.gdom u with
      | nil => exact absurd e this
      | cons x l => show _ ∈ I.gdom u; rw [e]; simp [List.headD]

/-- Local sufficiency for whatever branch `localRun` took. -/
theorem local_poss_iff (I : Input) (q : Question) (P : GV → Bool) (hc : I.org.H.acyclicCheck = true)
    (hs : sepOK I q P = true) (hne : ∃ W, Admissible I W) {b F S ops mx}
    (h : localRun I q P b = .done F S ops mx) (a : Ans) :
    (Reference.possOf F S).has a = true ↔ PossibleAns I q a := by
  unfold localRun at h
  simp only at h
  split at h
  · rename_i hfast
    simp only [Bool.and_eq_true, List.all_eq_true] at hfast
    obtain ⟨hf, hP⟩ := hfast
    refine local_poss_of I q P hc hs hne _ (fastOK_cover hf) hP ?_ h a
    apply posOK_of_fastOK hf
    intro c hc' u hu
    have hc'' := List.mem_filter.mp hc'
    exact List.mem_filter.mpr ⟨allVars2_cover I q c hc''.1 u hu, List.all_eq_true.mp hc''.2 u hu⟩
  · refine local_poss_of I q P hc hs hne _ (fun u hu => List.mem_dedup.mpr hu)
      (fun u hu => (List.mem_filter.mp (List.mem_dedup.mp hu)).2) ?_ h a
    apply posOK_slow _ (List.nodup_dedup _)
    intro c hc' u hu
    have hc'' := List.mem_filter.mp hc'
    exact List.mem_dedup.mpr (List.mem_filter.mpr
      ⟨allVars2_cover I q c hc''.1 u hu, List.all_eq_true.mp hc''.2 u hu⟩)

/-- The global guard question. -/
def guardQ : Question := ⟨.tt, .tt⟩

theorem guard_noAdmissible_iff (I : Input) :
    semanticAnswer I guardQ = .noAdmissible ↔ ¬ ∃ W, Admissible I W :=
  semanticAnswer_noAdmissible_iff I guardQ

/-- The local procedure: guard (whole input, question-independent), separation check, local
solve.  Returns `none` when the check fails (the caller then uses the full procedure). -/
def localVerdict (I : Input) (q : Question) (P : GV → Bool) (b : Option Nat) : Option Outcome :=
  if sepOK I q P then
    match (Reference.runPolar I guardQ b).1 with
    | .verdict v0 =>
      if v0 = .noAdmissible then some (.verdict .noAdmissible) else
      match localRun I q P b with
      | .done F S _ _ => some (.verdict (Verdict.ofPoss (Reference.possOf F S)))
      | .exhausted i _ => some (.exhausted (b.getD 0) i)
    | o => some o
  else none

theorem checkQ_guard (I : Input) : I.checkQ guardQ = true := rfl

/-- **End-to-end local correctness.**  Any verdict returned by the local procedure is the
declarative semantic answer. -/
theorem local_eq_semanticAnswer (I : Input) (q : Question) (P : GV → Bool) (b : Option Nat)
    (hwf : I.checkWF = true) {v : Verdict} (h : localVerdict I q P b = some (.verdict v)) :
    v = semanticAnswer I q := by
  have hc := checkWF_acyclic hwf
  have hg := fun v' (e : (Reference.runPolar I guardQ b).1 = .verdict v') =>
    Reference.run_sound I guardQ b v' ((run_eq_runPolar I guardQ b hwf (checkQ_guard I)).trans e)
  unfold localVerdict at h
  by_cases hs : sepOK I q P = true
  · rw [if_pos hs] at h
    generalize e : (Reference.runPolar I guardQ b).1 = g at h
    cases g with
    | verdict v0 =>
      simp only at h
      by_cases hv0 : v0 = .noAdmissible
      · rw [if_pos hv0] at h
        cases h
        have hn := (guard_noAdmissible_iff I).mp ((hg v0 e).symm.trans hv0)
        exact ((semanticAnswer_noAdmissible_iff I q).mpr hn).symm
      · rw [if_neg hv0] at h
        have hne : ∃ W, Admissible I W := by
          by_contra hn
          exact hv0 ((hg v0 e).trans ((guard_noAdmissible_iff I).mpr hn))
        generalize er : localRun I q P b = r at h
        cases r with
        | done F S ops mx =>
          simp only [Option.some.injEq, Outcome.verdict.injEq] at h
          subst h
          rw [semanticAnswer]
          congr 1
          have key := fun a => (local_poss_iff I q P hc hs hne er a).trans (possSem_has I q a).symm
          have k1 := key .yes; have k2 := key .no; have k3 := key .inapplicable
          simp only [Poss.has] at k1 k2 k3
          cases h' : Reference.possOf F S; cases h'' : possSem I q
          simp_all
        | exhausted i ops => simp at h
    | unsupported r => simp at h
    | exhausted k i => simp at h
  · rw [if_neg hs] at h; cases h

/-! ## Computing a candidate component (unverified; checked by `sepOK`) -/

/-- Connected component of `.ans` in the constraint hypergraph (hash-based BFS, fuel-bounded).
Unverified: correctness of the final answer never depends on it. -/
def component (cs : List G) (fuel : Nat) : Std.HashSet GV := Id.run do
  let arr := cs.toArray.map (fun c => c.vars.toArray)
  -- variable → constraint indices
  let mut occ : Std.HashMap GV (Array Nat) := {}
  for i in [0:arr.size] do
    for u in arr[i]! do
      occ := occ.insert u ((occ.getD u #[]).push i)
  let mut seen : Std.HashSet GV := ({} : Std.HashSet GV).insert .ans
  let mut done : Std.HashSet Nat := {}
  let mut stack : Array GV := #[.ans]
  let mut f := fuel
  while f > 0 && stack.size > 0 do
    f := f - 1
    let u := stack.back!
    stack := stack.pop
    for i in occ.getD u #[] do
      if !done.contains i then
        done := done.insert i
        for v in arr[i]! do
          if !seen.contains v then
            seen := seen.insert v
            stack := stack.push v
  return seen

/-- The component of a question, computed once (data, not a closure). -/
@[noinline] def relevanceSet (I : Input) (q : Question) : Std.HashSet GV :=
  let cs := I.constraintsG2 q
  component cs (cs.foldl (fun n c => n + c.vars.length) 1)

/-- Membership predicate of a precomputed component. -/
def memP (s : Std.HashSet GV) (u : GV) : Bool := s.contains u

/-- Bearers whose existence or attribute bits occur in a component. -/
def componentBearers (s : Std.HashSet GV) : Std.HashSet Nat :=
  s.fold (fun acc u => match u with
    | .val _ b => acc.insert b
    | .ex b => acc.insert b
    | _ => acc) {}

/-- Descriptions in the relevance field: those whose reference variable, or a bit of one of
their candidate bearers, occurs in the checked component.  (A *report* of the view; the proved
sufficiency is about the component's variables, `local_eq_semanticAnswer`.) -/
def relevantDescs (I : Input) (q : Question) : List Nat :=
  let s := relevanceSet I q
  let bs := componentBearers s
  (List.range I.nDesc).filter fun d =>
    memP s (.ref d) || (I.bearers d).any (fun b => bs.contains b)

end Inquiry
