import Inquiry.Apparent

/-!
# Inquiry.Closure — the relevance closure of a polar question, and its separated guard

`Cascade.Reference.run` solves the whole ground problem of a polar question at once, whatever the
question looks at.  `closureRun` solves the same problem in three steps, each certified by a
check, none trusted otherwise:

1. **Eliminate apparent couplings** (`Inquiry.Apparent`): existence and attribute bits that pass
   the polarity certificate are fixed and substituted (`fix_iff`).
2. **Separate the question's closure**: the connected component of the answer variable in the
   reduced constraint hypergraph — the **relevance closure** of the question — is found by an
   unverified search (`Inquiry.component`) and checked to separate the reduced constraints
   (`sepCheck`); the separation lemma `Inquiry.sol_split` splits the problem into the *answer block*
   and the *rest*.
3. **Solve the answer block; guard the rest separately**: one frontier search on the answer block
   gives the possible answers; one frontier search on the rest decides whether the rest is
   satisfiable — the **separated guard**.  If it is not, the admissible family is empty and the
   verdict is `noAdmissible`.  Each search runs in the variable order with the smallest estimated
   frontier among the constraint order as listed, a depth-first order (from the answer variable;
   for the rest, from its first variable), and the component layout of `groupOrder` (`blockOrder`,
   unverified, checked by `fastOK`; ties keep the listed order for the answer block and the
   component layout for the rest).

**Theorems.**  On every input with an acyclic organization every verdict returned is
`Cascade.semanticAnswer I q` (`closureRun_sound`); with no state allowance a verdict is always
returned (`closureRun_complete`); otherwise the only other outcome is `exhausted`
(`closureRun_cases`).  `closureRunW` runs the same searches under a counted-work allowance for both
together as well; it only adds stops (`closureRunW_verdict`, `closureRunW_sound`).

**Cost.**  No complexity bound is claimed.  The procedure is exact on every polar question.  A
coupling removed under the certificate adds no variable to either search, and the first search is
confined to the question's relevance closure.  The orders of `blockOrder` change the order of a
search, never its result; the estimate that chooses among them is a heuristic.  When the reduced
hypergraph is connected, the answer block is the whole reduced problem and the procedure is a
frontier search of all of it, in a variable order of its own that may hold more states than the
reference evaluator's.
-/

namespace Inquiry
open Cascade Cascade.G Cascade.Frontier Cascade.Frontier.Problem



/-! ## Changing the variable list of a problem -/

/-- Variables outside the constraints with nonempty domains can be added or dropped without
changing the solutions with a given output value. -/
theorem sol_list_iff (dom : GV → List Nat) (cs : List G) (L L' : List GV)
    (hcov : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ L) (hsub : ∀ u ∈ L, u ∈ L')
    (hext : ∀ u ∈ L', u ∉ L → dom u ≠ []) (out : GV) (hout : out ∈ L) (x : Nat) :
    (∃ w, Sol L' dom cs w ∧ w out = x) ↔ (∃ w, Sol L dom cs w ∧ w out = x) := by
  classical
  constructor
  · rintro ⟨w, ⟨hd, hc⟩, hx⟩
    exact ⟨w, ⟨fun u hu => hd u (hsub u hu), hc⟩, hx⟩
  · rintro ⟨w, ⟨hd, hc⟩, hx⟩
    let w' : GV → Nat := fun u => if u ∈ L then w u else (dom u).headD 0
    have hag : ∀ c ∈ cs, c.eval w' = c.eval w := fun c hc' =>
      eval_congr c (fun u hu => by simp [w', hcov c hc' u hu])
    refine ⟨w', ⟨fun u hu => ?_, fun c hc' => (hag c hc').trans (hc c hc')⟩, by simp [w', hout, hx]⟩
    by_cases hL : u ∈ L
    · simp only [w', hL, ite_true]; exact hd u hL
    · simp only [w', hL, ite_false]
      have := hext u hu hL
      cases e : dom u with
      | nil => exact absurd e this
      | cons y l => simp [List.headD]

theorem sat_list_iff (dom : GV → List Nat) (cs : List G) (L L' : List GV)
    (hcov : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ L) (hsub : ∀ u ∈ L, u ∈ L')
    (hext : ∀ u ∈ L', u ∉ L → dom u ≠ []) :
    (∃ w, Sol L' dom cs w) ↔ (∃ w, Sol L dom cs w) := by
  classical
  constructor
  · rintro ⟨w, hd, hc⟩
    exact ⟨w, fun u hu => hd u (hsub u hu), hc⟩
  · rintro ⟨w, hd, hc⟩
    let w' : GV → Nat := fun u => if u ∈ L then w u else (dom u).headD 0
    have hag : ∀ c ∈ cs, c.eval w' = c.eval w := fun c hc' =>
      eval_congr c (fun u hu => by simp [w', hcov c hc' u hu])
    refine ⟨w', fun u hu => ?_, fun c hc' => (hag c hc').trans (hc c hc')⟩
    by_cases hL : u ∈ L
    · simp only [w', hL, ite_true]; exact hd u hL
    · simp only [w', hL, ite_false]
      have := hext u hu hL
      cases e : dom u with
      | nil => exact absurd e this
      | cons y l => simp [List.headD]

/-- Two variable lists that both cover the constraints and differ only in variables with
nonempty domains give the same solutions. -/
theorem sol_lists_iff (dom : GV → List Nat) (cs : List G) (L1 L2 : List GV)
    (hc1 : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ L1) (hc2 : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ L2)
    (hn1 : ∀ u ∈ L1, u ∉ L2 → dom u ≠ []) (hn2 : ∀ u ∈ L2, u ∉ L1 → dom u ≠ [])
    (out : GV) (h1 : out ∈ L1) (h2 : out ∈ L2) (x : Nat) :
    (∃ w, Sol L1 dom cs w ∧ w out = x) ↔ (∃ w, Sol L2 dom cs w ∧ w out = x) := by
  rw [← sol_list_iff dom cs L1 (L1 ++ L2) hc1 (fun u hu => List.mem_append_left _ hu)
      (fun u hu hn => hn2 u ((List.mem_append.mp hu).resolve_left hn) hn) out h1 x,
    ← sol_list_iff dom cs L2 (L1 ++ L2) hc2 (fun u hu => List.mem_append_right _ hu)
      (fun u hu hn => hn1 u ((List.mem_append.mp hu).resolve_right hn) hn) out h2 x]

theorem sat_lists_iff (dom : GV → List Nat) (cs : List G) (L1 L2 : List GV)
    (hc1 : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ L1) (hc2 : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ L2)
    (hn1 : ∀ u ∈ L1, u ∉ L2 → dom u ≠ []) (hn2 : ∀ u ∈ L2, u ∉ L1 → dom u ≠ []) :
    (∃ w, Sol L1 dom cs w) ↔ (∃ w, Sol L2 dom cs w) := by
  rw [← sat_list_iff dom cs L1 (L1 ++ L2) hc1 (fun u hu => List.mem_append_left _ hu)
      (fun u hu hn => hn2 u ((List.mem_append.mp hu).resolve_left hn) hn),
    ← sat_list_iff dom cs L2 (L1 ++ L2) hc2 (fun u hu => List.mem_append_right _ hu)
      (fun u hu hn => hn1 u ((List.mem_append.mp hu).resolve_right hn) hn)]

/-! ## Solving one block -/

/-- A block problem over the domains `dom`. -/
def blockProblem (dom : GV → List Nat) (cs : List G) (vs : List GV) (out : GV → Bool) : Problem :=
  { vars := vs, dom := dom, cs := cs, out := out }

/-- Solve a block whose variables are `need`: a fast ordering from the preferred list `pref`
(checked by `fastOK`, and checked to stay among the variables `keep` allows), else the proved
fallback ordering of `need`. -/
def solveBlock (dom : GV → List Nat) (cs : List G) (need pref : List GV) (keep out : GV → Bool)
    (b : Option Nat) : Problem.Result :=
  let vs := nubFast pref
  let pb := blockProblem dom cs vs out
  let pmap := posMap vs
  let pos : GV → Nat := fun u => pmap.getD u 0
  let lmap := lastMap (pb.annotate pos)
  let last : GV → Nat := fun u => lmap.getD u 0
  if fastOK pb need pos last && vs.all keep then pb.run pos last b
  else
    let vs' := need.dedup
    let pb' := blockProblem dom cs vs' out
    pb'.run (slowPos vs') (slowLast pb' (slowPos vs')) b

/-- What a finished block search computed: a problem over a variable list that contains `need`
and otherwise only variables `keep` allows, with a valid ordering, and its run. -/
theorem solveBlock_spec (dom : GV → List Nat) (cs : List G) (need pref : List GV) (keep out : GV → Bool)
    (b : Option Nat) (hcov : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ need) {F S ops mx}
    (h : solveBlock dom cs need pref keep out b = .done F S ops mx) :
    ∃ vs : List GV, (∀ u ∈ need, u ∈ vs) ∧ (∀ u ∈ vs, u ∈ need ∨ keep u = true) ∧
      ∃ pos last, (blockProblem dom cs vs out).PosOK pos last ∧
        (blockProblem dom cs vs out).run pos last b = .done F S ops mx := by
  unfold solveBlock at h
  simp only at h
  split at h
  · rename_i hfast
    simp only [Bool.and_eq_true, List.all_eq_true] at hfast
    obtain ⟨hf, hk⟩ := hfast
    exact ⟨_, fastOK_cover hf, fun u hu => Or.inr (hk u hu), _, _, posOK_of_fastOK hf hcov, h⟩
  · refine ⟨need.dedup, fun u hu => List.mem_dedup.mpr hu, fun u hu => Or.inl (List.mem_dedup.mp hu),
      _, _, ?_, h⟩
    exact posOK_slow _ (List.nodup_dedup _) _ _ _ (fun c hc u hu => List.mem_dedup.mpr (hcov c hc u hu))

/-- `solveBlock` under a counted-work allowance `w` as well. -/
def solveBlockW (dom : GV → List Nat) (cs : List G) (need pref : List GV) (keep out : GV → Bool)
    (b w : Option Nat) : Problem.Result :=
  let vs := nubFast pref
  let pb := blockProblem dom cs vs out
  let pmap := posMap vs
  let pos : GV → Nat := fun u => pmap.getD u 0
  let lmap := lastMap (pb.annotate pos)
  let last : GV → Nat := fun u => lmap.getD u 0
  if fastOK pb need pos last && vs.all keep then pb.runW pos last b w
  else
    let vs' := need.dedup
    let pb' := blockProblem dom cs vs' out
    pb'.runW (slowPos vs') (slowLast pb' (slowPos vs')) b w

theorem solveBlockW_done {dom : GV → List Nat} {cs : List G} {need pref : List GV} {keep out : GV → Bool}
    {b w : Option Nat} {F S ops mx} (h : solveBlockW dom cs need pref keep out b w = .done F S ops mx) :
    solveBlock dom cs need pref keep out b = .done F S ops mx := by
  unfold solveBlockW at h
  unfold solveBlock
  simp only at h ⊢
  split at h
  · rename_i hf; rw [ite_eq_left hf]; exact Problem.runW_done h
  · rename_i hf; rw [ite_eq_right hf]; exact Problem.runW_done h

/-- A finished block search under a counted-work allowance counted at most that much. -/
theorem solveBlockW_done_ops {dom : GV → List Nat} {cs : List G} {need pref : List GV} {keep out : GV → Bool}
    {b : Option Nat} {w : Nat} {F S ops mx} (h : solveBlockW dom cs need pref keep out b (some w) = .done F S ops mx) :
    ops ≤ w := by
  unfold solveBlockW at h
  simp only at h
  split at h
  · exact Problem.runW_done_ops h
  · exact Problem.runW_done_ops h

theorem solveBlock_none_done (dom : GV → List Nat) (cs : List G) (need pref : List GV) (keep out : GV → Bool) :
    ∃ F S ops mx, solveBlock dom cs need pref keep out none = .done F S ops mx := by
  unfold solveBlock
  simp only
  split
  · exact problem_run_none_done _ _ _
  · exact problem_run_none_done _ _ _

/-! ## Laying out the components of the rest (unverified; affects cost only) -/

/-- The constraints of `cs` reordered so that each connected component of the constraint
hypergraph is contiguous (breadth-first, fuel-bounded).  Only the order of the search depends on
it. -/
def groupOrder (cs : List G) : List G := Id.run do
  let arr := cs.toArray
  let vars := arr.map (fun c => c.vars.toArray)
  let mut occ : Std.HashMap GV (Array Nat) := {}
  for i in [0:arr.size] do
    for u in vars[i]! do
      occ := occ.insert u ((occ.getD u #[]).push i)
  let mut done : Array Bool := Array.replicate arr.size false
  let mut out : Array G := #[]
  for i in [0:arr.size] do
    if !done[i]! then
      done := done.set! i true
      let mut stack : Array Nat := #[i]
      let mut fuel := arr.size + 1
      while fuel > 0 && stack.size > 0 do
        fuel := fuel - 1
        let j := stack.back!
        stack := stack.pop
        out := out.push arr[j]!
        for u in vars[j]! do
          for k in occ.getD u #[] do
            if !done[k]! then
              done := done.set! k true
              stack := stack.push k
  -- anything the fuel did not reach, in original order
  for i in [0:arr.size] do
    if !done[i]! then out := out.push arr[i]!
  return out.toList

/-! ## Ordering a block (unverified; affects cost only)

The variable order of a block search changes which partial assignments it holds, not its result:
`solveBlock` checks any proposed order (`fastOK`) and falls back to a proved order otherwise.  The
order of the constraint list is an accident of how the input was written, so the answer block and
the rest are each searched in the candidate order with the smallest estimated frontier among three:
the constraint order as listed, a depth-first order of the variables, and the component layout of
`groupOrder`.  The estimate (`blockWidth`) is a heuristic; no bound on the frontier or on the work is
claimed.  An order that omits a needed variable, or strays outside the block, fails the check and is
not used. -/

/-- A depth-first order of the variables of `cs`, starting at `start`, then from every variable not
reached (each variable once). -/
def dfsVars (cs : List G) (start : GV) : List GV := Id.run do
  let arr := cs.toArray.map (fun c => (nubFast c.vars).toArray)
  let mut occ : Std.HashMap GV (Array Nat) := {}
  for i in [0:arr.size] do
    for u in arr[i]! do
      occ := occ.insert u ((occ.getD u #[]).push i)
  let mut seen : Std.HashSet GV := {}
  let mut out : Array GV := #[]
  let total := arr.foldl (fun n vs => n + vs.size * vs.size) 0
  for r in start :: cs.flatMap G.vars do
    if !seen.contains r then
      let mut stack : Array GV := #[r]
      let mut fuel := total + 1
      while fuel > 0 && stack.size > 0 do
        fuel := fuel - 1
        let u := stack.back!
        stack := stack.pop
        if !seen.contains u then
          seen := seen.insert u
          out := out.push u
          for i in (occ.getD u #[]).reverse do
            for v in arr[i]!.reverse do
              if !seen.contains v then stack := stack.push v
  return out.toList

/-- Estimated frontier of a block search in the order `vs` (heuristic, never trusted): the largest
number of variables placed and still read by a later constraint, the answer variable kept to the
end. -/
def blockWidth (cs : List G) (vs : List GV) : Nat := Id.run do
  let pmap := posMap vs
  let pos : GV → Nat := fun u => pmap.getD u 0
  let lmap := lastMap (cs.map (fun c => (c, c.vars.foldl (fun m u => max m (pos u)) 0)))
  let n := vs.length
  let mut diff : Array Int := Array.replicate (n + 2) 0
  for u in vs do
    let p := pos u
    let l := if u == .ans then n else lmap.getD u 0
    if p < l then
      diff := diff.modify p (· + 1)
      diff := diff.modify l (· - 1)
  let mut cur : Int := 0
  let mut best : Int := 0
  for i in [0:n] do
    cur := cur + diff[i]!
    if cur > best then best := cur
  return best.toNat

/-- The candidate order with the smallest estimated frontier (the first on ties). -/
def bestOrder (cs : List G) : List (List GV) → List GV
  | [] => []
  | o :: os => os.foldl (fun b o' => if blockWidth cs o' < blockWidth cs b then o' else b) o

/-- The three candidate orders of a block's preferred variables: the constraint order as listed, a
depth-first order (from the first of `start`, or else from the first variable of the block), and the
component layout of `groupOrder`.  Ties go to the listed order for the answer block (`start`
nonempty) and to the component layout for the rest. -/
def blockOrder (cs : List G) (start : List GV) (need : List GV) : List GV :=
  let listed := nubFast (start ++ cs.flatMap G.vars ++ need)
  let root := match start with
    | u :: _ => u
    | [] => ((cs.flatMap G.vars).filter (· != .ans)).headD .ans
  let dfs := nubFast (start ++ (dfsVars cs root).filter (fun u => start.contains u || u != .ans) ++ need)
  let grouped := nubFast (start ++ (groupOrder cs).flatMap G.vars ++ need)
  if start.isEmpty then bestOrder cs [grouped, dfs, listed] else bestOrder cs [listed, dfs, grouped]

/-! ## The procedure -/

/-- The separation check on the reduced constraints. -/
def sepCheck (cs : List G) (P : GV → Bool) : Bool :=
  P .ans && cs.all (fun c => c.vars.all P || c.vars.all (fun u => !P u))

theorem separated_of_sepCheck {cs : List G} {P : GV → Bool} (h : sepCheck cs P = true) :
    Separated P cs ∧ P .ans = true := by
  simp only [sepCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  refine ⟨fun c hc => ?_, h.1⟩
  rcases h.2 c hc with h' | h'
  · exact Or.inl h'
  · exact Or.inr fun u hu => by simpa using h' u hu

/-- Instrumentation of `closureRunStats` (not part of any theorem). -/
structure ClosureStats where
  fixedVars : Nat
  certified : Bool
  separated : Bool
  answerVars : Nat
  answerCons : Nat
  restVars : Nat
  restCons : Nat
  opsAnswer : Nat
  opsRest : Nat
  maxStates : Nat
  deriving Repr

/-- The proposed fixing of the apparent couplings of `cs`, kept only if certified. -/
def certifiedFixing (cs : List G) : Fixing × Bool :=
  let σ := fixingOf (polarityFixing cs)
  if cs.all (monoOK σ true) then (σ, true) else (fun _ => none, false)

/-- The reduced constraints. -/
def reduceG (σ : Fixing) (cs : List G) : List G := (cs.map (fixG σ)).filter (fun c => !isTT c)

/-- The answer block and rest, given a fixing, the reduced constraints, a checked part, the
variable list `V` and the domains. -/
def closureCore (σ : Fixing) (cs : List G) (P : GV → Bool) (V : List GV) (dom : GV → List Nat)
    (b : Option Nat) : Outcome × Nat × Nat × Nat × Nat :=
  let csA := cs.filter (inside P)
  let csR := cs.filter (fun c => !inside P c)
  let needA := V.filter P
  let needR := V.filter (fun u => !P u)
  let keepA := fun u => P u && (σ u).isNone
  let keepR := fun u => !P u && (σ u).isNone
  let prefA := blockOrder csA [GV.ans] needA
  let prefR := blockOrder csR [] needR
  match solveBlock dom csA needA prefA keepA (· == .ans) b with
  | .exhausted i ops => (.exhausted (b.getD 0) i, ops, 0, 0, 0)
  | .done F S opsA mxA =>
    let p := Reference.possOf F S
    if !(p.yes || p.no || p.inap) then (.verdict .noAdmissible, opsA, 0, mxA, 0)
    else match solveBlock dom csR needR prefR keepR (fun _ => false) b with
      | .exhausted i ops => (.exhausted (b.getD 0) i, opsA, ops, mxA, 0)
      | .done _ S' opsR mxR =>
        if S'.isEmpty then (.verdict .noAdmissible, opsA, opsR, mxA, mxR)
        else (.verdict (Verdict.ofPoss p), opsA, opsR, mxA, mxR)

/-- `closureCore` under a counted-work allowance `w` for the whole closure: the answer block gets
`w`, the rest what the answer block left. -/
def closureCoreW (σ : Fixing) (cs : List G) (P : GV → Bool) (V : List GV) (dom : GV → List Nat)
    (b w : Option Nat) : Outcome × Nat × Nat × Nat × Nat :=
  let csA := cs.filter (inside P)
  let csR := cs.filter (fun c => !inside P c)
  let needA := V.filter P
  let needR := V.filter (fun u => !P u)
  let keepA := fun u => P u && (σ u).isNone
  let keepR := fun u => !P u && (σ u).isNone
  let prefA := blockOrder csA [GV.ans] needA
  let prefR := blockOrder csR [] needR
  match solveBlockW dom csA needA prefA keepA (· == .ans) b w with
  | .exhausted i ops => (.exhausted (b.getD 0) i, ops, 0, 0, 0)
  | .done F S opsA mxA =>
    let p := Reference.possOf F S
    if !(p.yes || p.no || p.inap) then (.verdict .noAdmissible, opsA, 0, mxA, 0)
    else match solveBlockW dom csR needR prefR keepR (fun _ => false) b (w.map (· - opsA)) with
      | .exhausted i ops => (.exhausted (b.getD 0) i, opsA, ops, mxA, 0)
      | .done _ S' opsR mxR =>
        if S'.isEmpty then (.verdict .noAdmissible, opsA, opsR, mxA, mxR)
        else (.verdict (Verdict.ofPoss p), opsA, opsR, mxA, mxR)

/-- **A work allowance only adds stops** to the closure. -/
theorem closureCoreW_verdict {σ : Fixing} {cs : List G} {P : GV → Bool} {V : List GV} {dom : GV → List Nat}
    {b w : Option Nat} {v : Verdict} (h : (closureCoreW σ cs P V dom b w).1 = .verdict v) :
    (closureCore σ cs P V dom b).1 = .verdict v := by
  unfold closureCoreW at h
  unfold closureCore
  simp only at h ⊢
  generalize eA : solveBlockW dom (cs.filter (inside P)) (V.filter P)
    (blockOrder (cs.filter (inside P)) [GV.ans] (V.filter P)) (fun u => P u && (σ u).isNone) (· == .ans) b w = rA at h
  cases rA with
  | exhausted i ops => simp at h
  | done F S opsA mxA =>
    rw [solveBlockW_done eA]
    simp only at h ⊢
    split at h
    · rename_i hn; rw [ite_eq_left hn]; exact h
    · rename_i hn
      rw [ite_eq_right hn]
      generalize eR : solveBlockW dom (cs.filter (fun c => !inside P c)) (V.filter (fun u => !P u))
        (blockOrder (cs.filter (fun c => !inside P c)) [] (V.filter (fun u => !P u)))
        (fun u => !P u && (σ u).isNone) (fun _ => false) b (w.map (· - opsA)) = rR at h
      cases rR with
      | exhausted i ops => simp at h
      | done F' S' opsR mxR =>
        rw [solveBlockW_done eR]
        exact h

/-- **The two searches together counted at most the allowance** when the core returns a verdict
(the second search receives what the first left). -/
theorem closureCoreW_ops {σ : Fixing} {cs : List G} {P : GV → Bool} {V : List GV} {dom : GV → List Nat}
    {b : Option Nat} {w : Nat} {v : Verdict} (h : (closureCoreW σ cs P V dom b (some w)).1 = .verdict v) :
    (closureCoreW σ cs P V dom b (some w)).2.1 + (closureCoreW σ cs P V dom b (some w)).2.2.1 ≤ w := by
  unfold closureCoreW at h ⊢
  simp only at h ⊢
  generalize eA : solveBlockW dom (cs.filter (inside P)) (V.filter P)
    (blockOrder (cs.filter (inside P)) [GV.ans] (V.filter P)) (fun u => P u && (σ u).isNone) (· == .ans) b
    (some w) = rA at h ⊢
  cases rA with
  | exhausted i ops => simp at h
  | done F S opsA mxA =>
    have hA := solveBlockW_done_ops eA
    simp only at h ⊢
    by_cases hn : (!((Reference.possOf F S).yes || (Reference.possOf F S).no || (Reference.possOf F S).inap)) = true
    · simp only [hn, ite_true] at h ⊢
      omega
    · simp only [hn, Bool.false_eq_true, ite_false, Option.map_some] at h ⊢
      cases eR : solveBlockW dom (cs.filter (fun c => !inside P c)) (V.filter (fun u => !P u))
        (blockOrder (cs.filter (fun c => !inside P c)) [] (V.filter (fun u => !P u)))
        (fun u => !P u && (σ u).isNone) (fun _ => false) b (some (w - opsA)) with
      | exhausted i ops => rw [eR] at h; simp at h
      | done F' S' opsR mxR =>
        have hR := solveBlockW_done_ops eR
        simp only at ⊢
        split <;> simp only [] <;> omega

/-- The part of the variables kept with the answer: the answer variable's component in the
reduced hypergraph when the separation check passes, otherwise everything. -/
def partOf (cs : List G) : GV → Bool :=
  let comp := Inquiry.component cs (cs.foldl (fun n c => n + c.vars.length) 1)
  let P0 : GV → Bool := fun u => comp.contains u
  if sepCheck cs P0 then P0 else fun _ => true

theorem partOf_sep (cs : List G) : Separated (partOf cs) cs ∧ partOf cs .ans = true := by
  unfold partOf
  simp only
  split
  · rename_i hs; exact separated_of_sepCheck hs
  · exact ⟨fun c _ => Or.inl (fun _ _ => rfl), rfl⟩

/-- The variable list of the reduced problem: the answer, the reduced constraints' variables and
every declared description's reference variable. -/
def varsOf (I : Input) (cs : List G) : List GV := GV.ans :: (cs.flatMap G.vars ++ I.refVars)

/-- **The closure procedure.**  (The part and the domains are computed once here, as values;
`closureRun_eq` identifies them with `partOf` and `Cascade.Input.gdom`.) -/
def closureRun (I : Input) (q : Question) (b : Option Nat) : Outcome :=
  let cs0 := constraintsFast I q
  let σ := (certifiedFixing cs0).1
  let cs := reduceG σ cs0
  let comp := Inquiry.component cs (cs.foldl (fun n c => n + c.vars.length) 1)
  let P0 : GV → Bool := fun u => comp.contains u
  let P : GV → Bool := if sepCheck cs P0 then P0 else fun _ => true
  let arr := (I.cands.map (fun c => c.map codeOpt)).toArray
  let dom : GV → List Nat := fun u => match u with
    | .ref d => if d < I.nDesc then (arr[d]?).getD [] else [0]
    | u => I.gdom u
  (closureCore σ cs P (varsOf I cs) dom b).1

/-- **The closure procedure under a counted-work allowance** `w` for both searches together, with
the operations it counted. -/
def closureRunW (I : Input) (q : Question) (b w : Option Nat) : Outcome × Nat :=
  let cs0 := constraintsFast I q
  let σ := (certifiedFixing cs0).1
  let cs := reduceG σ cs0
  let comp := Inquiry.component cs (cs.foldl (fun n c => n + c.vars.length) 1)
  let P0 : GV → Bool := fun u => comp.contains u
  let P : GV → Bool := if sepCheck cs P0 then P0 else fun _ => true
  let arr := (I.cands.map (fun c => c.map codeOpt)).toArray
  let dom : GV → List Nat := fun u => match u with
    | .ref d => if d < I.nDesc then (arr[d]?).getD [] else [0]
    | u => I.gdom u
  let r := closureCoreW σ cs P (varsOf I cs) dom b w
  (r.1, r.2.1 + r.2.2.1)

theorem closureRunW_verdict {I : Input} {q : Question} {b w : Option Nat} {v : Verdict}
    (h : (closureRunW I q b w).1 = .verdict v) : closureRun I q b = .verdict v := by
  unfold closureRunW at h
  unfold closureRun
  exact closureCoreW_verdict h

/-- **The closure procedure**, with instrumentation (counts read off the same computation). -/
def closureRunStats (I : Input) (q : Question) (b : Option Nat) : Outcome × ClosureStats :=
  let cs0 := constraintsFast I q
  let fx := certifiedFixing cs0
  let σ := fx.1
  let cs := reduceG σ cs0
  let comp := Inquiry.component cs (cs.foldl (fun n c => n + c.vars.length) 1)
  let P0 : GV → Bool := fun u => comp.contains u
  let P : GV → Bool := if sepCheck cs P0 then P0 else fun _ => true
  let arr := (I.cands.map (fun c => c.map codeOpt)).toArray
  let dom : GV → List Nat := fun u => match u with
    | .ref d => if d < I.nDesc then (arr[d]?).getD [] else [0]
    | u => I.gdom u
  let V := varsOf I cs
  let r := closureCore σ cs P V dom b
  let nA := cs.countP (inside P)
  (r.1, { fixedVars := (cs0.flatMap G.vars).eraseDups.countP (fun u => (σ u).isSome),
          certified := fx.2,
          separated := sepCheck cs P0,
          answerVars := (V.filter P).eraseDups.length,
          answerCons := nA,
          restVars := (V.filter (fun u => !P u)).eraseDups.length,
          restCons := cs.length - nA,
          opsAnswer := r.2.1, opsRest := r.2.2.1, maxStates := max r.2.2.2.1 r.2.2.2.2 })

theorem closureRun_eq (I : Input) (q : Question) (b : Option Nat) :
    closureRun I q b = (closureCore (certifiedFixing (I.constraintsG2 q)).1
      (reduceG (certifiedFixing (I.constraintsG2 q)).1 (I.constraintsG2 q))
      (partOf (reduceG (certifiedFixing (I.constraintsG2 q)).1 (I.constraintsG2 q)))
      (varsOf I (reduceG (certifiedFixing (I.constraintsG2 q)).1 (I.constraintsG2 q)))
      (fastDom I) b).1 := by
  unfold closureRun
  rw [constraintsFast_eq]
  rfl

/-! ## Correctness -/

theorem certifiedFixing_ok (I : Input) (cs : List G) :
    FixOK I.gdom (certifiedFixing cs).1 ∧ ∀ c ∈ cs, monoOK (certifiedFixing cs).1 true c = true := by
  unfold certifiedFixing
  simp only
  split
  · rename_i h
    exact ⟨fixingOf_ok I _, List.all_eq_true.mp h⟩
  · refine ⟨⟨fun _ _ h => by simp at h, rfl⟩, fun c _ => ?_⟩
    -- with no fixed variable every constraint passes
    have key : ∀ (g : G) (p : Bool), monoOK (fun _ => none) p g = true := by
      intro g
      induction g with
      | tt => intro p; rfl
      | ff => intro p; rfl
      | not g ih => intro p; exact ih _
      | and g h ih1 ih2 => intro p; simp [monoOK, ih1, ih2]
      | or g h ih1 ih2 => intro p; simp [monoOK, ih1, ih2]
      | inSet u ks => intro p; rfl
      | bit u => intro p; rfl
    exact key c true

/-- The reduced problem has the solutions of the original one (with a given answer). -/
theorem reduce_iff (I : Input) (q : Question) (σ : Fixing) (hσ : FixOK I.gdom σ)
    (hm : ∀ c ∈ I.constraintsG2 q, monoOK σ true c = true) (x : Nat) :
    (∃ w, Sol (I.allVars2 q) I.gdom (I.constraintsG2 q) w ∧ w .ans = x) ↔
      ∃ w, Sol (unfixed σ (I.allVars2 q)) I.gdom (reduceG σ (I.constraintsG2 q)) w ∧ w .ans = x := by
  rw [fix_iff I.gdom (I.allVars2 q) (I.constraintsG2 q) σ hσ (allVars2_cover I q) hm x]
  unfold reduceG
  simp only [sol_dropTT]

/-- Variables of the reduced constraints are unfixed variables of `allVars2`. -/
theorem reduce_vars (I : Input) (q : Question) (σ : Fixing) :
    ∀ c ∈ reduceG σ (I.constraintsG2 q), ∀ u ∈ c.vars, u ∈ unfixed σ (I.allVars2 q) := by
  intro c hc u hu
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
  obtain ⟨hu0, hσu⟩ := vars_fixG σ c0 u hu
  exact List.mem_filter.mpr ⟨allVars2_cover I q c0 hc0 u hu0, by simp [hσu]⟩

/-- **Core correctness.**  For a certified fixing, the reduced constraints, a separating part
containing the answer variable, and a variable list that covers the reduced constraints, contains
the answer and every declared reference variable and no fixed variable, every verdict of the core
is the semantic answer. -/
theorem closureCore_sound (I : Input) (q : Question) (hc : I.org.H.acyclicCheck = true)
    (σ : Fixing) (hσ : FixOK I.gdom σ) (hm : ∀ c ∈ I.constraintsG2 q, monoOK σ true c = true)
    (P : GV → Bool) (hsep : Separated P (reduceG σ (I.constraintsG2 q))) (hP : P .ans = true)
    (V : List GV) (hVc : ∀ c ∈ reduceG σ (I.constraintsG2 q), ∀ u ∈ c.vars, u ∈ V)
    (hVa : GV.ans ∈ V) (hVf : ∀ u ∈ V, σ u = none) (hVr : ∀ d < I.nDesc, GV.ref d ∈ V)
    (dom : GV → List Nat) (hdom : dom = I.gdom)
    (b : Option Nat) {v : Verdict}
    (h : (closureCore σ (reduceG σ (I.constraintsG2 q)) P V dom b).1 = .verdict v) :
    v = semanticAnswer I q := by
  classical
  subst hdom
  set cs := reduceG σ (I.constraintsG2 q) with hcs
  set V1 := unfixed σ (I.allVars2 q) with hV1
  have hcovV1 : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ V1 := reduce_vars I q σ
  have hansV1 : GV.ans ∈ V1 :=
    List.mem_filter.mpr ⟨by simp [Input.allVars2], by simp [hσ.ans]⟩
  -- the semantic answer through the reduced problem and the split
  have hsplit := fun x => sol_split V1 I.gdom cs P hsep .ans hP x
  have hposs : ∀ a, PossibleAns I q a ↔
      (∃ w, Sol (V1.filter P) I.gdom (cs.filter (inside P)) w ∧ w .ans = a.code) ∧
      (∃ w, Sol (V1.filter (fun u => !P u)) I.gdom (cs.filter (fun c => !inside P c)) w) := by
    intro a
    rw [← I.ground2_iff_semantic q (I.allVars2 q) (fun u hu => hu) hc a]
    have := reduce_iff I q σ hσ hm a.code
    simp only [Sol] at this hsplit
    rw [show (∃ w, (∀ u ∈ I.allVars2 q, w u ∈ I.gdom u) ∧ (∀ c ∈ I.constraintsG2 q, c.eval w = true) ∧
        w .ans = a.code) ↔ ∃ w, ((∀ u ∈ I.allVars2 q, w u ∈ I.gdom u) ∧
          (∀ c ∈ I.constraintsG2 q, c.eval w = true)) ∧ w .ans = a.code from
      ⟨fun ⟨w, h1, h2, h3⟩ => ⟨w, ⟨h1, h2⟩, h3⟩, fun ⟨w, ⟨h1, h2⟩, h3⟩ => ⟨w, h1, h2, h3⟩⟩]
    rw [this, ← hcs, hsplit a.code]
    simp only [Sol]
  -- coverage of the blocks by `V` and by `V1`
  have hcovIn : ∀ (L : List GV), (∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ L) →
      ∀ c ∈ cs.filter (inside P), ∀ u ∈ c.vars, u ∈ L.filter P := by
    intro L hL c hc' u hu
    have hc'' := List.mem_filter.mp hc'
    exact List.mem_filter.mpr ⟨hL c hc''.1 u hu, List.all_eq_true.mp hc''.2 u hu⟩
  have hcovOut : ∀ (L : List GV), (∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ L) →
      ∀ c ∈ cs.filter (fun c => !inside P c), ∀ u ∈ c.vars, u ∈ L.filter (fun u => !P u) := by
    intro L hL c hc' u hu
    have hc'' := List.mem_filter.mp hc'
    have hout : ∀ u ∈ c.vars, P u = false := by
      rcases hsep c hc''.1 with h1 | h1
      · have hi : inside P c = false := by simpa using hc''.2
        have : inside P c = true := List.all_eq_true.mpr h1
        rw [hi] at this; cases this
      · exact h1
    exact List.mem_filter.mpr ⟨hL c hc''.1 u hu, by simp [hout u hu]⟩
  -- `V` and `V1` differ only in variables with nonempty domains
  have hdiff1 : ∀ (Q : GV → Bool) u, u ∈ V.filter Q → u ∉ V1.filter Q → I.gdom u ≠ [] := by
    intro Q u hu hn
    have hu' := List.mem_filter.mp hu
    apply gdom_ne_nil_of_not_mem I q
    intro hA
    exact hn (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hA, by simp [hVf u hu'.1]⟩, hu'.2⟩)
  have hdiff2 : ∀ (Q : GV → Bool) u, u ∈ V1.filter Q → u ∉ V.filter Q → I.gdom u ≠ [] := by
    intro Q u hu hn
    have hu' := List.mem_filter.mp hu
    apply gdom_ne_nil_of_undeclared I
    rintro d rfl hd
    exact hn (List.mem_filter.mpr ⟨hVr d hd, hu'.2⟩)
  -- extra variables a block search may add have nonempty domains
  have hextra : ∀ (Q : GV → Bool) u, (Q u && (σ u).isNone) = true → u ∉ V.filter Q → I.gdom u ≠ [] := by
    intro Q u hk hn
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hk
    apply gdom_ne_nil_of_undeclared I
    rintro d rfl hd
    exact hn (List.mem_filter.mpr ⟨hVr d hd, hk.1⟩)
  unfold closureCore at h
  simp only at h
  generalize eA : solveBlock I.gdom (cs.filter (inside P)) (V.filter P) _ (fun u => P u && (σ u).isNone)
    (· == .ans) b = rA at h
  cases rA with
  | exhausted i ops => simp at h
  | done F S opsA mxA =>
    obtain ⟨vsA, hsubA, hextA, posA, lastA, hposA, hrunA⟩ :=
      solveBlock_spec I.gdom _ _ _ _ _ b (hcovIn V hVc) eA
    -- possible answers of the answer block
    have hpA : ∀ a, (Reference.possOf F S).has a = true ↔
        ∃ w, Sol (V1.filter P) I.gdom (cs.filter (inside P)) w ∧ w .ans = a.code := by
      intro a
      have hansVP : GV.ans ∈ V.filter P := List.mem_filter.mpr ⟨hVa, hP⟩
      have hansA : GV.ans ∈ (blockProblem I.gdom (cs.filter (inside P)) vsA (· == .ans)).vars :=
        hsubA _ hansVP
      rw [Reference.possOf_has hposA hrunA rfl hansA a]
      have e1 := sol_list_iff I.gdom (cs.filter (inside P)) (V.filter P) vsA (hcovIn V hVc) hsubA
        (fun u hu hn => by
          rcases hextA u hu with h1 | h1
          · exact absurd h1 hn
          · exact hextra P u h1 hn)
        .ans hansVP a.code
      have e2 := sol_lists_iff I.gdom (cs.filter (inside P)) (V.filter P) (V1.filter P)
        (hcovIn V hVc) (hcovIn V1 hcovV1) (hdiff1 P) (hdiff2 P) .ans hansVP
        (List.mem_filter.mpr ⟨hansV1, hP⟩) a.code
      rw [← e2, ← e1]
      simp only [Sol, blockProblem]
      constructor
      · rintro ⟨w, h1, h2, h3⟩; exact ⟨w, ⟨h1, h2⟩, h3⟩
      · rintro ⟨w, ⟨h1, h2⟩, h3⟩; exact ⟨w, h1, h2, h3⟩
    simp only at h
    split at h
    · -- no answer of the answer block is possible: the family is empty
      rename_i hnone
      simp only [Outcome.verdict.injEq] at h
      obtain ⟨rfl, -⟩ := h
      symm
      rw [semanticAnswer_noAdmissible_iff]
      rintro ⟨W, hW⟩
      have ha := (hposs (answerOf I q W)).mp ⟨W, hW, rfl⟩
      have := (hpA (answerOf I q W)).mpr ha.1
      have hn : ((Reference.possOf F S).yes = false ∧ (Reference.possOf F S).no = false) ∧
          (Reference.possOf F S).inap = false := by
        simpa using hnone
      obtain ⟨⟨hy, hn'⟩, hi⟩ := hn
      cases e : answerOf I q W <;> rw [e] at this <;> simp only [Poss.has] at this
      · rw [hy] at this; cases this
      · rw [hn'] at this; cases this
      · rw [hi] at this; cases this
    · rename_i hsome
      generalize eR : solveBlock I.gdom (cs.filter (fun c => !inside P c)) (V.filter (fun u => !P u)) _
        (fun u => !P u && (σ u).isNone) (fun _ => false) b = rR at h
      cases rR with
      | exhausted i ops => simp at h
      | done F' S' opsR mxR =>
        obtain ⟨vsR, hsubR, hextR, posR, lastR, hposR, hrunR⟩ :=
          solveBlock_spec I.gdom _ _ _ _ _ b (hcovOut V hVc) eR
        have hsat : S' ≠ [] ↔ ∃ w, Sol (V1.filter (fun u => !P u)) I.gdom
            (cs.filter (fun c => !inside P c)) w := by
          obtain ⟨-, hS⟩ := run_spec hposR hrunR
          have e1 := sat_list_iff I.gdom (cs.filter (fun c => !inside P c)) (V.filter (fun u => !P u)) vsR
            (hcovOut V hVc) hsubR (fun u hu hn => by
              rcases hextR u hu with h1 | h1
              · exact absurd h1 hn
              · exact hextra (fun u => !P u) u h1 hn)
          have e2 := sat_lists_iff I.gdom (cs.filter (fun c => !inside P c)) (V.filter (fun u => !P u))
            (V1.filter (fun u => !P u)) (hcovOut V hVc) (hcovOut V1 hcovV1)
            (hdiff1 (fun u => !P u)) (hdiff2 (fun u => !P u))
          rw [← e2, ← e1]
          constructor
          · intro hne
            obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S' hne
            obtain ⟨w, h1, h2, -⟩ := (hS s).mp hs
            exact ⟨w, h1, h2⟩
          · rintro ⟨w, h1, h2⟩ he
            have := (hS (F'.map w)).mpr ⟨w, h1, h2, rfl⟩
            rw [he] at this; cases this
        simp only at h
        split at h
        · rename_i hemp
          simp only [Outcome.verdict.injEq] at h
          obtain ⟨rfl, -⟩ := h
          symm
          rw [semanticAnswer_noAdmissible_iff]
          rintro ⟨W, hW⟩
          have ha := (hposs (answerOf I q W)).mp ⟨W, hW, rfl⟩
          have : S' ≠ [] := hsat.mpr ha.2
          exact this (List.isEmpty_iff.mp hemp)
        · rename_i hne
          simp only [Outcome.verdict.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hS' : S' ≠ [] := by simpa using hne
          have hrest := hsat.mp hS'
          have key : ∀ a, (Reference.possOf F S).has a = (possSem I q).has a := by
            intro a
            rw [Bool.eq_iff_iff, hpA a, possSem_has, hposs a]
            exact ⟨fun h1 => ⟨h1, hrest⟩, fun h1 => h1.1⟩
          have hpe : Reference.possOf F S = possSem I q := by
            have k1 := key .yes; have k2 := key .no; have k3 := key .inapplicable
            simp only [Poss.has] at k1 k2 k3
            generalize Reference.possOf F S = p1 at k1 k2 k3
            generalize possSem I q = p2 at k1 k2 k3
            cases p1; cases p2
            simp only at k1 k2 k3
            rw [k1, k2, k3]
          rw [semanticAnswer, hpe]

/-- A certified fixing never fixes the answer or a reference variable. -/
theorem certifiedFixing_ref (cs : List G) (d : Nat) : (certifiedFixing cs).1 (.ref d) = none := by
  unfold certifiedFixing
  simp only
  split <;> simp [fixingOf, apparent]

theorem certifiedFixing_ans (cs : List G) : (certifiedFixing cs).1 .ans = none := by
  unfold certifiedFixing
  simp only
  split <;> simp [fixingOf, apparent]

theorem varsOf_spec (I : Input) (σ : Fixing) (cs0 : List G) (hr : ∀ d, σ (.ref d) = none)
    (ha : σ .ans = none) :
    (∀ c ∈ reduceG σ cs0, ∀ u ∈ c.vars, u ∈ varsOf I (reduceG σ cs0)) ∧
    GV.ans ∈ varsOf I (reduceG σ cs0) ∧
    (∀ u ∈ varsOf I (reduceG σ cs0), σ u = none) ∧
    (∀ d < I.nDesc, GV.ref d ∈ varsOf I (reduceG σ cs0)) := by
  refine ⟨fun c hc u hu => ?_, by simp [varsOf], fun u hu => ?_, fun d hd => ?_⟩
  · simp only [varsOf, List.mem_cons, List.mem_append, List.mem_flatMap]
    exact Or.inr (Or.inl ⟨c, hc, hu⟩)
  · simp only [varsOf, List.mem_cons, List.mem_append, List.mem_flatMap] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩ | hu
    · exact ha
    · obtain ⟨c0, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
      exact (vars_fixG σ c0 u hu).2
    · simp only [Input.refVars, List.mem_map] at hu
      obtain ⟨d, -, rfl⟩ := hu
      exact hr d
  · simp [varsOf, Input.refVars, hd]

/-- **Soundness of the closure procedure.**  Whatever the state allowance, every verdict it
returns on an input with an acyclic organization is the declarative semantic answer. -/
theorem closureRun_sound (I : Input) (q : Question) (b : Option Nat)
    (hc : I.org.H.acyclicCheck = true) {v : Verdict} (h : closureRun I q b = .verdict v) :
    v = semanticAnswer I q := by
  rw [closureRun_eq] at h
  obtain ⟨hσ, hm⟩ := certifiedFixing_ok I (I.constraintsG2 q)
  obtain ⟨hsep, hP⟩ := partOf_sep (reduceG (certifiedFixing (I.constraintsG2 q)).1 (I.constraintsG2 q))
  obtain ⟨hVc, hVa, hVf, hVr⟩ := varsOf_spec I _ (I.constraintsG2 q)
    (certifiedFixing_ref _) (certifiedFixing_ans _)
  exact closureCore_sound I q hc _ hσ hm _ hsep hP _ hVc hVa hVf hVr _ (fastDom_eq I) b h

/-- **Counted work of the whole closure procedure**: a verdict under the counted-work allowance `w`
was reached with at most `w` counted operations over its two searches.  Validation, grounding,
the elimination of couplings and ordering are not counted. -/
theorem closureRunW_done_ops {I : Input} {q : Question} {b : Option Nat} {w : Nat} {v : Verdict}
    (h : (closureRunW I q b (some w)).1 = .verdict v) : (closureRunW I q b (some w)).2 ≤ w := by
  unfold closureRunW at h ⊢
  exact closureCoreW_ops h

/-- **Soundness under a counted-work allowance as well.** -/
theorem closureRunW_sound (I : Input) (q : Question) (b w : Option Nat)
    (hc : I.org.H.acyclicCheck = true) {v : Verdict} (h : (closureRunW I q b w).1 = .verdict v) :
    v = semanticAnswer I q :=
  closureRun_sound I q b hc (closureRunW_verdict h)

/-- With no allowance the core always returns a verdict. -/
theorem closureCore_none_verdict (σ : Fixing) (cs : List G) (P : GV → Bool) (V : List GV)
    (dom : GV → List Nat) : ∃ v, (closureCore σ cs P V dom none).1 = .verdict v := by
  unfold closureCore
  simp only
  obtain ⟨F, S, ops, mx, hA⟩ := solveBlock_none_done dom (cs.filter (inside P)) (V.filter P)
    (blockOrder (cs.filter (inside P)) [GV.ans] (V.filter P))
    (fun u => P u && (σ u).isNone) (· == .ans)
  rw [hA]
  simp only
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨F', S', ops', mx', hR⟩ := solveBlock_none_done dom (cs.filter (fun c => !inside P c))
      (V.filter (fun u => !P u))
      (blockOrder (cs.filter (fun c => !inside P c)) [] (V.filter (fun u => !P u)))
      (fun u => !P u && (σ u).isNone) (fun _ => false)
    rw [hR]
    simp only
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- **Completeness.**  With no state allowance the closure procedure returns the semantic
answer. -/
theorem closureRun_complete (I : Input) (q : Question) (hc : I.org.H.acyclicCheck = true) :
    closureRun I q none = .verdict (semanticAnswer I q) := by
  obtain ⟨v, hv⟩ := closureCore_none_verdict (certifiedFixing (I.constraintsG2 q)).1
    (reduceG (certifiedFixing (I.constraintsG2 q)).1 (I.constraintsG2 q))
    (partOf (reduceG (certifiedFixing (I.constraintsG2 q)).1 (I.constraintsG2 q)))
    (varsOf I (reduceG (certifiedFixing (I.constraintsG2 q)).1 (I.constraintsG2 q))) (fastDom I)
  rw [← closureRun_eq] at hv
  rw [hv, closureRun_sound I q none hc hv]

/-- The core never returns `unsupported`. -/
theorem closureCore_ne_unsupported (σ : Fixing) (cs : List G) (P : GV → Bool) (V : List GV)
    (dom : GV → List Nat) (b : Option Nat) (r : Reason) :
    (closureCore σ cs P V dom b).1 ≠ .unsupported r := by
  unfold closureCore
  simp only
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split <;> simp

theorem closureCoreW_ne_unsupported (σ : Fixing) (cs : List G) (P : GV → Bool) (V : List GV)
    (dom : GV → List Nat) (b w : Option Nat) (r : Reason) :
    (closureCoreW σ cs P V dom b w).1 ≠ .unsupported r := by
  unfold closureCoreW
  simp only
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split <;> simp

/-- With an allowance the outcome is the semantic answer or `exhausted`, nothing else. -/
theorem closureRun_cases (I : Input) (q : Question) (hc : I.org.H.acyclicCheck = true)
    (b : Option Nat) :
    closureRun I q b = .verdict (semanticAnswer I q) ∨ ∃ k i, closureRun I q b = .exhausted k i := by
  cases h : closureRun I q b with
  | verdict v => exact Or.inl (by rw [closureRun_sound I q b hc h])
  | exhausted k i => exact Or.inr ⟨k, i, rfl⟩
  | unsupported r =>
    rw [closureRun_eq] at h
    exact absurd h (closureCore_ne_unsupported _ _ _ _ _ b r)


end Inquiry
