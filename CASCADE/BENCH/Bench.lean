import Cascade.Public

/-!
# Measurements of the public entry on generated families

`bench FAMILY N K` builds one input from command-line sizes and prints JSON lines: whole-path
`Cascade.ask` (default policy), the relevance-closure procedure `Inquiry.closureRunStats`
(unbudgeted, with its own counters), and the reference `Cascade.Reference.runStats` where asked.
Wall-clock nanoseconds are medians of up to 5 runs (a run over 1 s ends the series).
-/

open Cascade Cascade.Answer

def nowNs : IO Nat := IO.monoNanosNow
def emit (s : String) : IO Unit := do IO.println s; (← IO.getStdout).flush

def medianNs (f : Nat → Nat) : IO (Nat × Nat) := do
  let mut ts : Array Nat := #[]
  let mut acc := 0
  for i in [0:5] do
    let t0 ← nowNs
    let r := f i
    acc := acc + r
    let t1 ← nowNs
    ts := ts.push (t1 - t0)
    if t1 - t0 > 1000000000 then break
  let sorted := ts.qsort (· < ·)
  return (sorted[sorted.size / 2]!, ts.size + acc % 1)

def esc (s : String) : String := "\"" ++ ((s.replace "\"" "'").replace "\n" " ") ++ "\""

def jsonLine (fam path : String) (N K : Nat) (fields : List (String × String)) : String :=
  let base := [("family", esc fam), ("path", esc path), ("N", toString N), ("K", toString K)]
  "{" ++ String.intercalate ", " ((base ++ fields).map fun (k, v) => s!"\"{k}\": {v}") ++ "}"

def replyStr : Reply → String
  | .polar (.answered v r) => s!"{reprStr v} by {reprStr r}"
  | .polar (.refused rf) => s!"refused {reprStr rf}"
  | .which (.answered st r) =>
      s!"which[{st.length}] yes-possible={(st.filter (fun e => e.2.poss.has .yes)).length} by {reprStr r}"
  | .which (.refused rf) => s!"refused {reprStr rf}"
  | _ => "other"

/-! ## Inputs -/

/-- `K` atomic blobs `1 … K` under a whole `0`; blob `i+1` holds bearer `i`. -/
def fanOrg (K : Nat) : Org :=
  ⟨K + 1, ⟨fun x => if x.val = 0 then (List.range K).filterMap (fun i =>
      if h : i + 1 < K + 1 then some ⟨i + 1, h⟩ else none) else [], fun _ _ => 0, []⟩,
    fun x => if x.val = 0 then [] else [x.val - 1]⟩

/-- (a) existence coupling only: `N` descriptions, each nothing or one of `K` shared bearers. -/
def freeFan (N K : Nat) : Input :=
  ⟨N, List.replicate N (none :: (List.range K).map some), fanOrg K, [], [], [], []⟩

def qRegion : Question := ⟨.tt, .constituent 1 (.d 0)⟩
def qCoref01 : Question := ⟨.tt, .coref (.d 0) (.d 1)⟩

/-- (d) one binary constraint: d0 and d1 do not co-refer. -/
def coupledFan (N K : Nat) : Input := { freeFan N K with constraints := [.not (.coref (.d 0) (.d 1))] }

/-- Descriptions that must refer, each to one of `K` shared bearers. -/
def mustRefer (N K : Nat) : List (List (Option Nat)) := List.replicate N ((List.range K).map some)

/-- (c) attribute claims on shared bearers, conflicting: description `i` (source `i`, strict)
says attribute 0 is `i % 2 == 0`.  Genuine coupling: `val 0 b` occurs with both polarities. -/
def attrConflict (N K : Nat) : Input :=
  ⟨N, mustRefer N K, fanOrg K,
    (List.range N).map (fun i => ⟨i, i, 0, i % 2 == 0⟩),
    (List.range N).map (fun i => (i, Policy.strict)), [], []⟩

/-- Control: the same reports, all claiming `true` — apparent coupling (one polarity). -/
def attrAgree (N K : Nat) : Input :=
  { attrConflict N K with reports := (List.range N).map (fun i => ⟨i, i, 0, true⟩) }

def neq (i j : Nat) : Fml := .not (.coref (.d i) (.d j))

/-- (d) a path of disequalities d0 ≠ d1 ≠ … ≠ d(N-1). -/
def chainNeq (N K : Nat) : Input :=
  ⟨N, mustRefer N K, fanOrg K, [], [], (List.range (N - 1)).map (fun i => neq i (i + 1)), []⟩

/-- (e) the same path closed into a cycle. -/
def cycleNeq (N K : Nat) : Input :=
  { chainNeq N K with constraints := (chainNeq N K).constraints ++ [neq (N - 1) 0] }

/-- A complete binary tree of disequalities (heap indexing), constraints in breadth-first order. -/
def treeBfs (N K : Nat) : Input :=
  ⟨N, mustRefer N K, fanOrg K, [], [], (List.range N).tail.map (fun i => neq ((i - 1) / 2) i), []⟩

/-- Preorder of the heap-indexed binary tree on `N` nodes, as parent–child edges. -/
partial def preEdges (N i : Nat) : List (Nat × Nat) :=
  let kids := [2 * i + 1, 2 * i + 2].filter (· < N)
  kids.flatMap (fun c => (i, c) :: preEdges N c)

/-- The same tree, constraints in depth-first (preorder) order. -/
def treeDfs (N K : Nat) : Input :=
  { treeBfs N K with constraints := (preEdges N 0).map (fun (p, c) => neq p c) }

/-- All pairs distinct (pigeonhole when `N > K`). -/
def clique (N K : Nat) : Input :=
  ⟨N, mustRefer N K, fanOrg K, [], [],
    (List.range N).flatMap (fun i => (List.range N).filterMap (fun j => if i < j then some (neq i j) else none)), []⟩

/-- Many irrelevant regions: `K` blobs, two candidate bearers per description. -/
def wideInput (N K : Nat) : Input :=
  ⟨N, List.replicate N [none, some 0, some 1], fanOrg K, [], [], [], []⟩

/-! ## Paths -/

def timeAsk (fam : String) (N K : Nat) (p : AskPolicy) (pname : String) (q : Ask) : IO Unit := do
  let (t, reps) ← medianNs fun i => (replyStr (askWith (if i == 1000000 then AskPolicy.strict else p) q)).length
  emit (jsonLine fam s!"ask[{pname}]" N K [("result", esc (replyStr (askWith p q))),
    ("ns_total", toString t), ("reps", toString reps)])

def timeValidate (fam : String) (N K : Nat) (I : Input) (q : Question) : IO Unit := do
  let vary (i : Nat) : Input := { I with nDesc := I.nDesc + (if i == 1000000 then 1 else 0) }
  let (tv, _) ← medianNs fun i => (reprStr (validatePolar ⟨vary i, q⟩)).length
  let (tw, _) ← medianNs fun i => if (vary i).checkWF then 1 else 0
  let (ta, _) ← medianNs fun i => if (vary i).org.H.acyclicCheck then 1 else 0
  let (tc, reps) ← medianNs fun i =>
    if (Combined.Public.wfC (vary i) (Ops.tabC (vary i).org).val).val then 1 else 0
  emit (jsonLine fam "validation" N K [("ns_validatePolar", toString tv), ("ns_checkWF", toString tw),
    ("ns_acyclicCheck", toString ta), ("ns_wfC", toString tc), ("reps", toString reps)])

def timeClosure (fam : String) (N K : Nat) (I : Input) (q : Question) : IO Unit := do
  let t0 ← nowNs
  let (o, st) := Inquiry.closureRunStats I q none
  let n := (reprStr o).length + (reprStr st).length
  let t1 ← nowNs
  emit (jsonLine fam "closure(unbudgeted)" N K [("result", esc (reprStr o)), ("ns_total", toString (t1 - t0)),
    ("fixedVars", toString st.fixedVars), ("certified", toString st.certified),
    ("separated", toString st.separated), ("answerVars", toString st.answerVars),
    ("answerCons", toString st.answerCons), ("restVars", toString st.restVars),
    ("restCons", toString st.restCons), ("opsAnswer", toString st.opsAnswer),
    ("opsRest", toString st.opsRest), ("maxStates", toString st.maxStates), ("force", toString n)])

def timeReference (fam : String) (N K : Nat) (I : Input) (q : Question) : IO Unit := do
  let t0 ← nowNs
  let (o, st) := Reference.runStats I (.polar q) none
  let n := (reprStr o).length
  let t1 ← nowNs
  emit (jsonLine fam "reference(unbudgeted)" N K [("result", esc (reprStr o)),
    ("ns_total", toString (t1 - t0)), ("ops", toString st.ops), ("maxStates", toString st.maxStates),
    ("groundVars", toString st.nVars), ("force", toString n)])

def polarFamily (fam : String) (N K : Nat) (I : Input) (q : Question) (withRef : Bool) : IO Unit := do
  timeAsk fam N K AskPolicy.default "default" (.polar ⟨I, q⟩)
  timeAsk fam N K AskPolicy.strict "strict" (.polar ⟨I, q⟩)
  timeClosure fam N K I q
  if withRef then timeReference fam N K I q

def main (args : List String) : IO UInt32 := do
  match args with
  | [fam, sN, sK] =>
    let N := sN.toNat!
    let K := sK.toNat!
    match fam with
    | "fan" => polarFamily fam N K (freeFan N K) qRegion false
    | "fanref" => timeReference fam N K (freeFan N K) qRegion
    | "fancoref" => polarFamily fam N K (freeFan N K) qCoref01 false
    | "coupled" => polarFamily fam N K (coupledFan N K) qRegion false
    | "coupledref" => timeReference fam N K (coupledFan N K) qRegion
    | "attr" => polarFamily fam N K (attrConflict N K) qRegion false
    | "attrref" => timeReference fam N K (attrConflict N K) qRegion
    | "attragree" => polarFamily fam N K (attrAgree N K) qRegion false
    | "chain" => polarFamily fam N K (chainNeq N K) qRegion false
    | "cycle" => polarFamily fam N K (cycleNeq N K) qRegion false
    | "treebfs" => polarFamily fam N K (treeBfs N K) qRegion false
    | "treedfs" => polarFamily fam N K (treeDfs N K) qRegion false
    | "clique" => polarFamily fam N K (clique N K) qRegion false
    | "wide" =>
      timeValidate fam N K (wideInput N K) qRegion
      timeAsk fam N K AskPolicy.default "default" (.polar ⟨wideInput N K, qRegion⟩)
    | "which" =>
      timeAsk fam N K AskPolicy.default "default" (.which ⟨freeFan N K, .tt, .constituent 1 (.v 0)⟩)
    | _ => IO.eprintln s!"unknown family {fam}"; return 2
    return 0
  | _ => IO.eprintln "usage: bench FAMILY N K"; return 2
