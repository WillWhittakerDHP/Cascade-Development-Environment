import Cascade.Public

/-!
# Extended measurements: validation of organizations, `which` questions, tree-shaped constraints

`bench4 FAMILY N K [SEED]` builds one input and prints JSON lines.  Every timed path reports all
samples (`ns_samples`, up to five; a sample over 1 s ends the series) and their median.  Families:

* `treeshuf N K SEED` — the heap-indexed binary tree of `¬coref` constraints in a deterministic
  shuffle of its edges (`SEED` 0 is breadth-first order, 1 is reversed breadth-first);
* `which N K`, `whichcoupled N K`, `whichclique N K` — `which` over the free fan, the fan with one
  coupling, and pairwise-distinct descriptions;
* `deep N K`, `deepcycle N K` — a containment chain of `N` blobs (and the same with a cycle);
* `part N K`, `partbad N K`, `partsame N K` — a whole with two orthogonal components holding `N`
  atomic blobs; the same with one blob shared across the components (not well formed); the same
  with the two parts in one component (well formed);
* `fanmu N K` — the flat fan with two atomic blobs placing one bearer (not well formed).
-/

open Cascade Cascade.Answer

def nowNs : IO Nat := IO.monoNanosNow
def emit (s : String) : IO Unit := do IO.println s; (← IO.getStdout).flush

/-- All samples (up to 5; a sample over 1 s ends the series) and their median. -/
def samples (f : Nat → Nat) : IO (List Nat × Nat) := do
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
  return (ts.toList, sorted[sorted.size / 2]! + acc % 1)

def esc (s : String) : String := "\"" ++ ((s.replace "\"" "'").replace "\n" " ") ++ "\""

def jsonLine (fam path : String) (N K S : Nat) (fields : List (String × String)) : String :=
  let base := [("family", esc fam), ("path", esc path), ("N", toString N), ("K", toString K), ("seed", toString S)]
  "{" ++ String.intercalate ", " ((base ++ fields).map fun (k, v) => s!"\"{k}\": {v}") ++ "}"

def listStr (l : List Nat) : String := "[" ++ String.intercalate ", " (l.map toString) ++ "]"

def replyStr : Reply → String
  | .polar (.answered v r) => s!"{reprStr v} by {reprStr r}"
  | .polar (.refused rf) => s!"refused {reprStr rf}"
  | .which (.answered st r) =>
      s!"which[{st.length}] yes-possible={(st.filter (fun e => e.2.poss.has .yes)).length} statuses-hash={hash (reprStr st)} by {reprStr r}"
  | .which (.refused rf) => s!"refused {reprStr rf}"
  | _ => "other"

/-! ## Inputs -/

def fanOrg (K : Nat) : Org :=
  ⟨K + 1, ⟨fun x => if x.val = 0 then (List.range K).filterMap (fun i =>
      if h : i + 1 < K + 1 then some ⟨i + 1, h⟩ else none) else [], fun _ _ => 0, []⟩,
    fun x => if x.val = 0 then [] else [x.val - 1]⟩

def freeFan (N K : Nat) : Input :=
  ⟨N, List.replicate N (none :: (List.range K).map some), fanOrg K, [], [], [], []⟩

def mustRefer (N K : Nat) : List (List (Option Nat)) := List.replicate N ((List.range K).map some)

def neq (i j : Nat) : Fml := .not (.coref (.d i) (.d j))

def qRegion : Question := ⟨.tt, .constituent 1 (.d 0)⟩

/-- A deterministic linear congruential generator. -/
def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

/-- Fisher–Yates with the generator. -/
def shuffle {α} (l : List α) (seed : Nat) : List α := Id.run do
  let mut a := l.toArray
  let mut s := seed
  for i in [0:a.size] do
    let j := a.size - 1 - i
    s := lcg s
    let k := s % (j + 1)
    a := a.swapIfInBounds j k
  return a.toList

def treeEdges (N : Nat) : List (Nat × Nat) := (List.range N).tail.map (fun i => ((i - 1) / 2, i))

/-- Seed 0: breadth-first; seed 1: reversed; otherwise a shuffle with that seed. -/
def treeShuf (N K S : Nat) : Input :=
  let es := match S with
    | 0 => treeEdges N
    | 1 => (treeEdges N).reverse
    | s => shuffle (treeEdges N) s
  ⟨N, mustRefer N K, fanOrg K, [], [], es.map (fun (p, c) => neq p c), []⟩

def coupledFan (N K : Nat) : Input := { freeFan N K with constraints := [neq 0 1] }

def clique (N K : Nat) : Input :=
  ⟨N, mustRefer N K, fanOrg K, [], [],
    (List.range N).flatMap (fun i => (List.range N).filterMap (fun j => if i < j then some (neq i j) else none)), []⟩

/-- A containment chain `0 ⊃ 1 ⊃ … ⊃ N-1`; the last blob holds bearer 0, blob `N - 2` also
holds an atomic sibling `N` holding bearer 1. -/
def deepOrg (N : Nat) (cyc : Bool) : Org :=
  ⟨N + 1, ⟨fun x =>
      if x.val + 2 < N then (if h : x.val + 1 < N + 1 then [⟨x.val + 1, h⟩] else [])
      else if x.val + 2 = N then
        (if h : x.val + 1 < N + 1 then [⟨x.val + 1, h⟩] else []) ++ (if h : N < N + 1 then [⟨N, h⟩] else [])
      else if cyc ∧ x.val + 1 = N then (if h : 0 < N + 1 then [⟨0, h⟩] else [])
      else [], fun _ _ => 0, []⟩,
    fun x => if x.val + 1 = N then [0] else if x.val = N then [1] else []⟩

def deepInput (N : Nat) (cyc : Bool) : Input :=
  ⟨2, [[none, some 0, some 1], [none, some 0, some 1]], deepOrg N cyc, [], [], [], []⟩

/-- A whole `0` with parts `1` and `2` in components `0` and `1` (`same`: one component); part 1
holds atomic blobs `3 … 3+h-1`, part 2 the rest; with `bad`, the first atomic blob of part 2 is
also a child of part 1 (shared across orthogonal components). -/
def partOrg (N : Nat) (bad same : Bool) : Org :=
  let h := N / 2
  ⟨N + 3, ⟨fun x =>
      if x.val = 0 then
        (if h0 : 1 < N + 3 then [⟨1, h0⟩] else []) ++ (if h0 : 2 < N + 3 then [⟨2, h0⟩] else [])
      else if x.val = 1 then
        (List.range h).filterMap (fun i => if hi : i + 3 < N + 3 then some ⟨i + 3, hi⟩ else none) ++
          (if bad then (if hi : h + 3 < N + 3 then [⟨h + 3, hi⟩] else []) else [])
      else if x.val = 2 then
        (List.range (N - h)).filterMap (fun i => if hi : i + h + 3 < N + 3 then some ⟨i + h + 3, hi⟩ else none)
      else [],
    fun x y => if same then 0 else if x.val = 0 ∧ y.val = 2 then 1 else 0, []⟩,
    fun x => if x.val ≥ 3 then [x.val - 3] else []⟩

def partInput (N : Nat) (bad same : Bool) : Input :=
  ⟨2, [[none, some 0, some 1], [none, some 0, some 1]], partOrg N bad same, [], [], [], []⟩

/-- The flat fan with atomic blobs 1 and 2 both placing bearer 0. -/
def fanMu (K : Nat) : Input :=
  ⟨2, [[none, some 0, some 1], [none, some 0, some 1]],
    { fanOrg K with μ := fun x => if x.val = 0 then [] else if x.val = 2 then [0] else [x.val - 1] }, [], [], [], []⟩

/-! ## Paths -/

def timeAsk (fam : String) (N K S : Nat) (p : AskPolicy) (pname : String) (q : Ask) : IO Unit := do
  let (ts, m) ← samples fun i => (replyStr (askWith (if i == 1000000 then AskPolicy.strict else p) q)).length
  emit (jsonLine fam s!"ask[{pname}]" N K S [("result", esc (replyStr (askWith p q))),
    ("ns_median", toString m), ("ns_samples", listStr ts)])

def timeClosure (fam : String) (N K S : Nat) (I : Input) (q : Question) (b : Option Nat) : IO Unit := do
  let t0 ← nowNs
  let (o, st) := Inquiry.closureRunStats I q b
  let n := (reprStr o).length + (reprStr st).length
  let t1 ← nowNs
  emit (jsonLine fam s!"closure[{reprStr b}]" N K S [("result", esc (reprStr o)), ("ns_total", toString (t1 - t0)),
    ("answerVars", toString st.answerVars), ("restVars", toString st.restVars),
    ("opsAnswer", toString st.opsAnswer), ("opsRest", toString st.opsRest),
    ("maxStates", toString st.maxStates), ("force", toString n)])

def timeReference (fam : String) (N K S : Nat) (I : Input) (q : Question) (b : Option Nat) : IO Unit := do
  let t0 ← nowNs
  let (o, st) := Reference.runStats I (.polar q) b
  let n := (reprStr o).length
  let t1 ← nowNs
  emit (jsonLine fam s!"reference[{reprStr b}]" N K S [("result", esc (reprStr o)),
    ("ns_total", toString (t1 - t0)), ("ops", toString st.ops), ("maxStates", toString st.maxStates),
    ("force", toString n)])

def timeChecks (fam : String) (N K S : Nat) (I : Input) : IO Unit := do
  let vary (i : Nat) : Input := { I with nDesc := I.nDesc + (if i == 1000000 then 1 else 0) }
  let (tw, mw) ← samples fun i => if (vary i).checkWF then 1 else 0
  let (tor, mo) ← samples fun i => if (vary i).org.wellFormed then 1 else 0
  let (ta, ma) ← samples fun i => if (vary i).org.H.acyclicCheck then 1 else 0
  let (td, md) ← samples fun i => if (vary i).org.H.disjointSource then 1 else 0
  emit (jsonLine fam "checks" N K S [("checkWF", toString I.checkWF), ("ns_checkWF", toString mw),
    ("ns_checkWF_samples", listStr tw), ("ns_wellFormed", toString mo), ("ns_wellFormed_samples", listStr tor),
    ("ns_acyclicCheck", toString ma), ("ns_acyclicCheck_samples", listStr ta),
    ("ns_disjointSource", toString md), ("ns_disjointSource_samples", listStr td)])

def polarAll (fam : String) (N K S : Nat) (I : Input) (q : Question) : IO Unit := do
  timeAsk fam N K S AskPolicy.default "default" (.polar ⟨I, q⟩)
  timeAsk fam N K S AskPolicy.strict "strict" (.polar ⟨I, q⟩)
  timeClosure fam N K S I q (some AskPolicy.default.states)

def orgAll (fam : String) (N K S : Nat) (I : Input) (withRef : Bool) : IO Unit := do
  timeChecks fam N K S I
  timeAsk fam N K S AskPolicy.default "default" (.polar ⟨I, qRegion⟩)
  timeAsk fam N K S AskPolicy.default "default,q2" (.polar ⟨I, ⟨.tt, .coref (.d 0) (.d 1)⟩⟩)
  if withRef then timeReference fam N K S I qRegion (some AskPolicy.default.states)

def main (args : List String) : IO UInt32 := do
  let (fam, N, K, S) := match args with
    | [f, a, b] => (f, a.toNat!, b.toNat!, 0)
    | [f, a, b, c] => (f, a.toNat!, b.toNat!, c.toNat!)
    | _ => ("", 0, 0, 0)
  match fam with
  | "treeshuf" =>
    polarAll fam N K S (treeShuf N K S) qRegion
    if N ≤ 31 then timeReference fam N K S (treeShuf N K S) qRegion (some AskPolicy.default.states)
  | "which" => timeAsk fam N K S AskPolicy.default "default" (.which ⟨freeFan N K, .tt, .constituent 1 (.v 0)⟩)
  | "whichcoupled" =>
    timeAsk fam N K S AskPolicy.default "default" (.which ⟨coupledFan N K, .tt, .constituent 1 (.v 0)⟩)
    timeAsk fam N K S AskPolicy.strict "strict" (.which ⟨coupledFan N K, .tt, .constituent 1 (.v 0)⟩)
  | "whichclique" =>
    timeAsk fam N K S AskPolicy.default "default" (.which ⟨clique N K, .tt, .constituent 1 (.v 0)⟩)
    timeAsk fam N K S AskPolicy.strict "strict" (.which ⟨clique N K, .tt, .constituent 1 (.v 0)⟩)
  | "deep" => orgAll fam N K S (deepInput N false) (N ≤ 100)
  | "deepcycle" => orgAll fam N K S (deepInput N true) false
  | "part" => orgAll fam N K S (partInput N false false) (N ≤ 100)
  | "partbad" => orgAll fam N K S (partInput N true false) false
  | "partsame" => orgAll fam N K S (partInput N true true) false
  | "fanmu" => orgAll fam N K S (fanMu K) false
  | _ => IO.eprintln "usage: bench4 FAMILY N K [SEED]"; return 2
  return 0
