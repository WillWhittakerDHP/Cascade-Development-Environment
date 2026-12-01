import Cascade.Ask
import Cascade.Json

/-!
# `cascade` — the command-line driver

`cascade [--strict] [--reference] FILE.json …` — each file holds
`{"input": …, "query": … | "queries": […], "allowance": n}`.

* **Default:** every query is asked through `Cascade.ask` — `Cascade.askWith` with the default
  policy, or with `"allowance": n` as the state allowance of its searches — and one JSON line is
  printed: the setting, and either the answer with the route that produced it or the refusal with
  every reason.  `--strict` uses `Cascade.AskPolicy.strict` (no reference fallback).
* **`--reference`** (diagnostics): runs the reference evaluator `Cascade.Reference.run` instead,
  with `"allowance"` as its state budget (`null` or absent: unbudgeted), and prints its outcome with
  the instrumentation of the search (operation counter, peak states, ground sizes, phase timings).

The JSON adapter expresses polar and `which` questions; any other kind is rejected at the parser
boundary with a message (`Cascade.Json.parseQuery`).  An unknown field of the file, the input or a
query, and an unknown option, are errors (`Cascade.Json.checkKeys`); nothing is silently ignored.  The correctness theorems are about the parsed
input and question.
-/

open Lean Cascade Cascade.Json Cascade.Answer

def timeIt {α} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := f ()
  let t1 ← IO.monoNanosNow
  pure (r, t1 - t0)

def verdictJson (v : Verdict) : Json := outcomeJson (.verdict v)

def declineJson : Decline → Json
  | .malformed w => Json.mkObj [("reason", "malformed"), ("what", w)]
  | .outOfScope w => Json.mkObj [("reason", "outOfScope"), ("what", w)]
  | .unsupported w => Json.mkObj [("reason", "unsupported"), ("what", w)]
  | .missingMeaning w => Json.mkObj [("reason", "missingMeaning"), ("what", w)]
  | .outsideClass w => Json.mkObj [("reason", "outsideClass"), ("why", w)]
  | .resource s a => Json.mkObj [("reason", "resource"), ("stage", s), ("allowance", a)]

/-- A refusal, its routes named by their labels. -/
def refusalJson {ι : Type} (label : ι → String) : Refusal ι → Json
  | .invalid d => Json.mkObj [("refused", "invalid"), ("decline", declineJson d)]
  | .allDeclined tried => Json.mkObj [("refused", "allDeclined"), ("tried", Json.arr (tried.map fun (r, d) =>
      Json.mkObj [("route", label r), ("decline", declineJson d)]).toArray)]

/-- A reply of a setting, its routes named by their labels. -/
def outJson {ι α : Type} (label : ι → String) (enc : α → Json) : Out ι α → List (String × Json)
  | .answered a r => [("answer", enc a), ("route", label r)]
  | .refused rf => [("refusal", refusalJson label rf)]

def whichJson (st : WhichStatus) : Json :=
  Json.arr (st.map fun (x, v) => Json.mkObj [("description", x), ("status", verdictJson v)]).toArray

def processFile (strict reference : Bool) (path : String) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let txt ← IO.FS.readFile path
  let j ← match Json.parse txt with
    | .ok j => pure j
    | .error e => throw (IO.userError s!"{path}: JSON error {e}")
  match checkKeys "file" j ["input", "query", "queries", "allowance"] with
    | .ok () => pure ()
    | .error e => throw (IO.userError s!"{path}: {e}")
  let I ← match (do parseInput (← field j "input")) with
    | .ok i => pure i
    | .error e => throw (IO.userError s!"{path}: {e}")
  let rawQs : List Json ← match j.getObjVal? "queries" with
    | .ok qa => match getArr qa with
        | .ok l => pure l
        | .error e => throw (IO.userError s!"{path}: {e}")
    | .error _ => match field j "query" with
        | .ok q => pure [q]
        | .error e => throw (IO.userError s!"{path}: {e}")
  let allowance ← match parseOpt (fieldD j "allowance" Json.null) with
    | .ok b => pure b
    | .error e => throw (IO.userError e)
  let t1 ← IO.monoNanosNow
  for qj in rawQs do
    let nm := fieldD qj "name" (Json.str "")
    match parseQuery qj with
    | .error e =>
      IO.println (Json.mkObj [("file", path), ("name", nm), ("parserBoundary", e)]).compress
    | .ok Q =>
      if reference then
        let ((out, st), tR) ← timeIt (fun _ => Reference.runStats I Q allowance)
        IO.println (Json.mkObj [
          ("file", path), ("name", nm), ("mode", "reference"), ("result", outcomeJson out),
          ("nDesc", I.nDesc), ("nBlobs", I.org.n), ("nReports", I.reports.length),
          ("nConstraints", I.constraints.length), ("groundVars", st.nVars),
          ("groundConstraints", st.nConstraints), ("groundSize", st.constraintSize), ("ops", st.ops),
          ("maxStates", st.maxStates), ("fastOrdering", st.fastPath),
          ("ns_parse", t1 - t0), ("ns_run_total", tR)]).compress
      else
        let base := if strict then AskPolicy.strict else AskPolicy.default
        let pol : AskPolicy := match allowance with
          | some n => { base with states := n }
          | none => base
        let q : Ask := match Q with
          | .polar q => .polar ⟨I, q⟩
          | .which κ p => .which ⟨I, κ, p⟩
        let (reply, tA) ← timeIt (fun _ => askWith pol q)
        let fields : List (String × Json) := match reply with
          | .polar o => [("setting", Json.str "polar")] ++ outJson PolarRoute.label verdictJson o
          | .which o => [("setting", Json.str "which")] ++ outJson WhichRoute.label whichJson o
          | _ => [("setting", Json.str "other")]
        IO.println (Json.mkObj ([("file", Json.str path), ("name", nm)] ++ fields ++
          [("policy", Json.mkObj [("states", toJson pol.states), ("fallback", toJson pol.fallback)]),
           ("ns_parse", toJson (t1 - t0)), ("ns_ask", toJson tA)])).compress

def main (args : List String) : IO UInt32 := do
  let strict := args.contains "--strict"
  let reference := args.contains "--reference"
  let files := args.filter fun a => !a.startsWith "--"
  if let some o := args.find? fun a => a.startsWith "--" && a != "--strict" && a != "--reference" then
    IO.eprintln s!"unknown option {o}; usage: cascade [--strict] [--reference] FILE.json ..."
    return 1
  if files.isEmpty then
    IO.eprintln "usage: cascade [--strict] [--reference] FILE.json ..."
    return 1
  if strict && reference then
    IO.eprintln "--strict and --reference are exclusive"
    return 1
  for a in files do
    processFile strict reference a
  return 0
