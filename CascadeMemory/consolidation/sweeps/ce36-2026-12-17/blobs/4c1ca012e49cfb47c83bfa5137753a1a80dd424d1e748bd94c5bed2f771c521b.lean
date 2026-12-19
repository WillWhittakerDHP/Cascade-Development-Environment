import CE22.WhichApp
import CE22.WhichLow
import CE22.Inputs

/-! Timing of the two reference operations only (no `Cascade.Ask` import). Run twice to see noise. -/

namespace CE22.Bench2
open Cascade Cascade.Answer

def timeIt (f : Unit → String) : IO (Nat × String) := do
  let mut ts : Array Nat := #[]
  let mut out := ""
  for _ in [0:5] do
    let t0 ← IO.monoNanosNow
    let s ← IO.lazyPure f
    if s.length == 0 then IO.println "empty"
    let t1 ← IO.monoNanosNow
    ts := ts.push ((t1 - t0) / 1000)
    out := s
  let sorted := ts.qsort (· < ·)
  return (sorted[2]!, out)

def short : Verdict → String
  | .noAdmissible => "∅"
  | .determined .yes => "Y"
  | .determined .no => "N"
  | .determined .inapplicable => "I"
  | .underdetermined _ => "?"

def showOut : RouteOut WhichStatus → String
  | .answer st => String.intercalate "" (st.map fun e => short e.2)
  | .decline d => s!"decline {reprStr d}"

def showLow : Except Nat (List (Nat × Verdict)) → String
  | .ok st => String.intercalate "" (st.map fun e => short e.2)
  | .error x => s!"stopped at {x}"

#eval show IO Unit from do
  for round in [1, 2] do
    IO.println s!"-- round {round}"
    for (nm, (I, κ, p)) in CE22.Inputs.all do
      let (t1, s1) ← timeIt fun _ => showOut (CE22.appWhich I κ p none)
      let (t2, s2) ← timeIt fun _ => showLow (CE22.Low.lowWhich I κ p)
      IO.println s!"{nm}: appWhich none {t1} us {s1} | lowWhich {t2} us {s2}"

end CE22.Bench2
