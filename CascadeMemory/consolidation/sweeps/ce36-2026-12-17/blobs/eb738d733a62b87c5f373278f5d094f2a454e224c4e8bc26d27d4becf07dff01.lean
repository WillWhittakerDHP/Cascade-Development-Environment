import CE22.WhichApp
import CE22.Inputs
import Cascade.Ask

namespace CE22.Bench
open Cascade Cascade.Answer

/-- wall time (µs) of forcing `f ()` to a string: median of 5 runs, and the result string -/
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

def showAsk : Out WhichRoute WhichStatus → String
  | .answered st r => s!"{String.intercalate "" (st.map fun e => short e.2)} via {r.label}"
  | .refused rf => s!"refused {(reprStr rf).take 80}"

#eval show IO Unit from do
  IO.println s!"SearchPolicy.default = {repr SearchPolicy.default}"
  for (nm, (I, κ, p)) in CE22.Inputs.all do
    IO.println s!"== {nm}: nDesc={I.nDesc} checkWF={I.checkWF} whichOK={Inquiry.whichOK I κ p}"
    let (t, s) ← timeIt fun _ => showOut (CE22.appWhich I κ p none)
    IO.println s!"  appWhich none        {t} us  {s}"
    let (t, s) ← timeIt fun _ => showOut (CE22.appWhich I κ p (some SearchPolicy.default.states))
    IO.println s!"  appWhich (some 1e5)  {t} us  {s}"
    let (t, s) ← timeIt fun _ => showOut (whichReferenceExec SearchPolicy.default.states ⟨I, κ, p⟩)
    IO.println s!"  whichReferenceExec   {t} us  {s}"
    let (t, s) ← timeIt fun _ => showAsk (askIn Setting.which ⟨I, κ, p⟩)
    IO.println s!"  askIn Setting.which  {t} us  {s}"
    let (t, s) ← timeIt fun _ => match ask (.which ⟨I, κ, p⟩) with
      | .which o => showAsk o | _ => "other"
    IO.println s!"  Cascade.ask          {t} us  {s}"

end CE22.Bench
