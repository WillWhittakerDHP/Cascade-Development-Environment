import ce22.Bridge
import Inquiry.Countermodels
/-! Outputs and observed timings of the `which` entries on the release's two-description inputs
`Inquiry.Examples.IA`, `IB` with `κw`, `pw` (investigator-23).  Timings are wall-clock under
`#eval` (the interpreter, with compiled foundation code where available) on the CascadeLab server;
each figure is the total over `reps` repetitions, each repetition on a fresh `Input` copy built
by `rebuild` so that no result is shared between repetitions. -/
open Cascade Cascade.Answer Inquiry.Examples

def showOut : Reply → String
  | .which (.answered st r) => s!"answered by {r.label}: {repr st}"
  | .which (.refused _) => "refused"
  | _ => "other setting"

/-- A copy of the input that the compiler cannot share with the original (description count read
through an opaque identity). -/
@[noinline] def rebuild (I : Input) (k : Nat) : Input := { I with nDesc := I.nDesc + k - k }

#eval s!"IA direct: {repr (CE22.whichDirect IA κw pw)}"
#eval s!"IB direct: {repr (CE22.whichDirect IB κw pw)}"
#eval s!"IA ask: {showOut (ask (.which ⟨IA, κw, pw⟩))}"
#eval s!"IB ask: {showOut (ask (.which ⟨IB, κw, pw⟩))}"
#eval s!"IA strict: {showOut (askWith AskPolicy.strict (.which ⟨IA, κw, pw⟩))}"
#eval s!"IA validate: {repr ((validateWhich ⟨IA, κw, pw⟩).isNone)} wf: {IA.checkWF} whichOK: {Inquiry.whichOK IA κw pw}"

def reps : Nat := 200

#eval show IO Unit from do
  let t0 ← IO.monoNanosNow
  let mut acc := 0
  for k in [0:reps] do
    acc := acc + (CE22.whichDirect (rebuild IB k) κw pw).length
  let t1 ← IO.monoNanosNow
  for k in [0:reps] do
    match ask (.which ⟨rebuild IB k, κw, pw⟩) with
    | .which (.answered st _) => acc := acc + st.length
    | _ => pure ()
  let t2 ← IO.monoNanosNow
  for k in [0:reps] do
    acc := acc + (if (rebuild IB k).checkWF then 1 else 0)
  let t3 ← IO.monoNanosNow
  IO.println s!"IB x{reps}: whichDirect {(t1-t0)/1000} us; ask {(t2-t1)/1000} us; checkWF alone {(t3-t2)/1000} us (acc {acc})"
