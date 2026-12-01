import Cascade.Cases

/-! Joint adequacy through `Cascade.ask`, on the worked inputs of the supply analysis.
usage: bench6 NAME REPS — prints one JSON line: the reply kind and the median time per call. -/

open Cascade Form.Joint Form.JointPotentialDemo Form.JointSlotsDemo

def inputs : List (String × Form.Joint.JInput × Form.Joint.JQ) :=
  [("idle_unsupplied", JnoT cIdle, qAttr), ("packaged", JpackT cJoined, qAttr),
   ("two_slots_ff", J2 .ff, qAttr), ("two_slots_tt", J2 .tt, qAttr),
   ("conservative", Jrel [⟨"T", .ff⟩], qAttr), ("missing_meaning", JnoS, qAttr)]

def kind : Reply → String
  | .joint (.answered v r) => s!"answered {reprStr v} by {r.label}"
  | .joint (.refused _) => "refused"
  | _ => "other"

def main (args : List String) : IO UInt32 := do
  let name := args.headD "idle_unsupplied"
  let reps := (args.getD 1 "20").toNat!
  match inputs.find? (·.1 == name) with
  | none => IO.eprintln "unknown input"; return 1
  | some (_, J, q) =>
    let mut ts : Array Nat := #[]
    let mut k := ""
    for _ in [0:reps] do
      let t0 ← IO.monoNanosNow
      let r := ask (.joint ⟨J, q⟩)
      k := kind r
      let t1 ← IO.monoNanosNow
      ts := ts.push (t1 - t0)
    let s := ts.qsort (· < ·)
    IO.println s!"\{\"family\": \"joint\", \"input\": \"{name}\", \"reply\": \"{k}\", \"median_ms\": {(s[s.size / 2]!).toFloat / 1e6}}"
    return 0
