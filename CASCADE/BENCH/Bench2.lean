import Cascade.Public

/-! Validation scale on large organizations without the slow `wfC` timing, and the `which`
route at single sizes.  `bench2 wideask N K`. -/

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

def fanOrg (K : Nat) : Org :=
  ⟨K + 1, ⟨fun x => if x.val = 0 then (List.range K).filterMap (fun i =>
      if h : i + 1 < K + 1 then some ⟨i + 1, h⟩ else none) else [], fun _ _ => 0, []⟩,
    fun x => if x.val = 0 then [] else [x.val - 1]⟩

def wideInput (N K : Nat) : Input :=
  ⟨N, List.replicate N [none, some 0, some 1], fanOrg K, [], [], [], []⟩

def qRegion : Question := ⟨.tt, .constituent 1 (.d 0)⟩

def replyStr : Reply → String
  | .polar (.answered v r) => s!"{reprStr v} by {reprStr r}"
  | .polar (.refused rf) => s!"refused {reprStr rf}"
  | _ => "other"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["wideask", sN, sK] =>
    let N := sN.toNat!
    let K := sK.toNat!
    let I := wideInput N K
    let vary (i : Nat) : Input := { I with nDesc := I.nDesc + (if i == 1000000 then 1 else 0) }
    let (tw, _) ← medianNs fun i => if (vary i).checkWF then 1 else 0
    let (ta, _) ← medianNs fun i => if (vary i).org.H.acyclicCheck then 1 else 0
    let (tk, _) ← medianNs fun i => (reprStr (ask (.polar ⟨vary i, qRegion⟩) |> replyStr)).length
    emit s!"\{\"family\": \"wideask\", \"N\": {N}, \"K\": {K}, \"ns_checkWF\": {tw}, \"ns_acyclicCheck\": {ta}, \"ns_ask\": {tk}, \"result\": \"{(replyStr (ask (.polar ⟨I, qRegion⟩))).replace "\"" "'"}\"}"
    return 0
  | _ => IO.eprintln "usage: bench2 wideask N K"; return 2
