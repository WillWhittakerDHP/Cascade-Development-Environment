import Cascade.Language.Examples

/-! Measurements of the interval-supply procedures of the general language (`Cascade.Language.IntervalSpec`):
the extremal verdict (three evaluations) and the enumerated verdict (one evaluation per subset of the open
tuples).  Compiled executable `measure-relational` (not a default target).

The family: participants `0 … n-1`, wholes `100`, `101`; no incidence known; every incidence `(p, 100)`, `(p, 101)`
with `p < k` open, all others known not to hold — `2k` open tuples.  Questions: overlap of the two wholes (positive
existential: both procedures apply, and their verdicts are compared) and inclusion of `100` in `101` (mixed polarity:
the extremal procedure must refuse, enumeration answers).  Each wall time is the median of three runs.  Times are
indicative only; the procedures' exactness is the theorems `IntervalSpec.extremalVerdict_eq` and
`IntervalSpec.enumVerdict_eq`, not these runs. -/

open Cascade Cascade.Language Cascade.Language.Examples.Incidence

def scaled (n k : Nat) : IntervalSpec sig :=
  ⟨⟨fun | .participant => List.range n | .whole => [100, 101], fun c => some c, fun _ => []⟩,
   (List.range k).flatMap (fun p => [(Sym.inc, [p, 100]), (Sym.inc, [p, 101])]), []⟩

def overlapQ : Question sig :=
  ⟨.tt, .ex 0 Srt.participant (.and (inc (.var 0) (.const 100)) (inc (.var 0) (.const 101)))⟩

def includedQ : Question sig :=
  ⟨.tt, .all 0 Srt.participant (.or (.not (inc (.var 0) (.const 100))) (inc (.var 0) (.const 101)))⟩

def show? : Option Verdict → String
  | none => "refused"
  | some v => toString (repr v)

@[noinline] def timed (f : Unit → Option Verdict) : IO (String × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := show? (f ())
  if r.length == 0 then IO.println ""
  let t1 ← IO.monoNanosNow
  pure (r, (t1 - t0) / 1000)

def median3 (a b c : Nat) : Nat := if a ≤ b then (if b ≤ c then b else if a ≤ c then c else a)
  else (if a ≤ c then a else if b ≤ c then c else b)

def med (f : Unit → Option Verdict) : IO (String × Nat) := do
  let (r, a) ← timed f
  let (_, b) ← timed f
  let (_, c) ← timed f
  pure (r, median3 a b c)

def main : IO Unit := do
  IO.println "| participants n | open tuples | overlap: extremal µs | overlap: enumerated µs | verdicts agree | inclusion: extremal | inclusion: enumerated µs | inclusion verdict |"
  IO.println "|---|---|---|---|---|---|---|---|"
  for (n, k) in [(4, 2), (8, 4), (16, 6), (32, 7), (64, 8)] do
    let V := scaled n k
    let (e1, te1) ← med (fun _ => V.extremalVerdict overlapQ)
    let (n1, tn1) ← med (fun _ => V.enumVerdict 64 overlapQ)
    let (e2, _) ← med (fun _ => V.extremalVerdict includedQ)
    let (n2, tn2) ← med (fun _ => V.enumVerdict 64 includedQ)
    IO.println s!"| {n} | {2 * k} | {te1} | {tn1} | {e1 == n1} | {e2} | {tn2} | {n2} |"
