import Cascade.Language.ImplicationTable

/-! Measurements of the implication procedure of interval supply (`IntervalSpec.implicationVerdict`) against
enumeration (`IntervalSpec.enumVerdict`).  Run with `lake env lean --run bench/MeasureImplication.lean`
(interpreted: wall times are interpreter times, indicative only).  Exactness is the theorems
`IntervalSpec.implicationVerdict_eq` and `IntervalSpec.enumVerdict_eq`, not these runs.

Families, for `n` open tuples:
* `pairs n`: `R(0) … R(n-1)` open, `R(2i) ↔ R(2i+1)` (two implications per pair), `R(n-1) → S(0)` with `S(0)`
  impossible;  questions "some `R`?" and "`R(n-2)`?" (excluded through the correlation).
* `chain n`: `R(0)` known, `R(1) … R(n)` open, `R(i) → R(i+1)` listed from the end of the chain (one new forced
  tuple per pass: the adversarial order);  question "`R(n)`?". -/

open Cascade Cascade.Language

abbrev sig : Signature := ⟨Unit, Bool, fun _ => [()]⟩

def R (c : ℕ) : Formula sig := .rel true [.const c]
def S (c : ℕ) : Formula sig := .rel false [.const c]
def imp (a b : Formula sig) : Formula sig := .or (.not a) b
def ask (b : Formula sig) : Question sig := ⟨.tt, b⟩

def pairs (n : ℕ) : IntervalSpec sig :=
  ⟨⟨fun _ => List.range (n + 1), fun c => some c, fun _ => []⟩,
   (List.range n).map (fun i => (true, [i])),
   ((List.range (n / 2)).flatMap (fun i => [imp (R (2 * i)) (R (2 * i + 1)), imp (R (2 * i + 1)) (R (2 * i))])) ++
     [imp (R (n - 1)) (S 0)]⟩

def chain (n : ℕ) : IntervalSpec sig :=
  ⟨⟨fun _ => List.range (n + 1), fun c => some c, fun b => if b then [[0]] else []⟩,
   (List.range n).map (fun i => (true, [i + 1])),
   ((List.range n).reverse).map (fun i => imp (R i) (R (i + 1)))⟩

def someR : Question sig := ask (.ex 0 () (.rel true [.var 0]))

def showI : Except IntervalSpec.ImplicationRefusal Verdict → String
  | .ok v => toString (repr v)
  | .error e => s!"refused {repr e}"

def showE : Option Verdict → String
  | none => "declined"
  | some v => toString (repr v)

@[noinline] def timedI (f : Unit → Except IntervalSpec.ImplicationRefusal Verdict) : IO (String × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := showI (f ())
  if r.length == 0 then IO.println ""
  let t1 ← IO.monoNanosNow
  pure (r, (t1 - t0) / 1000)

@[noinline] def timedE (f : Unit → Option Verdict) : IO (String × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := showE (f ())
  if r.length == 0 then IO.println ""
  let t1 ← IO.monoNanosNow
  pure (r, (t1 - t0) / 1000)

def row (name : String) (n : ℕ) (V : IntervalSpec sig) (q : Question sig) (enumUpTo : ℕ) : IO Unit := do
  let k := V.constraints.length
  let (vi, ti) ← timedI (fun _ => V.implicationVerdict q)
  let w := V.implicationWork q
  if n ≤ enumUpTo then
    let (ve, te) ← timedE (fun _ => V.enumVerdict 64 q)
    IO.println s!"| {name} | {n} | {k} | {w} | {5 * k * (k + 1) + 2 * k} | {ti} | {te} | {vi == ve} | {vi} |"
  else
    IO.println s!"| {name} | {n} | {k} | {w} | {5 * k * (k + 1) + 2 * k} | {ti} | — | — | {vi} |"

def main : IO Unit := do
  IO.println "| family / question | open tuples | implications k | counted work | bound 5k(k+1)+2k | implication µs | enumeration µs | agree | verdict |"
  IO.println "|---|---|---|---|---|---|---|---|---|"
  for n in [8, 12, 16, 20, 24] do
    row "pairs / some R" n (pairs n) someR 16
    row "pairs / R(n-2)" n (pairs n) (ask (R (n - 2))) 16
  for n in [8, 12, 16, 20, 24] do
    row "chain / R(n)" n (chain n) (ask (R n)) 16
  for n in [48, 96] do
    row "chain / R(n)" n (chain n) (ask (R n)) 0
