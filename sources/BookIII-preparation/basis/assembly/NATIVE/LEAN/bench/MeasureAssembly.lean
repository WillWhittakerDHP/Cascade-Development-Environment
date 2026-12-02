import Cascade.Assembly

/-! Measurements of the listed assembly routes (`Cascade.Assembly.route`, `Cascade.Assembly.shareRoute`).
Compiled executable `measure-assembly` (not a default target).  For each case: sizes, the modelled cost
formula, the **median of three** wall-time runs of the route and of `Cascade.Listed.eval` on the explicit
joint list, and a **full agreement check**: verdict kind *and* answer set (for Boolean questions: whether
`true`, `false` occur) must coincide, as `route_agree` / `shareRoute_agree` require.  Cases cover
`underdetermined`, `determined` and `noAdmissible`. -/

open Cascade.Assembly Cascade.Listed

def summary : Verdict Bool → String × Bool × Bool
  | .noAdmissible => ("noAdmissible", false, false)
  | .determined a => ("determined", a, !a)
  | .underdetermined l => ("underdetermined", l.contains true, l.contains false)

/-- Run `f` and return its summary and the elapsed µs; `@[noinline]` keeps the call between the timer reads. -/
@[noinline] def timed (f : Unit → Verdict Bool) : IO ((String × Bool × Bool) × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := summary (f ())
  let s := toString r.1 ++ toString r.2.1 ++ toString r.2.2
  if s.length == 0 then IO.println ""      -- data dependency: force `r` before the second read
  let t1 ← IO.monoNanosNow
  pure (r, (t1 - t0) / 1000)

def median3 (a b c : Nat) : Nat := if a ≤ b then (if b ≤ c then b else if a ≤ c then c else a)
  else (if a ≤ c then a else if b ≤ c then c else b)

def bench (kind : String) (nx ny : Nat) (param : String) (modelled pairs : Nat)
    (fr fj : Unit → Verdict Bool) : IO Unit := do
  let (r1, a1) ← timed fr; let (_, a2) ← timed fr; let (_, a3) ← timed fr
  let (j1, b1) ← timed fj; let (_, b2) ← timed fj; let (_, b3) ← timed fj
  let ok := r1 == j1
  IO.println s!"{kind}\t{nx}\t{param}\t{modelled}\t{pairs}\t{median3 a1 a2 a3}\t{median3 b1 b2 b3}\t{r1.1}\t{j1.1}\t{if ok then "agree" else "DISAGREE"}"

def singleCase (n k : Nat) (o : Nat → Bool) (q : Nat → Bool) (tag : String) : IO Unit := do
  let xs := List.range n; let ys := List.range n
  let ι : Nat → Nat := fun x => x % k; let κ : Nat → Nat := fun y => y % k
  let i : Nat → Bool := fun _ => true
  bench ("single/" ++ tag) n n s!"k={k}" (ifaceCost xs ys κ o) (jointCost xs ys)
    (fun _ => route xs ys ι κ i o q) (fun _ => eval (jointList xs ys ι κ i o) (fun p => q p.1))

def shareCase (n w : Nat) (o : Nat → Bool) (q : Nat → Bool) (tag : String) : IO Unit := do
  let xs := List.range n; let ys := List.range n
  let ι : Nat → List Nat := fun x => [x % w, (x + 1) % w]
  let κ : Nat → List Nat := fun y => [(y * 7) % w, (y * 7 + 3) % w]
  let i : Nat → Bool := fun _ => true
  bench ("shared/" ++ tag) n n s!"w={w}" (shareCost xs ys ι κ o) (jointCost xs ys)
    (fun _ => shareRoute xs ys ι κ i o q) (fun _ => eval (shareJoint xs ys ι κ i o) (fun p => q p.1))

def main : IO Unit := do
  IO.println "kind\tn=|xs|=|ys|\tparam\tmodelled cost\tjoint pair tests\troute µs (median of 3)\tjoint µs (median of 3)\troute verdict\tjoint verdict\tanswer sets"
  let o3 : Nat → Bool := fun y => y % 3 == 0
  let even : Nat → Bool := fun x => x % 2 == 0
  for n in [100, 400, 1000, 2000] do singleCase n 10 o3 even "representative"
  for n in [100, 400, 1000, 2000] do singleCase n n o3 even "adversarial"
  for n in [400, 2000] do singleCase n 10 o3 (fun _ => true) "determined"
  for n in [400, 2000] do singleCase n 10 (fun _ => false) even "noAdmissible"
  -- interface values 0..9 inside; outside evidence keeps only values ≡ 0 mod 10 → inside survivors are multiples of 10
  for n in [400, 2000] do singleCase n 10 (fun y => y % 10 == 0) (fun x => x % 5 == 0) "determined-by-interface"
  let o5 : Nat → Bool := fun y => y % 5 == 0
  for n in [100, 400, 1000, 2000] do shareCase n 16 o5 even "representative"
  for n in [100, 400, 1000] do shareCase n n o5 even "adversarial"
  for n in [400, 2000] do shareCase n 16 (fun _ => false) even "noAdmissible"
