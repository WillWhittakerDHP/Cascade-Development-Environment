import B036.ArrestSeparation
/-!
# Barrier preemption with production variables: Halpern–Pearl names the arrester (its clauses decided by kernel evaluation)

B036 critic-1, against card j992cq2c (B036/ArrestSeparation at exp:5dd933e1…).

Barriers `B0`, `B1` (true = closed); the cart stops at the first closed barrier.  Structural model
with the production variables of the Halpern–Pearl rock-throwing analysis:
`S0` "stopped at barrier 0", `S1` "stopped at barrier 1", effect `Stop = S0 ∨ S1`.

* order 0-then-1:  `S0 = B0`,           `S1 = ¬S0 ∧ B1`
* order 1-then-0:  `S1 = B1`,           `S0 = ¬S1 ∧ B0`

Variables open to intervention, indexed 0..3: `B0, B1, S0, S1` (`Stop` itself is the effect; adding it
to `W` cannot help any AC2 clause because its actual value is `true`).  Context: both barriers closed.
A vector over the four variables is a 4-tuple of `Bool`; `all4` lists all 16.  HP clauses are
Bool-valued and decided by kernel evaluation.  The route orders are B036's `Order`, imported (so this
file now imports Mathlib through `B036.ArrestSeparation`); the definitions decided here are its own.
-/

namespace BarrierPreemptionHPFast

-- The two route orders are B036's own (`B036.ArrestSeparation.Order`).
open B036.ArrestSeparation (Order)

abbrev V4 := Bool × Bool × Bool × Bool

def get (v : V4) : Nat → Bool
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | _ => v.2.2.2

def bools : List Bool := [false, true]
def all4 : List V4 :=
  bools.flatMap fun a => bools.flatMap fun b => bools.flatMap fun c => bools.map fun d => (a, b, c, d)

/-- Values of `B0, B1, S0, S1` under intervention `I` (one `Option Bool` per variable),
barrier settings `s0 s1` when not intervened. -/
def vals (o : Order) (s0 s1 : Bool) (I : Nat → Option Bool) : V4 :=
  let b0 := (I 0).getD s0
  let b1 := (I 1).getD s1
  match o with
  | .firstThenSecond =>
      let t0 := (I 2).getD b0
      let t1 := (I 3).getD (!t0 && b1)
      (b0, b1, t0, t1)
  | .secondThenFirst =>
      let t1 := (I 3).getD b1
      let t0 := (I 2).getD (!t1 && b0)
      (b0, b1, t0, t1)

def stopOf (o : Order) (s0 s1 : Bool) (I : Nat → Option Bool) : Bool :=
  let v := vals o s0 s1 I
  v.2.2.1 || v.2.2.2

/-- **Same stop profile under every setting of the barriers** (no other variable intervened). -/
theorem profile_eq : ∀ s0 s1 : Bool,
    stopOf .firstThenSecond s0 s1 (fun _ => none) = stopOf .secondThenFirst s0 s1 (fun _ => none) := by
  decide

def actual (o : Order) : V4 := vals o true true (fun _ => none)

/-- Intervention `X_k := x`, `W := w` on mask `m`, `Z' := actual` on mask `z`. -/
def iv (o : Order) (k : Nat) (x : Bool) (m w z : V4) : Nat → Option Bool := fun j =>
  if j = k then some x else if get m j then some (get w j) else if get z j then some (get (actual o) j)
  else none

def none4 : V4 := (false, false, false, false)

/-- Modified HP (AC1, AC2(aᵐ)) for singleton `X_k`, `k ∈ {0,1,2,3}`. -/
def modHP (o : Order) (k : Nat) : Bool :=
  stopOf o true true (fun _ => none) &&
  all4.any fun m => !(get m k) && bools.any fun x =>
    !(stopOf o true true (iv o k x m (actual o) none4))

def idx : List Nat := [0, 1, 2, 3]

/-- Updated HP (AC1, AC2(a), AC2(bᵘ)): for all `W' ⊆ W` and `Z' ⊆ Z = V \ (W ∪ {k})`,
`[X←x*, W'←w, Z'←z*] Stop`. -/
def updHP (o : Order) (k : Nat) : Bool :=
  stopOf o true true (fun _ => none) &&
  all4.any fun m => !(get m k) && all4.any fun w => bools.any fun x =>
    !(stopOf o true true (iv o k x m w none4)) &&
    all4.all fun m' => all4.all fun z =>
      if idx.all (fun j => (!(get m' j) || get m j) && (!(get z j) || (!(get m j) && j != k)))
      then stopOf o true true (iv o k (get (actual o) k) m' w z)
      else true

theorem modHP_first : modHP .firstThenSecond 0 = true ∧ modHP .firstThenSecond 1 = false := by
  decide
theorem modHP_second : modHP .secondThenFirst 1 = true ∧ modHP .secondThenFirst 0 = false := by
  decide
theorem updHP_first : updHP .firstThenSecond 0 = true ∧ updHP .firstThenSecond 1 = false := by
  decide +kernel
theorem updHP_second : updHP .secondThenFirst 1 = true ∧ updHP .secondThenFirst 0 = false := by
  decide +kernel

end BarrierPreemptionHPFast
