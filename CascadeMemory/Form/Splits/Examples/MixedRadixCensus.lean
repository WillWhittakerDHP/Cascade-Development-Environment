import CascadeMemory.Form.Splits.Examples.RivalCensus
open Cascade.Form.Splits.CrossedCuts.Census (popcount)

/-!
# Mixed-radix census: type I holes and the number of values of the coordinates

Coordinates with radices `rad`; cut P = P1|P2 given by `inP1`, cut Q = Q1|Q2 by `inQ1`.
Same conventions as Cascade.Form.Splits.CrossedCuts.Census: a rival is (Y, N) with N ∩ H_P(Y) = ∅,
Y ∩ H_Q(N) = ∅ and a verdict-changing admitted flip at every coordinate.
Indispensable holes are computed directly (both verdicts destroy the two-hull test)
and classified as type I (x ∈ H_P(Y) ∩ H_Q(N)) or otherwise.
-/
namespace Cascade.Form.Splits.CrossedCuts.MixedRadixCensus


def digits (rad : List Nat) (x : Nat) : List Nat :=
  match rad with
  | [] => []
  | r :: rs => (x % r) :: digits rs (x / r)

/-- block value of point x for the coordinates selected by `sel`. -/
def blockVal (rad : List Nat) (sel : List Bool) (x : Nat) : Nat :=
  let ds := digits rad x
  let trip := (List.zip (List.zip ds rad) sel).filter (·.2)
  trip.foldr (fun ((d, r), _) acc => acc * r + d) 0

def blockSize (rad : List Nat) (sel : List Bool) : Nat :=
  ((List.zip rad sel).filter (·.2)).foldl (fun acc (r, _) => acc * r) 1

def proj (blk : Array Nat) (S : Nat) : Nat := Id.run do
  let mut v := 0
  for x in [0:blk.size] do
    if (S >>> x) % 2 == 1 then v := v ||| (1 <<< blk[x]!)
  return v

def cyl (blk : Array Nat) (V : Nat) : Nat := Id.run do
  let mut s := 0
  for x in [0:blk.size] do
    if (V >>> blk[x]!) % 2 == 1 then s := s ||| (1 <<< x)
  return s

/-- masks of points differing from x exactly at coordinate i -/
def lineMask (rad : List Nat) (i x : Nat) : Nat := Id.run do
  let M := rad.foldl (· * ·) 1
  let dx := digits rad x
  let mut s := 0
  for z in [0:M] do
    let dz := digits rad z
    let diff := (List.zip dx dz).zipIdx.filter (fun ((a, b), _) => a != b)
    if diff.length == 1 && diff.head!.2 == i then s := s ||| (1 <<< z)
  return s

structure Res where
  rivals : Nat
  noIndisp : Nat
  typeI : Nat
  other : Nat
  deriving Repr

def neg (l : List Bool) := l.map (!·)

/-- Census over all tables. -/
def census (rad : List Nat) (inP1 inQ1 : List Bool) : Res := Id.run do
  let n := rad.length
  let M := rad.foldl (· * ·) 1
  let allPts := 2 ^ M - 1
  let bP1 := (List.range M).toArray.map (blockVal rad inP1)
  let bP2 := (List.range M).toArray.map (blockVal rad (neg inP1))
  let bQ1 := (List.range M).toArray.map (blockVal rad inQ1)
  let bQ2 := (List.range M).toArray.map (blockVal rad (neg inQ1))
  let hp := fun Y => cyl bP1 (proj bP1 Y) &&& cyl bP2 (proj bP2 Y)
  let hq := fun N => cyl bQ1 (proj bQ1 N) &&& cyl bQ2 (proj bQ2 N)
  let ok := fun Y N => (N &&& hp Y) == 0 && (Y &&& hq N) == 0
  let lines : Array (Array Nat) := (List.range n).toArray.map fun i =>
    (List.range M).toArray.map (lineMask rad i)
  let mut res : Res := ⟨0, 0, 0, 0⟩
  for Y in [1 : 2 ^ M] do
    let hY := hp Y
    let R := allPts ^^^ (Y ||| hY)
    let mut fl : Array Nat := #[]
    for i in [0:n] do
      let mut s := 0
      for x in [0:M] do
        if (Y >>> x) % 2 == 1 then s := s ||| lines[i]![x]!
      fl := fl.push s
    if fl.any (fun s => s &&& R == 0) then continue
    let mut N := R
    for _ in [0 : 2 ^ popcount R] do
      let cur := N
      N := (N - 1) &&& R
      if cur == 0 then continue
      let hN := hq cur
      if Y &&& hN != 0 then continue
      if fl.any (fun s => s &&& cur == 0) then continue
      let holes := allPts ^^^ (Y ||| cur)
      let mut direct := 0
      for x in [0:M] do
        if (holes >>> x) % 2 == 1 then
          let b := 1 <<< x
          if !(ok (Y ||| b) cur) && !(ok Y (cur ||| b)) then direct := direct ||| b
      let tI := direct &&& hY &&& hN
      res := { res with
        rivals := res.rivals + 1
        noIndisp := res.noIndisp + (if direct == 0 then 1 else 0)
        typeI := res.typeI + popcount tI
        other := res.other + popcount (direct ^^^ tI) }
  return res

/-- Maximal agreement sets: enumerate local tests (f on P1, g on P2, p on Q1, q on Q2)
as subsets of block values; keep quadruples with an admitted flip at every coordinate
inside Agree(F,G); count type I holes (x ∈ H_P(Y) ∩ H_Q(N)) over those quadruples,
and count quadruples. -/
def maximal (rad : List Nat) (inP1 inQ1 : List Bool) : Nat × Nat × Nat := Id.run do
  let n := rad.length
  let M := rad.foldl (· * ·) 1
  let allPts := 2 ^ M - 1
  let bP1 := (List.range M).toArray.map (blockVal rad inP1)
  let bP2 := (List.range M).toArray.map (blockVal rad (neg inP1))
  let bQ1 := (List.range M).toArray.map (blockVal rad inQ1)
  let bQ2 := (List.range M).toArray.map (blockVal rad (neg inQ1))
  let sP1 := blockSize rad inP1
  let sP2 := blockSize rad (neg inP1)
  let sQ1 := blockSize rad inQ1
  let sQ2 := blockSize rad (neg inQ1)
  let lines : Array (Array Nat) := (List.range n).toArray.map fun i =>
    (List.range M).toArray.map (lineMask rad i)
  let mut quads := 0
  let mut tIcount := 0
  let mut withTI := 0
  let ands := Id.run do
    let mut l : Array Nat := #[]
    for f in [0 : 2 ^ sP1] do
      for g in [0 : 2 ^ sP2] do
        l := l.push (cyl bP1 f &&& cyl bP2 g)
    return l
  let ors := Id.run do
    let mut l : Array Nat := #[]
    for p in [0 : 2 ^ sQ1] do
      for q in [0 : 2 ^ sQ2] do
        l := l.push (cyl bQ1 p ||| cyl bQ2 q)
    return l
  for F in ands do
    for G in ors do
      let A := allPts ^^^ (F ^^^ G)
      let Y := A &&& F
      let N := A ^^^ Y
      let mut good := true
      for i in [0:n] do
        let mut s := 0
        for x in [0:M] do
          if (Y >>> x) % 2 == 1 then s := s ||| lines[i]![x]!
        if s &&& N == 0 then good := false
      if good then
        quads := quads + 1
        let hY := cyl bP1 (proj bP1 Y) &&& cyl bP2 (proj bP2 Y)
        let hN := cyl bQ1 (proj bQ1 N) &&& cyl bQ2 (proj bQ2 N)
        let t := (F ^^^ G) &&& hY &&& hN
        tIcount := tIcount + popcount t
        if t != 0 then withTI := withTI + 1
  return (quads, tIcount, withTI)

end Cascade.Form.Splits.CrossedCuts.MixedRadixCensus

open Cascade.Form.Splits.CrossedCuts.MixedRadixCensus in
-- coordinates (b, c, d); P = b | cd, Q = c | bd
#eval (census [2,3,2] [true,false,false] [false,true,false],
       census [3,2,2] [true,false,false] [false,true,false],
       census [2,2,3] [true,false,false] [false,true,false])

-- the same cuts on three bits
open Cascade.Form.Splits.CrossedCuts.MixedRadixCensus in
#eval census [2,2,2] [true,false,false] [false,true,false]

-- maximal agreement sets, a = ∅ geometry (P = b|cd, Q = c|bd): (quads, typeI instances, quads with a type I hole)
open Cascade.Form.Splits.CrossedCuts.MixedRadixCensus in
#eval (maximal [3,3,2] [true,false,false] [false,true,false],
       maximal [3,2,3] [true,false,false] [false,true,false],
       maximal [2,3,3] [true,false,false] [false,true,false])

-- a ≠ ∅ geometry (coords x,y,z; P = x|yz, Q = xy|z; cell b empty):
-- type I needs every block to take ≥ 3 values (`RivalRoots.three_values_fst`)
open Cascade.Form.Splits.CrossedCuts.MixedRadixCensus in
#eval (maximal [3,3,2] [true,false,false] [true,true,false],
       maximal [3,2,3] [true,false,false] [true,true,false],
       maximal [2,3,3] [true,false,false] [true,true,false])
