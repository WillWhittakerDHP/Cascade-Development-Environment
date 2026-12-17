/-!
# Independent census of rival AND/OR roots on two Boolean cuts (B061 critic-1)

Points of {0,1}^n are numbers < 2^n; families are bitmasks over points.
Cut P = P1 | P2 (AND root, coordinate mask p1), Q = Q1 | Q2 (OR root, mask q1).
A table is (Y, N): admitted successes and failures. It is a *rival* when
N ∩ H_P(Y) = ∅, Y ∩ H_Q(N) = ∅ and every coordinate i has x ∈ Y, x xor e_i ∈ N.

Indispensability is computed DIRECTLY: a hole x is indispensable when both
(Y ∪ {x}, N) and (Y, N ∪ {x}) fail the two-hull test. Separately the forced-verdict
formulas of vtv682xs §2 (type I, type II) are evaluated and compared with the
direct computation.
-/
namespace CrossedCutsCensus

def popcount (m : Nat) : Nat := Id.run do
  let mut c := 0
  let mut x := m
  while x > 0 do
    c := c + x % 2
    x := x / 2
  return c

def pext (x m n : Nat) : Nat := Id.run do
  let mut r := 0
  let mut k := 0
  for i in [0:n] do
    if (m >>> i) % 2 == 1 then
      if (x >>> i) % 2 == 1 then r := r + (1 <<< k)
      k := k + 1
  return r

/-- proj[S] = mask of block values of the points in S. -/
def projTable (blk : Array Nat) : Array Nat := Id.run do
  let mut arr : Array Nat := #[0]
  for x in [0:blk.size] do
    arr := arr ++ arr.map (· ||| (1 <<< blk[x]!))
  return arr

/-- cyl[V] = points whose block value lies in V. -/
def cylTable (blk : Array Nat) (k : Nat) : Array Nat := Id.run do
  let nv := 2 ^ k
  let mut arr : Array Nat := #[]
  for V in [0 : 2 ^ nv] do
    let mut s := 0
    for x in [0:blk.size] do
      if (V >>> blk[x]!) % 2 == 1 then s := s ||| (1 <<< x)
    arr := arr.push s
  return arr

structure Result where
  rivals : Nat
  minHoles : Nat
  noIndisp : Nat      -- rivals with no indispensable hole (direct)
  typeI : Nat         -- indispensable holes of type I, with multiplicity
  typeII : Nat
  formulaMismatch : Nat  -- rivals where formula type I ∪ II ≠ direct indispensable set
  bothTypes : Nat
  deriving Repr

def census (n p1 q1 : Nat) : Result := Id.run do
  let full := 2 ^ n - 1
  let p2 := full ^^^ p1
  let q2 := full ^^^ q1
  let np := 2 ^ n
  let allPts := 2 ^ np - 1
  let bP1 := (List.range np).toArray.map (pext · p1 n)
  let bP2 := (List.range np).toArray.map (pext · p2 n)
  let bQ1 := (List.range np).toArray.map (pext · q1 n)
  let bQ2 := (List.range np).toArray.map (pext · q2 n)
  let prP1 := projTable bP1
  let prP2 := projTable bP2
  let prQ1 := projTable bQ1
  let prQ2 := projTable bQ2
  let cP1 := cylTable bP1 (popcount p1)
  let cP2 := cylTable bP2 (popcount p2)
  let cQ1 := cylTable bQ1 (popcount q1)
  let cQ2 := cylTable bQ2 (popcount q2)
  let hp := fun (Y : Nat) => cP1[prP1[Y]!]! &&& cP2[prP2[Y]!]!
  let hq := fun (N : Nat) => cQ1[prQ1[N]!]! &&& cQ2[prQ2[N]!]!
  let ok := fun (Y N : Nat) => (N &&& hp Y) == 0 && (Y &&& hq N) == 0
  let mut res : Result := ⟨0, np, 0, 0, 0, 0, 0⟩
  for Y in [1 : 2 ^ np] do
    let hY := hp Y
    let R := allPts ^^^ (Y ||| hY)
    -- flip sets
    let mut fl : Array Nat := #[]
    for i in [0:n] do
      let mut s := 0
      for x in [0:np] do
        if (Y >>> x) % 2 == 1 then s := s ||| (1 <<< (x ^^^ (1 <<< i)))
      fl := fl.push s
    if fl.any (fun s => s &&& R == 0) then continue
    let cyP2 := cP2[prP2[Y]!]!
    let cyP1 := cP1[prP1[Y]!]!
    let mut N := R
    for _ in [0 : 2 ^ popcount R] do
      let cur := N
      N := (N - 1) &&& R
      if cur == 0 then continue
      let nq1 := prQ1[cur]!
      let nq2 := prQ2[cur]!
      let hN := cQ1[nq1]! &&& cQ2[nq2]!
      if Y &&& hN != 0 then continue
      if fl.any (fun s => s &&& cur == 0) then continue
      -- a rival
      let holes := allPts ^^^ (Y ||| cur)
      let mut direct := 0
      for x in [0:np] do
        if (holes >>> x) % 2 == 1 then
          let b := 1 <<< x
          if !(ok (Y ||| b) cur) && !(ok Y (cur ||| b)) then direct := direct ||| b
      let tI := holes &&& hY &&& hN
      let k1 := prP1[cur &&& cyP2]!
      let k2 := prP2[cur &&& cyP1]!
      let andff := cP1[k1]! ||| cP2[k2]!
      let l1 := prQ1[Y &&& cQ2[nq2]!]!
      let l2 := prQ2[Y &&& cQ1[nq1]!]!
      let orfp := cQ1[l1]! ||| cQ2[l2]!
      let tII := holes &&& andff &&& orfp
      res := { res with
        rivals := res.rivals + 1
        minHoles := min res.minHoles (popcount holes)
        noIndisp := res.noIndisp + (if direct == 0 then 1 else 0)
        typeI := res.typeI + popcount tI
        typeII := res.typeII + popcount tII
        formulaMismatch := res.formulaMismatch + (if (tI ||| tII) != direct then 1 else 0)
        bothTypes := res.bothTypes + (if tI != 0 && tII != 0 then 1 else 0) }
  return res

/-- Square AB|CD (AND) vs AC|BD (OR), coordinates A=bit0,B=bit1,C=bit2,D=bit3.
Enumerate quadruples (f,g,p,q) of 2-bit tests; keep those whose agreement set
carries a flip witness in every bit. Returns (#quadruples, #distinct (F,G) masks,
hole histogram (index = #holes), #2-hole sets, #2-hole sets that are complementary
and both type I (F passes, G fails at both holes), set of complementary pairs seen
(as a 16-bit mask of the smaller point)). -/
def squarePairs : Nat × Nat × List Nat × Nat × Nat × Nat := Id.run do
  let mut quads := 0
  let mut seen : Array (Nat × Nat) := #[]
  let mut hist : Array Nat := Array.replicate 17 0
  let mut two := 0
  let mut twoGood := 0
  let mut pairsSeen := 0
  for f in [0:16] do
   for g in [0:16] do
    for p in [0:16] do
     for q in [0:16] do
      let mut F := 0
      let mut G := 0
      for x in [0:16] do
        let a := x % 2
        let b := (x / 2) % 2
        let c := (x / 4) % 2
        let d := (x / 8) % 2
        let fv := (f >>> (a + 2*b)) % 2 == 1 && (g >>> (c + 2*d)) % 2 == 1
        let gv := (p >>> (a + 2*c)) % 2 == 1 || (q >>> (b + 2*d)) % 2 == 1
        if fv then F := F ||| (1 <<< x)
        if gv then G := G ||| (1 <<< x)
      let agreeM := 65535 ^^^ (F ^^^ G)
      let mut flipsOk := true
      for i in [0:4] do
        let mut found := false
        for x in [0:16] do
          let y := x ^^^ (1 <<< i)
          if (agreeM >>> x) % 2 == 1 && (agreeM >>> y) % 2 == 1 &&
             ((F >>> x) % 2) != ((F >>> y) % 2) then found := true
        if !found then flipsOk := false
      if flipsOk then
        quads := quads + 1
        if !(seen.contains (F, G)) then seen := seen.push (F, G)
        let holes := F ^^^ G
        let h := popcount holes
        hist := hist.set! h (hist[h]! + 1)
        if h == 2 then
          two := two + 1
          let mut xs : List Nat := []
          for x in [0:16] do
            if (holes >>> x) % 2 == 1 then xs := xs ++ [x]
          match xs with
          | [x, y] =>
            if x ^^^ y == 15 && (F >>> x) % 2 == 1 && (F >>> y) % 2 == 1 &&
               (G >>> x) % 2 == 0 && (G >>> y) % 2 == 0 then
              twoGood := twoGood + 1
              pairsSeen := pairsSeen ||| (1 <<< x)
          | _ => pure ()
  return (quads, seen.size, hist.toList, two, twoGood, popcount pairsSeen)

end CrossedCutsCensus

open CrossedCutsCensus in
#eval (census 2 1 1, census 3 1 2, census 3 1 1, census 3 1 6)

open CrossedCutsCensus in
#eval squarePairs

/- Every pair of two-block cuts on 4 bits (each cut named by its block containing bit 0).
Recorded result (check d1d4bda9..., 226 s): all 49 pairs have noIndisp = 0 and
formulaMismatch = 0; rival counts 0 / 1536 / 7808 / 20352 / 25032 by arrangement. -/
open CrossedCutsCensus in
#eval Id.run do
  let mut out : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := []
  for p1 in [1, 3, 5, 7, 9, 11, 13] do
    for q1 in [1, 3, 5, 7, 9, 11, 13] do
      let r := census 4 p1 q1
      out := out ++ [(p1, q1, r.rivals, r.minHoles, r.noIndisp, r.typeI, r.typeII, r.formulaMismatch)]
  return out
