/-! Finite check of x6cf5awj §1 (window theorem) and §2 (least omitted volume, caps do not enter),
by brute force over integer histories (integer optima suffice: difference-constraint systems with
integer data have integer solutions). Cuts 0..2 (m = 2) and 0..3 (m = 3, smaller ranges).
Also checks that dropping the single-cut condition L_i ≤ U_i breaks the iff (diagOnly > 0). -/

def INF : Int := 1000

def irange (l u : Int) : List Int := (List.range (Int.toNat (u - l + 1))).map (fun (j : Nat) => l + (j : Int))

def go (prev : Int) : List Int → List Int → List Int → List Int → List (List Int)
  | l :: Ls, u :: Us, ri :: r, ki :: K =>
    (irange l u).flatMap fun s =>
      let h := ri - s + prev
      if 0 ≤ h ∧ h ≤ ki then (go s Ls Us r K).map (fun t => s :: t) else []
  | _, _, _, _ => [[]]

def hist : List Int → List Int → List Int → List Int → List (List Int)
  | l0 :: Ls, u0 :: Us, r, K => (irange l0 u0).flatMap fun s0 => (go s0 Ls Us r K).map (fun t => s0 :: t)
  | _, _, _, _ => []

def sumR (r : List Int) (a b : Nat) : Int := ((r.drop a).take (b - a)).foldl (· + ·) 0

def windowsOK (L U r K : List Int) : Bool :=
  let n := L.length
  (List.range n).all fun a => (List.range n).all fun b =>
    if a < b then
      let R := sumR r a b
      let C := sumR K a b
      decide (L[b]! - U[a]! ≤ R) && decide (R ≤ U[b]! - L[a]! + C)
    else true

def windowOK (L U r K : List Int) : Bool :=
  (List.range L.length).all (fun i => decide (L[i]! ≤ U[i]!)) && windowsOK L U r K

def formulaMin (L U r : List Int) : Int :=
  let n := L.length
  (List.range n).foldl (fun acc a => (List.range n).foldl (fun acc b =>
    if a < b then max acc (sumR r a b + L[a]! - U[b]!) else acc) acc) 0

def totalH (s r : List Int) : Int := s.head! - s.getLast! + r.foldl (· + ·) 0

def checkInst (L U r K : List Int) : Bool × Bool × Bool :=
  let H := hist L U r K
  let feas := !H.isEmpty
  let okFeas := feas == windowOK L U r K
  let okDiag := feas == windowsOK L U r K
  let okMin := if feas then (H.map (fun s => totalH s r)).foldl min INF == formulaMin L U r else true
  (okFeas, okMin, okDiag)

def pairsOf (vals : List Int) : List (Int × Int) := vals.flatMap fun l => vals.map fun u => (l, u)

/-- (instances, feasibility mismatches, minimum mismatches, mismatches if L_i ≤ U_i is dropped) -/
def check2 : Nat × Nat × Nat × Nat := Id.run do
  let ps := pairsOf [0,1,2]
  let rs : List Int := [-3,-2,-1,0,1,2,3]
  let ks : List Int := [0,1,2,INF]
  let mut n := 0; let mut bF := 0; let mut bM := 0; let mut bD := 0
  for p0 in ps do for p1 in ps do for p2 in ps do
   for r1 in rs do for r2 in rs do for k1 in ks do for k2 in ks do
    let (a, b, c) := checkInst [p0.1,p1.1,p2.1] [p0.2,p1.2,p2.2] [r1,r2] [k1,k2]
    n := n + 1
    if !a then bF := bF + 1
    if !b then bM := bM + 1
    if !c then bD := bD + 1
  return (n, bF, bM, bD)

def check3 : Nat × Nat × Nat × Nat := Id.run do
  let ps : List (Int × Int) := [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2),(2,1)]
  let rs : List Int := [-2,1,2]
  let ks : List Int := [0,1,INF]
  let mut n := 0; let mut bF := 0; let mut bM := 0; let mut bD := 0
  for p0 in ps do for p1 in ps do for p2 in ps do for p3 in ps do
   for r1 in rs do for r2 in rs do for r3 in rs do for k1 in ks do for k2 in ks do for k3 in ks do
    let (a, b, c) := checkInst [p0.1,p1.1,p2.1,p3.1] [p0.2,p1.2,p2.2,p3.2] [r1,r2,r3] [k1,k2,k3]
    n := n + 1
    if !a then bF := bF + 1
    if !b then bM := bM + 1
    if !c then bD := bD + 1
  return (n, bF, bM, bD)

#eval check2
#eval check3

/- §3 gap witness: left inequalities and L ≤ U hold, the right (cap) inequality fails, no history;
with K = ∞ the same record fits with forced omission 2. -/
#eval (windowOK [0,0] [0,0] [2] [1], (hist [0,0] [0,0] [2] [1]).length,
       (hist [0,0] [0,0] [2] [INF]).length, formulaMin [0,0] [0,0] [2])
