import Combined.Public

/-!
# Measurements of input validation: the core check and the counted check

`benchvalid FAMILY N PATH` builds one input and prints one JSON line for the timed path:

* `core` — `Cascade.Input.checkWF` as compiled (the one-pass forms substituted for the definitions);
* `table` — the counted check `Combined.Public.wfC`, with its derived count and its stages
  (order tests, label table, the acyclicity-and-disjointness stage, the sort, the declarations),
  the number of height rounds it takes, and the time of each stage;
* `reuse` — validation once and reuse: the organization conjuncts `orgOKC` once, then only the
  declaration conjuncts `declOKC` per question (`Combined.Public.wfC_of_orgOK`);
* `fixed` — the fixed-round table check (`n` height rounds, `n` descendant-bitmap rounds, a scan per
  pair of children, a scan per pair of atomic blobs), reproduced here from its definitions for
  comparison, with its stages.

Families (`n` blobs, `s` containment pairs): `flat K` (a whole over `K` atomic parts, one
component), `flatpart K` (the same, every part in its own component), `deep N` (a chain of `N`
blobs), `comb N` (a chain whose every link also holds an atomic leaf in a second component),
`wide W` (a whole over `W` parts in `W` components, each over `W` atomic parts), `diamond L`
(a whole over two components, each heading a ladder of `L` layers of two blobs, each blob
containing both blobs of the next layer), `diamondbad L` (the two ladders share their last
layer: not well formed), `fanmu K` (flat, two atomic parts place one bearer: not well formed),
`scope K` (flat, a constraint naming a blob out of range: not well formed), `deepcycle N`,
`diamondcycle L` (a back edge from the last link or layer to the first: cyclic).  A family name
ending in `shuf` renumbers the blobs by a fixed pseudo-random permutation, so the organization is
in no index order and the counted check takes its height rounds.

Every sample is reported (`ns_samples`, up to 7; a sample over 2 s ends the series); the first
sample is the first evaluation in the process (cold), the median is over all samples.
-/

open Cascade Combined.CostP Ops Ops.Costed

def nowNs : IO Nat := IO.monoNanosNow
def emit (s : String) : IO Unit := do IO.println s; (← IO.getStdout).flush

def samples (f : Nat → Nat) : IO (List Nat × Nat) := do
  let mut ts : Array Nat := #[]
  let mut acc := 0
  for i in [0:7] do
    let t0 ← nowNs
    let r := f i
    acc := acc + r
    let t1 ← nowNs
    ts := ts.push (t1 - t0)
    if t1 - t0 > 2000000000 then break
  let sorted := ts.qsort (· < ·)
  return (ts.toList, sorted[sorted.size / 2]! + acc % 1)

def esc (s : String) : String := "\"" ++ ((s.replace "\"" "'").replace "\n" " ") ++ "\""
def listStr (l : List Nat) : String := "[" ++ String.intercalate ", " (l.map toString) ++ "]"

def jsonLine (fam path : String) (N : Nat) (fields : List (String × String)) : String :=
  let base := [("family", esc fam), ("path", esc path), ("N", toString N)]
  "{" ++ String.intercalate ", " ((base ++ fields).map fun (k, v) => s!"\"{k}\": {v}") ++ "}"

/-! ## Organizations from tables -/

/-- An organization from a children table, a component function and a member table. -/
def mkOrg (n : Nat) (subs : Array (List Nat)) (comp : Nat → Nat → Nat) (mus : Array (List Nat)) : Org :=
  let subF : Array (List (Fin n)) := Array.ofFn (n := n) (fun x =>
    (subs.getD x.val []).filterMap (fun y => if h : y < n then some ⟨y, h⟩ else none))
  ⟨n, ⟨fun x => subF.getD x.val [], fun x y => comp x.val y.val, []⟩, fun x => mus.getD x.val []⟩

/-- The tables of a family: blob count, children, component function, members. -/
structure Spec where
  n : Nat
  subs : Array (List Nat)
  comp : Nat → Nat → Nat
  mus : Array (List Nat)

/-- A whole `0` over atomic parts `1 … K` (part `i` places bearer `i - 1`). -/
def flatSpec (K : Nat) (part shareMu : Bool) : Spec :=
  ⟨K + 1, Array.ofFn (n := K + 1) (fun x => if x.val = 0 then (List.range K).map (· + 1) else []),
    (fun _ y => if part then y else 0),
    Array.ofFn (n := K + 1) (fun x => if x.val = 0 then [] else if shareMu ∧ x.val = 2 then [0] else [x.val - 1])⟩

/-- A chain `0 ⊃ 1 ⊃ … ⊃ N-1` (with `cyc`, also `N-1 ⊃ 0`). -/
def deepSpec (N : Nat) (cyc : Bool) : Spec :=
  ⟨N, Array.ofFn (n := N) (fun x => if x.val + 1 < N then [x.val + 1] else if cyc then [0] else []),
    (fun _ _ => 0), Array.ofFn (n := N) (fun x => if x.val + 1 = N then [0] else [])⟩

/-- A chain `0 ⊃ … ⊃ N-1` whose link `x < N-1` also holds the atomic leaf `N + x` in component 1. -/
def combSpec (N : Nat) : Spec :=
  ⟨2 * N, Array.ofFn (n := 2 * N) (fun x => if x.val + 1 < N then [x.val + 1, N + x.val] else []),
    (fun x y => if y ≥ N ∧ x < N then 1 else 0),
    Array.ofFn (n := 2 * N) (fun x => if x.val + 1 = N then [0] else if x.val ≥ N then [x.val - N + 1] else [])⟩

/-- A whole `0` over parts `1 … W` in `W` components, part `i` over `W` atomic parts. -/
def wideSpec (W : Nat) : Spec :=
  let n := 1 + W + W * W
  ⟨n, Array.ofFn (n := n) (fun x =>
      if x.val = 0 then (List.range W).map (· + 1)
      else if x.val ≤ W then (List.range W).map (fun j => 1 + W + (x.val - 1) * W + j) else []),
    (fun x y => if x = 0 then y else 0),
    Array.ofFn (n := n) (fun x => if x.val > W then [x.val] else [])⟩

/-- Two ladders of `L` layers under a whole `0` with two components (see the module header). -/
def diamondSpec (L : Nat) (shared cyc : Bool) : Spec :=
  let n := 3 + 4 * L
  let blob (i c j : Nat) : Nat := 3 + 4 * i + 2 * (if shared ∧ i + 1 = L then 0 else c) + j
  let layerOf (x : Nat) : Nat × Nat := ((x - 3) / 4, ((x - 3) % 4) / 2)
  ⟨n, Array.ofFn (n := n) (fun x =>
      if x.val = 0 then [1, 2]
      else if x.val ≤ 2 then (if L = 0 then [] else [blob 0 (x.val - 1) 0, blob 0 (x.val - 1) 1])
      else
        let (i, c) := layerOf x.val
        if i + 1 < L then [blob (i + 1) c 0, blob (i + 1) c 1]
        else if cyc ∧ c = 0 then [1] else []),
    (fun x y => if x = 0 then y else 0),
    Array.ofFn (n := n) (fun x => if x.val ≥ 3 ∧ (x.val - 3) / 4 + 1 = L then [x.val] else [])⟩

/-- A fixed pseudo-random permutation of `0 … n-1` (Fisher–Yates with a linear congruential
generator). -/
def perm (n : Nat) : Array Nat := Id.run do
  let mut a := Array.range n
  let mut s := 12345
  for i in [0:n] do
    let j := n - 1 - i
    s := (s * 1103515245 + 12345) % 2147483648
    a := a.swapIfInBounds j (s % (j + 1))
  return a

/-- Renumber the blobs of a family by `π`: blob `x` becomes `π x`. -/
def shuffleSpec (S : Spec) : Spec :=
  let π := perm S.n
  let inv : Array Nat := Id.run do
    let mut b := Array.replicate S.n 0
    for x in [0:S.n] do b := b.setIfInBounds (π[x]!) x
    return b
  ⟨S.n, Array.ofFn (n := S.n) (fun x => (S.subs.getD (inv[x.val]!) []).map (fun y => π[y]!)),
    (fun x y => S.comp (inv[x]!) (inv[y]!)),
    Array.ofFn (n := S.n) (fun x => S.mus.getD (inv[x.val]!) [])⟩

def inputOf (S : Spec) : Input :=
  ⟨2, [[none, some 0], [none, some 1]], mkOrg S.n S.subs S.comp S.mus, [], [], [], []⟩

def baseSpec : String → Nat → Option Spec
  | "flat", K => some (flatSpec K false false)
  | "flatpart", K => some (flatSpec K true false)
  | "fanmu", K => some (flatSpec K false true)
  | "scope", K => some (flatSpec K false false)
  | "deep", N => some (deepSpec N false)
  | "deepcycle", N => some (deepSpec N true)
  | "comb", N => some (combSpec N)
  | "wide", W => some (wideSpec W)
  | "diamond", L => some (diamondSpec L false false)
  | "diamondbad", L => some (diamondSpec L true false)
  | "diamondcycle", L => some (diamondSpec L false true)
  | _, _ => none

def familyInput (fam : String) (N : Nat) : Option Input :=
  let (base, shuf) := if fam.endsWith "shuf" then (String.ofList (fam.toList.take (fam.length - 4)), true)
    else (fam, false)
  match baseSpec base N with
  | none => none
  | some S =>
    let I := inputOf (if shuf then shuffleSpec S else S)
    some (if base == "scope" then { I with constraints := [.constituent (N + 5) (.d 0)] } else I)

/-! ## The fixed-round table check, from its definitions -/

namespace Fixed
open Combined.Public (getP fmlOKP lawsP compTabC rankRoundC)

def heightsC (n : Nat) (t : Tab) : Costed (Array Nat) :=
  let r := iterC (rankRoundC n t) n (Array.replicate n 0)
  ⟨r.val, n + 1 + r.work⟩
def acycCell (t : Tab) (h : Array Nat) (x : Nat) : Costed Bool :=
  rdP t.sub x [] >>= fun ch => rdP h x 0 >>= fun hx =>
    allP (fun y => rdP h y 0 >>= fun hy => opP (decide (hy < hx))) ch
def acycC (n : Nat) (t : Tab) (h : Array Nat) : Costed Bool := natAllP (acycCell t h) n
def descCell (n : Nat) (t : Tab) (prev : Array BM) (x : Nat) : Costed BM :=
  rdP t.sub x [] >>= fun ch => allocP (Array.replicate n false) n >>= fun z =>
    foldlC (fun acc y => wrP acc y >>= fun acc' => rdP prev y #[] >>= fun py => bOrP n acc' py) z ch
def descRoundC (n : Nat) (t : Tab) (prev : Array BM) : Costed (Array BM) := ofFnP n (descCell n t prev)
def descC (n : Nat) (t : Tab) : Costed (Array BM) :=
  let r := iterC (descRoundC n t) n (Array.replicate n (Array.replicate n false))
  ⟨r.val, 2 * (n + 1) + r.work⟩
def disjPair (n : Nat) (D : Array BM) (p q : Nat × Nat) : Costed Bool :=
  opP (p.2 == q.2) >>= fun same => if same then pure true else
    rdP D p.1 #[] >>= fun Dy => rdP D q.1 #[] >>= fun Dz =>
      anyNatC (fun i => rdP Dy i false >>= fun a => rdP Dz i false >>= fun b => opP (a && b)) n >>=
        fun hit => opP (!hit)
def disjCell (n : Nat) (ct : Array (List (Nat × Nat))) (D : Array BM) (x : Nat) : Costed Bool :=
  rdP ct x [] >>= fun cx => allP (fun p => allP (fun q => disjPair n D p q) cx) cx
def disjC (n : Nat) (ct : Array (List (Nat × Nat))) (D : Array BM) : Costed Bool :=
  natAllP (disjCell n ct D) n
def atomPair (t : Tab) (x : Nat) (mx : List Nat) (y : Nat) : Costed Bool :=
  opP (x == y) >>= fun e => if e then pure true else
    rdP t.atomic y false >>= fun ay => opP (!ay) >>= fun nay => if nay then pure true else
      rdP t.mu y [] >>= fun my => allP (fun b => anyC (fun c => opP (b == c)) my >>= fun hit => opP (!hit)) mx
def atomCell (n : Nat) (t : Tab) (x : Nat) : Costed Bool :=
  rdP t.atomic x false >>= fun ax => opP (!ax) >>= fun nax => if nax then pure true else
    rdP t.mu x [] >>= fun mx => natAllP (atomPair t x mx) n
def atomC (n : Nat) (t : Tab) : Costed Bool := natAllP (atomCell n t) n
def wfC (I : Input) (t : Tab) : Costed Bool :=
  let hs := heightsC I.org.n t
  let a := acycC I.org.n t hs.val
  let D := descC I.org.n t
  let ct := compTabC I.org t
  let d := disjC I.org.n ct.val D.val
  let m := atomC I.org.n t
  let c : Costed Bool := Ops.lengthC I.cands >>= fun k => opP (k == I.nDesc)
  let rp : Costed Bool := allP (fun r => opP (decide (r.desc < I.nDesc))) I.reports
  let nL := Ops.lengthC I.laws
  let cs : Costed Bool := allP (fmlOKP I nL.val 0) I.constraints
  let lw : Costed Bool := lawsP I nL.val
  ⟨a.val && d.val && m.val && c.val && rp.val && cs.val && lw.val,
   hs.work + a.work + D.work + ct.work + d.work + m.work + c.work + rp.work + nL.work + cs.work +
     lw.work + 6⟩

end Fixed

/-! ## Paths -/

def structFields (I : Input) : List (String × String) :=
  let t := (tabC I.org).val
  [("n", toString I.org.n), ("s", toString (Combined.Public.subTOf I.org.n t)),
   ("nonatomic", toString (Combined.Public.naTOf I.org.n t)),
   ("inner", toString (Combined.Public.innerTOf I.org.n t)),
   ("members", toString (Combined.Public.muTOf I.org.n t))]

open Combined.Public in
def main (args : List String) : IO UInt32 := do
  match args with
  | [fam, sN, path] =>
    let N := sN.toNat!
    let some I := familyInput fam N | IO.eprintln s!"unknown family {fam}"; return 2
    let vary (i : Nat) : Input := { I with nDesc := I.nDesc + (if i == 1000000 then 1 else 0) }
    let sf := structFields I
    match path with
    | "core" =>
      let (ts, m) ← samples fun i => if (vary i).checkWF then 1 else 0
      emit (jsonLine fam "core" N (sf ++ [("result", toString I.checkWF), ("ns_median", toString m),
        ("ns_samples", listStr ts)]))
    | "table" =>
      let (ts, m) ← samples fun i => if (wfC (vary i) (tabC (vary i).org).val).val then 1 else 0
      let n := I.org.n
      let t := (tabC I.org).val
      let r := wfC I t
      let ct := compTabC I.org t
      let up := orderedC n t true
      let dn := orderedC n t false
      let un := unpartedC n ct.val
      let ad := acycDisjC n t ct.val up.val dn.val un.val
      let am := atomSortC n t
      let dc := declOKC I
      let ordered := up.val || dn.val
      let rounds := if ordered then 0 else match (heightsUntilC n t).val with
        | some h => (maxHC n h).val + 1
        | none => n + 1
      let (t1, m1) ← samples fun i =>
        (acycDisjC (vary i).org.n (tabC (vary i).org).val ct.val up.val dn.val un.val).work
      let (t2, m2) ← samples fun i => (atomSortC (vary i).org.n (tabC (vary i).org).val).work
      emit (jsonLine fam "table" N (sf ++ [("result", toString r.val), ("work", toString r.work),
        ("ns_median", toString m), ("ns_samples", listStr ts),
        ("ordered", toString ordered), ("parted", toString (!un.val)), ("height_rounds", toString rounds),
        ("work_tables", toString ct.work), ("work_order", toString (up.work + dn.work)),
        ("work_unparted", toString un.work), ("work_acyc_disj", toString ad.work),
        ("work_atom_sort", toString am.work), ("work_decl", toString dc.work),
        ("ns_acyc_disj", toString m1), ("ns_acyc_disj_samples", listStr t1),
        ("ns_atom_sort", toString m2), ("ns_atom_sort_samples", listStr t2)]))
    | "reuse" =>
      let O := I.org
      let t := (tabC O).val
      let (tor, mo) ← samples fun i => if (orgOKC (vary i).org (tabC (vary i).org).val).val then 1 else 0
      let (td, md) ← samples fun i => if (declOKC (vary i)).val then 1 else 0
      let (tw, mw) ← samples fun i => if (wfC (vary i) (tabC (vary i).org).val).val then 1 else 0
      emit (jsonLine fam "reuse" N (sf ++ [("org_ok", toString (orgOKC O t).val),
        ("work_org", toString (orgOKC O t).work), ("work_decl", toString (declOKC I).work),
        ("ns_org_once", toString mo), ("ns_org_samples", listStr tor),
        ("ns_decl_per_question", toString md), ("ns_decl_samples", listStr td),
        ("ns_full_check", toString mw), ("ns_full_samples", listStr tw)]))
    | "fixed" =>
      let (ts, m) ← samples fun i => if (Fixed.wfC (vary i) (tabC (vary i).org).val).val then 1 else 0
      let n := I.org.n
      let t := (tabC I.org).val
      let r := Fixed.wfC I t
      let hs := Fixed.heightsC n t
      let D := Fixed.descC n t
      let ct := compTabC I.org t
      emit (jsonLine fam "fixed" N (sf ++ [("result", toString r.val), ("work", toString r.work),
        ("ns_median", toString m), ("ns_samples", listStr ts),
        ("work_heights", toString hs.work), ("work_desc", toString D.work),
        ("work_disj", toString (Fixed.disjC n ct.val D.val).work),
        ("work_atom", toString (Fixed.atomC n t).work)]))
    | _ => IO.eprintln s!"unknown path {path}"; return 2
    return 0
  | _ => IO.eprintln "usage: benchvalid FAMILY N PATH"; return 2
