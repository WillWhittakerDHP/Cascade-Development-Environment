import Research.SixStateReplacement
/-!
# Census of the Boolean triangle carriers (B030 critic-1, computed)

All 256 carriers `S ⊆ (Fin 2)^3` with the three pair readings `xy, yz, xz`. For each carrier,
every attainable family `e k ⊆ range (v k)` is enumerated, and we test:
* gluing under overlap agreement (∀∃ form, as `Research.B030.Windows.OverlapAgree`);
* gluing under join-consistency (as `Research.B030.JoinInterface.JoinConsistent`);
* eliminability of the full index set (as `Research.B030.JoinInterface.Eliminable`, unfolded for
  three indices: some `i`, `j ≠ i`, with (a), (b) for `R = others i`, and the two kernels of `R`
  permuting).
This is an independent re-implementation (computed, not proved).
-/

namespace Research.B030.CriticCensus

def bit (p i : Nat) : Nat := (p >>> (2 - i)) % 2
def rd (k p : Nat) : Nat := match k with
  | 0 => bit p 0 * 2 + bit p 1
  | 1 => bit p 1 * 2 + bit p 2
  | _ => bit p 0 * 2 + bit p 2
def pts (m : Nat) : List Nat := (List.range 8).filter (fun p => (m >>> p) % 2 == 1)
def wc (k : Nat) : Nat × Nat := match k with | 0 => (0,1) | 1 => (1,2) | _ => (0,2)
def cval (k a c : Nat) : Nat := if (wc k).1 == c then a / 2 else a % 2
def shared (k l : Nat) : Nat :=
  if (wc k).1 == (wc l).1 || (wc k).1 == (wc l).2 then (wc k).1 else (wc k).2

abbrev Mat := Array Bool
def mk (f : Nat → Nat → Bool) : Mat := Id.run do
  let mut a : Array Bool := #[]
  for s in List.range 8 do
    for t in List.range 8 do
      a := a.push (f s t)
  return a
def at' (r : Mat) (s t : Nat) : Bool := r[s * 8 + t]!
def stepM (P : List Nat) (r : Mat) : Mat :=
  mk fun s t => at' r s t || P.any (fun u => at' r s u && at' r u t)
def closure (P : List Nat) (r : Mat) : Mat := stepM P (stepM P (stepM P (stepM P r)))
def kerR (Rs : List Nat) : Mat := mk fun s t => Rs.all (fun k => rd k s == rd k t)
def joinRel (P : List Nat) (r q : Mat) : Mat := closure P (mk fun s t => at' r s t || at' q s t)
def joinK (P : List Nat) (k l : Nat) : Mat := joinRel P (kerR [k]) (kerR [l])
def comp (P : List Nat) (r q : Mat) : Mat := mk fun s t => P.any (fun u => at' r s u && at' q u t)
def relEq (P : List Nat) (r q : Mat) : Bool :=
  P.all (fun s => P.all (fun t => at' r s t == at' q s t))
def permute (P : List Nat) (r q : Mat) : Bool := relEq P (comp P r q) (comp P q r)
def rangeMask (P : List Nat) (k : Nat) : Nat := P.foldl (fun acc p => acc ||| (1 <<< rd k p)) 0
def subsets (r : Nat) : List Nat := (List.range 16).filter (fun e => e &&& r == e)
def realized (P : List Nat) (e : Nat → Nat) : Bool :=
  [0,1,2].all fun k => (List.range 4).all fun a => !(SixStateReplacement.tgt (e k) a) ||
    P.any (fun s => rd k s == a && [0,1,2].all (fun m => SixStateReplacement.tgt (e m) (rd m s)))
def jcWith (P : List Nat) (Js : List ((Nat × Nat) × Mat)) (e : Nat → Nat) : Bool :=
  Js.all fun ((k,l), J) =>
    P.all fun t => (P.any fun s => SixStateReplacement.tgt (e k) (rd k s) && at' J s t) ==
      (P.any fun s => SixStateReplacement.tgt (e l) (rd l s) && at' J s t)
def oa (e : Nat → Nat) : Bool :=
  [(0,1),(1,0),(0,2),(2,0),(1,2),(2,1)].all fun (k,l) =>
    let c := shared k l
    (List.range 4).all fun a => !(SixStateReplacement.tgt (e k) a) ||
      (List.range 4).any fun b => SixStateReplacement.tgt (e l) b && cval k a c == cval l b c
def fam (a b c : Nat) : Nat → Nat := fun k => match k with | 0 => a | 1 => b | _ => c
def gluesWith (P : List Nat) (cond : (Nat → Nat) → Bool) : Bool :=
  (subsets (rangeMask P 0)).all fun a => (subsets (rangeMask P 1)).all fun b =>
    (subsets (rangeMask P 2)).all fun c =>
      let e := fam a b c
      !(cond e) || realized P e
def gluesOA (m : Nat) : Bool := gluesWith (pts m) oa
def gluesJ (m : Nat) : Bool :=
  let P := pts m
  let Js := [(0,1),(0,2),(1,2)].map fun (k,l) => ((k,l), joinK P k l)
  gluesWith P (jcWith P Js)
def others (i : Nat) : List Nat := [0,1,2].filter (· != i)
def elim (m : Nat) : Bool :=
  let P := pts m
  [0,1,2].any fun i =>
    let R := others i
    let thI := kerR [i]
    let thR := kerR R
    permute P (kerR [R[0]!]) (kerR [R[1]!]) && permute P thI thR &&
      R.any (fun j => relEq P (joinRel P thI thR) (joinK P i j))

def ms : List Nat := List.range 256
def gO : List Nat := ms.filter gluesOA
def gJ : List Nat := ms.filter gluesJ
def el : List Nat := ms.filter elim

#eval (gO.length, gJ.length, el.length)
#eval el.filter (fun m => !(gJ.contains m))
#eval gJ.filter (fun m => !(el.contains m))
#eval gO.filter (fun m => !(gJ.contains m))
#eval gJ.filter (fun m => !(gO.contains m))

end Research.B030.CriticCensus
