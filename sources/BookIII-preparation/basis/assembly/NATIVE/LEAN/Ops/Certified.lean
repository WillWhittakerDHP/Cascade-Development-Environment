import Ops.Counted

/-!
# Ops.Certified — the certified whole path for the supported class

`runC S I r B` is the complete procedure, written once in the counted monad:

1. shape recognition (`shapeC`) and a linear parameter pass (`paramsC`: tabulation of the
   organization and the candidates, lengths and maxima);
2. **preflight**: the preparation certificate `prepBound p`, a closed-form expression in those
   parameters, is evaluated with saturating word arithmetic and compared with `B` *before* any
   reduction is run;
3. preparation (`prepC`): class check, the composed reduction (admitted edges → settlement →
   regions → cone), premise analysis, variables, compiled gates, polarity, choices;
4. plan certificates for **both** direct plans, computed from the reduced view (`solveBound`),
   and plan selection by the smaller certified total (`selectC`); the selection's own work is
   counted;
5. the chosen plan (`solveC`) and the verdict.

`runC_answered` — if the run answers, the verdict is the request's semantic answer
(every completion of the catalogue), and **the counted work of the whole run is at most the
certificate `C`, which is at most `B`**.  `runC_work_le` bounds the work of every run, refusals
included: at most `B` once the preflight passes, and the linear shape-and-parameter pass otherwise.

Primitive charges.  A *primitive* is one traversal whose per-step operation is a constant number
of word operations and constructor applications (`List.map`, `filterMap`, `contains`, `all`,
`++`, nested scans).  Its charge is an upper bound of its iteration count, including the cells a
`++` copies, the inner cells a `length` or `size` visits and the cells of a materialized
`List.range`; each primitive below states which loop it charges.  These charges are annotations:
they are the trusted base of the work model, checked by inspection.  Everything else is composed
from primitives and the counted combinators of `Ops.Costed`.
-/

namespace Ops
open Cascade Prep Reduce Costed Inquiry Cascade.FinHigraph

/-! ## 1. Saturating certificate arithmetic -/

/-- The word range of the model. -/
def cap : Nat := 2 ^ 62

/-- Certificate expressions. -/
inductive NE where
  | lit (n : Nat)
  | add (a b : NE)
  | mul (a b : NE)
  | pow2 (g : Nat)
  deriving Repr, Inhabited

def NE.eval : NE → Nat
  | .lit n => n
  | .add a b => a.eval + b.eval
  | .mul a b => a.eval * b.eval
  | .pow2 g => 2 ^ g

def satAdd (a b : Nat) : Nat := min cap (a + b)
def satMul (a b : Nat) : Nat := if a = 0 then 0 else if b ≤ cap / a then a * b else cap
def satPow2 (g : Nat) : Nat := if g < 62 then 2 ^ g else cap

/-- Saturating evaluation, one unit per node (two for a product: the overflow test). -/
def NE.satC : NE → Costed Nat
  | .lit n => ⟨min cap n, 1⟩
  | .add a b => let x := a.satC; let y := b.satC; ⟨satAdd x.val y.val, x.work + y.work + 1⟩
  | .mul a b => let x := a.satC; let y := b.satC; ⟨satMul x.val y.val, x.work + y.work + 2⟩
  | .pow2 g => ⟨satPow2 g, 2⟩

def NE.nodes : NE → Nat
  | .lit _ => 1
  | .add a b => a.nodes + b.nodes + 1
  | .mul a b => a.nodes + b.nodes + 1
  | .pow2 _ => 1

theorem satMul_eq (a b : Nat) : satMul a b = min cap (a * b) := by
  unfold satMul
  split
  · rename_i h; subst h; simp
  · rename_i ha
    split
    · rename_i hb
      have : a * b ≤ cap := by
        calc a * b ≤ a * (cap / a) := Nat.mul_le_mul_left a hb
          _ ≤ cap := Nat.mul_div_le cap a
      omega
    · rename_i hb
      have hlt : cap / a < b := by omega
      have : cap < b * a := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
      rw [Nat.mul_comm] at this
      omega

theorem min_cap_mul (a b : Nat) : min cap (min cap a * min cap b) = min cap (a * b) := by
  rcases Nat.eq_zero_or_pos a with h0 | ha0
  · subst h0; simp
  rcases Nat.eq_zero_or_pos b with h0 | hb0
  · subst h0; simp
  have hc : 0 < cap := by unfold cap; positivity
  by_cases ha : a ≤ cap <;> by_cases hb : b ≤ cap
  · rw [Nat.min_eq_right ha, Nat.min_eq_right hb]
  · have h1 : cap ≤ a * cap := Nat.le_mul_of_pos_left cap ha0
    have h2 : a * cap ≤ a * b := Nat.mul_le_mul_left a (by omega)
    rw [Nat.min_eq_right ha, Nat.min_eq_left (show cap ≤ b by omega)]
    omega
  · have h1 : cap ≤ cap * b := Nat.le_mul_of_pos_right cap hb0
    have h2 : cap * b ≤ a * b := Nat.mul_le_mul_right b (by omega)
    rw [Nat.min_eq_left (show cap ≤ a by omega), Nat.min_eq_right hb]
    omega
  · have h1 : cap ≤ cap * cap := Nat.le_mul_of_pos_right cap hc
    have h2 : cap * cap ≤ a * b := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.min_eq_left (show cap ≤ a by omega), Nat.min_eq_left (show cap ≤ b by omega)]
    omega

theorem satPow2_eq (g : Nat) : satPow2 g = min cap (2 ^ g) := by
  unfold satPow2 cap
  split
  · rename_i h
    have : 2 ^ g < 2 ^ 62 := Nat.pow_lt_pow_right (by omega) h
    omega
  · rename_i h
    have : 2 ^ 62 ≤ 2 ^ g := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- **Saturating evaluation is exact up to the cap.** -/
theorem NE.satC_val : ∀ e : NE, e.satC.val = min cap e.eval
  | .lit n => rfl
  | .add a b => by
    simp only [NE.satC, val_mk, satAdd, NE.satC_val a, NE.satC_val b, NE.eval]
    omega
  | .mul a b => by
    simp only [NE.satC, val_mk, satMul_eq, NE.satC_val a, NE.satC_val b, NE.eval]
    exact min_cap_mul _ _
  | .pow2 g => by simp only [NE.satC, val_mk, satPow2_eq, NE.eval]

theorem NE.satC_work : ∀ e : NE, e.satC.work ≤ 2 * e.nodes
  | .lit n => by simp [NE.satC, NE.nodes]
  | .add a b => by
    simp only [NE.satC, work_mk, NE.nodes]; have := NE.satC_work a; have := NE.satC_work b; omega
  | .mul a b => by
    simp only [NE.satC, work_mk, NE.nodes]; have := NE.satC_work a; have := NE.satC_work b; omega
  | .pow2 g => by simp [NE.satC, NE.nodes]

/-! ## 2. Primitives (stated loops) -/

/-- `l.length`, one step per cell. -/
def lengthC {α : Type} (l : List α) : Costed Nat := ⟨l.length, l.length + 1⟩

/-- Sum of `f` over a list, `f` a constant-size operation. -/
def sumC {α : Type} (f : α → Nat) (l : List α) : Costed Nat := ⟨(l.map f).sum, l.length + 1⟩

/-- Maximum of `f` over a list. -/
def maxC {α : Type} (f : α → Nat) (l : List α) : Costed Nat :=
  ⟨l.foldl (fun m a => max m (f a)) 0, l.length + 1⟩

theorem le_foldl_max {α : Type} (f : α → Nat) :
    ∀ (l : List α) (m : Nat), m ≤ l.foldl (fun m a => max m (f a)) m ∧
      ∀ a ∈ l, f a ≤ l.foldl (fun m a => max m (f a)) m
  | [], m => by simp
  | a :: l, m => by
    simp only [List.foldl_cons, List.mem_cons]
    have ih := le_foldl_max f l (max m (f a))
    refine ⟨le_trans (Nat.le_max_left _ _) ih.1, ?_⟩
    rintro b (rfl | hb)
    · exact le_trans (Nat.le_max_right _ _) ih.1
    · exact ih.2 b hb

theorem le_maxC {α : Type} (f : α → Nat) (l : List α) : ∀ a ∈ l, f a ≤ (maxC f l).val :=
  (le_foldl_max f l 0).2

theorem le_sum_map {α : Type} (f : α → Nat) {l : List α} {a : α} (ha : a ∈ l) :
    f a ≤ (l.map f).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)

/-! ## 3. Parameters of a task (linear pass) -/

/-- Lengths and maxima of the input, read before any reduction. -/
structure Params where
  n : Nat
  nD : Nat
  E : Nat
  ℓ : Nat
  GT : Nat
  GM : Nat
  cl : Nat
  CT : Nat
  subT : Nat
  muM : Nat
  consT : Nat
  nC : Nat
  R : Nat
  P : Nat
  deriving Repr, Inhabited

/-- Gate size, one step per node. -/
def gsizeC (g : Gate) : Costed Nat := ⟨g.gsize, g.gsize⟩

def fsizeC (φ : Fml) : Costed Nat := ⟨φ.size, φ.size⟩

/-- The parameter pass: tabulate the organization (reading `sub`, `μ` once per blob), list the
containment pairs, tabulate the candidates, and read the lengths and maxima. -/
def paramsC (I : Input) (sh : Shape) : Costed (Params × Tab × List (Nat × Nat) × Array (List (Option Nat))) :=
  let t := tabC I.org
  let ps := subPairsC I.org t.val
  let T : Costed (Array (List (Option Nat))) := ⟨I.cands.toArray, I.cands.length + 1⟩
  let E := lengthC sh.edges
  let gs := mapC (fun e => gsizeC e.gate) sh.edges
  let GT := sumC id gs.val
  let GM := maxC id gs.val
  let cl := lengthC I.cands
  -- `List.length` visits every inner cell: charge them, plus the outer scan
  let CT : Costed Nat := ⟨(I.cands.map List.length).sum, (I.cands.map List.length).sum + I.cands.length + 1⟩
  let subT := lengthC ps.val
  -- materialize `0 … n-1` (n), scan it (n + 1), and visit every μ cell
  let muM : Costed Nat := ⟨(maxC (fun a => (t.val.mu.getD a []).length) (List.range I.org.n)).val,
    ((List.range I.org.n).map (fun a => (t.val.mu.getD a []).length)).sum + 2 * I.org.n + 1⟩
  let cs := mapC fsizeC I.constraints
  let consT := sumC id cs.val
  let nC := lengthC I.constraints
  let R := lengthC I.reports
  let P := lengthC I.policy
  ⟨(⟨I.org.n, I.nDesc, E.val, sh.ℓ, GT.val, GM.val, cl.val, CT.val, subT.val, muM.val, consT.val,
      nC.val, R.val, P.val⟩, t.val, ps.val, T.val),
   t.work + ps.work + T.work + E.work + gs.work + GT.work + GM.work + cl.work + CT.work + subT.work +
     muM.work + cs.work + consT.work + nC.work + R.work + P.work + 16⟩

end Ops

namespace Ops
open Cascade Prep Reduce Costed Inquiry Cascade.FinHigraph

/-! ## 4. Preparation: class check, composed reduction, premise analysis -/

section PrepDefs
variable (I : Input) (T : Array (List (Option Nat)))

/-- Candidate bearers from the table. -/
def cbT (d : Nat) : List Nat := (candOfT I T d).filterMap id

def isFreeLitT (ld : List Nat) (d : Nat) : Bool := (fbT I T d).isNone && ld.contains d

def allowedT (K : List Lit) (ld : List Nat) (d : Nat) : List (Option Nat) :=
  if isFreeLitT I T ld d then (candOfT I T d).filter (satAt K d) else candOfT I T d

def settledT (K : List Lit) : List ((Nat × Nat) × Bool) :=
  K.filterMap (fun l => (fbT I T l.d).map (fun b => ((l.a, b), req l)))

def gateVarsT (SL : List ((Nat × Nat) × Bool)) (g : Gate) : List (Nat × Nat) :=
  g.atoms.filterMap (fun t => match fbT I T t.2.1 with
    | some b => if (stLookup SL (t.1, b)).isNone then some (t.1, b) else none
    | none => none)

/-- The isolation check, from the table. -/
def isoB (K : List Lit) (ld fbs : List Nat) : Bool :=
  K.all (fun l => !isFreeLitT I T ld l.d ||
    ((cbT I T l.d).all (fun b => !fbs.contains b) &&
     K.all (fun l' => !isFreeLitT I T ld l'.d || l'.d == l.d ||
       (cbT I T l.d).all (fun b => !(cbT I T l'.d).contains b))))

def slOKB (SL : List ((Nat × Nat) × Bool)) : Bool :=
  SL.all (fun p => SL.all (fun q => !(p.1 == q.1) || p.2 == q.2))

def feasB (K : List Lit) (ld : List Nat) (slok : Bool) : Bool :=
  (List.range I.nDesc).all (fun d => !(allowedT I T K ld d).isEmpty) &&
    ld.all (fun d => !(allowedT I T K ld d).isEmpty) && slok

def choicesT (sh : Shape) (ax ay : List (Option Nat)) : List (Option Nat × Option Nat) :=
  if sh.x = sh.y then ax.map (fun r => (r, r)) else ax.flatMap (fun rx => ay.map (fun ry => (rx, ry)))

end PrepDefs

/-- Union of bitmaps of size `n` (one `bOrC` per bitmap). -/
def unionC (n : Nat) (bs : List BM) : Costed BM :=
  let z := bEmptyC n
  let r := foldlC (fun acc b => bOrC n acc b) z.val bs
  ⟨r.val, z.work + r.work⟩

theorem foldl_bor_get (n : Nat) (j : Nat) :
    ∀ (bs : List BM) (acc : BM), acc.size = n →
      (bget (bs.foldl (fun acc b => (bOrC n acc b).val) acc) j = true ↔
        j < n ∧ (bget acc j = true ∨ ∃ B ∈ bs, bget B j = true)) ∧
      (bs.foldl (fun acc b => (bOrC n acc b).val) acc).size = n
  | [], acc, h => by
    simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false]
    refine ⟨⟨fun hb => ⟨by rw [← h]; exact bget_lt hb, hb⟩, fun hb => hb.2⟩, h⟩
  | B :: bs, acc, h => by
    simp only [List.foldl_cons]
    have ih := foldl_bor_get n j bs (bOrC n acc B).val (bOrC_size n acc B)
    refine ⟨?_, ih.2⟩
    rw [ih.1, bOrC_get]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨hj, ⟨_, h1 | h1⟩ | ⟨B', hB', h2⟩⟩
      · exact ⟨hj, Or.inl h1⟩
      · exact ⟨hj, Or.inr ⟨B, Or.inl rfl, h1⟩⟩
      · exact ⟨hj, Or.inr ⟨B', Or.inr hB', h2⟩⟩
    · rintro ⟨hj, h1 | ⟨B', rfl | hB', h2⟩⟩
      · exact ⟨hj, Or.inl ⟨hj, Or.inl h1⟩⟩
      · exact ⟨hj, Or.inl ⟨hj, Or.inr h2⟩⟩
      · exact ⟨hj, Or.inr ⟨B', hB', h2⟩⟩

theorem unionC_get (n : Nat) (bs : List BM) (j : Nat) :
    bget (unionC n bs).val j = true ↔ j < n ∧ ∃ B ∈ bs, bget B j = true := by
  simp only [unionC, bEmptyC, foldlC_val, val_mk]
  rw [(foldl_bor_get n j bs _ (by simp)).1, bget_replicate]
  simp

theorem unionC_size (n : Nat) (bs : List BM) : (unionC n bs).val.size = n := by
  simp only [unionC, bEmptyC, foldlC_val, val_mk]
  exact (foldl_bor_get n 0 bs _ (by simp)).2

theorem unionC_work_le (n : Nat) (bs : List BM) : (unionC n bs).work ≤ n + 1 + (bs.length * (n + 2) + 1) := by
  simp only [unionC, bEmptyC, work_mk]
  have := foldlC_work_le (fun acc b => bOrC n acc b) (n + 1) (fun _ _ => le_refl _) (Array.replicate n false) bs
  rw [show n + 1 + 1 = n + 2 by omega] at this
  omega

/-- Everything the preparation computes. -/
structure Ready where
  hgt : Array Nat
  K : List Lit
  es0 : List GEdge
  es1 : List GEdge
  cbx : List Nat
  cby : List Nat
  regs : List (Nat × BM)
  Sx : BM
  Ty : BM
  es2 : List GEdge
  gds : List Nat
  ld : List Nat
  SL : List ((Nat × Nat) × Bool)
  fbs : List Nat
  U : List (Nat × Nat)
  ces : List (GEdge × CGate)
  occ : List (Nat × Bool)
  cgM : Nat
  ax : List (Option Nat)
  ay : List (Option Nat)
  chs : List (Option Nat × Option Nat)
  consOK : Bool
  rankOK : Bool
  fixOK : Bool
  isoOK : Bool
  feas : Bool
  unate : Bool
  deriving Inhabited

/-- Region of one bearer, tagged. -/
def regEntryC (n : Nat) (t : Tab) (ps : List (Nat × Nat)) (dm : Descent) (b : Nat) : Costed (Nat × BM) :=
  let R := regC n t ps dm b
  ⟨(b, R.val), R.work⟩

/-- **The counted preparation.**  It always runs to the end; the class flags are inspected
afterwards (`classB`). -/
def prepC (I : Input) (sh : Shape) (CT : Nat) (t : Tab) (ps : List (Nat × Nat))
    (T : Array (List (Option Nat))) : Costed Ready :=
  let n := I.org.n
  let hg := rankC n ps
  let rk := rankOKC n ps hg.val
  let lc := anyC (fun c => let r := litConjC c; ⟨!r.val, r.work⟩) I.constraints
  let K := knownC I
  let e0 := edgesOfC n t sh.dm sh.edges
  let e1 := ctxEdgesC K.val e0.val
  let cbx : Costed (List Nat) := ⟨cbT I T sh.x, (candOfT I T sh.x).length + 2⟩
  let cby : Costed (List Nat) := ⟨cbT I T sh.y, (candOfT I T sh.y).length + 2⟩
  let rx := mapC (regEntryC n t ps sh.dm) cbx.val
  let ry := mapC (regEntryC n t ps sh.dm) cby.val
  let Sx := unionC n (rx.val.map Prod.snd)
  let Ty := unionC n (ry.val.map Prod.snd)
  let e2 := coneBMC n e1.val Sx.val Ty.val sh.ℓ
  -- `Gate.descs` is built with `++`: at most `gsize²` cells copied, then `gsize` visited
  let gW := (e2.val.map (fun e => e.gate.gsize * e.gate.gsize + e.gate.gsize + 1)).sum + 1
  let fx : Costed Bool := ⟨e2.val.all (fun e => e.gate.descs.all (fun d => (fbT I T d).isSome)), gW⟩
  let gd : Costed (List Nat) := ⟨e2.val.flatMap (fun e => e.gate.descs), gW⟩
  let ld : Costed (List Nat) := ⟨K.val.map Lit.d, K.val.length + 1⟩
  let sl : Costed (List ((Nat × Nat) × Bool)) := ⟨settledT I T K.val, K.val.length + 1⟩
  let slok : Costed Bool := ⟨slOKB sl.val, sl.val.length * (sl.val.length + 1) + 1⟩
  let fbs : Costed (List Nat) := ⟨(ld.val ++ gd.val).filterMap (fbT I T), ld.val.length + gd.val.length + 2⟩
  let isoW := K.val.length * ((ld.val.length + 3) + (CT + 3) * (fbs.val.length + 2) +
    K.val.length * ((ld.val.length + 3) + (CT + 3) * (CT + 4))) + 1
  let iso : Costed Bool := ⟨isoB I T K.val ld.val fbs.val, isoW⟩
  let alW := (ld.val.length + 3) + (CT + 3) * (K.val.length * (K.val.length + 1) + 2)
  let ax : Costed (List (Option Nat)) := ⟨allowedT I T K.val ld.val sh.x, alW⟩
  let ay : Costed (List (Option Nat)) := ⟨allowedT I T K.val ld.val sh.y, alW⟩
  let fe : Costed Bool := ⟨feasB I T K.val ld.val slok.val, (I.nDesc + ld.val.length) * (alW + 2) + 2⟩
  let vs : Costed (List (Nat × Nat)) := ⟨e2.val.flatMap (fun e => gateVarsT I T sl.val e.gate),
    (e2.val.map (fun e => e.gate.gsize * (sl.val.length + 3) + e.gate.gsize * e.gate.gsize + 1)).sum + 1⟩
  let U : Costed (List (Nat × Nat)) := ⟨nub vs.val, vs.val.length * (2 * vs.val.length + 2) + 1⟩
  let cs := mapC (fun e => let c := compileC (fbT I T) sl.val U.val e.gate; ⟨(e, c.val), c.work⟩) e2.val
  let oc : Costed (List (Nat × Bool)) := ⟨cs.val.flatMap (fun p => cgOcc true p.2),
    (cs.val.map (fun p => p.2.size * p.2.size + p.2.size + 1)).sum + 1⟩
  let un := unateC oc.val
  -- `CGate.size` is a traversal: charge every node, plus the scan
  let cm : Costed Nat := ⟨(maxC (fun p => p.2.size) cs.val).val, (cs.val.map (fun p => p.2.size)).sum + cs.val.length + 1⟩
  let ch : Costed (List (Option Nat × Option Nat)) :=
    ⟨choicesT sh ax.val ay.val, ax.val.length * (ay.val.length + 1) + 1⟩
  ⟨{ hgt := hg.val, K := K.val, es0 := e0.val, es1 := e1.val, cbx := cbx.val, cby := cby.val,
     regs := rx.val ++ ry.val, Sx := Sx.val, Ty := Ty.val, es2 := e2.val, gds := gd.val,
     ld := ld.val, SL := sl.val, fbs := fbs.val, U := U.val, ces := cs.val, occ := oc.val,
     cgM := cm.val, ax := ax.val, ay := ay.val, chs := ch.val, consOK := !lc.val, rankOK := rk.val,
     fixOK := fx.val, isoOK := iso.val, feas := fe.val, unate := un.val },
   hg.work + rk.work + lc.work + K.work + e0.work + e1.work + cbx.work + cby.work + rx.work +
     ry.work + Sx.work + Ty.work + e2.work + fx.work + gd.work + ld.work + sl.work + slok.work +
     fbs.work + iso.work + ax.work + ay.work + fe.work + vs.work + U.work + cs.work + oc.work +
     un.work + cm.work + ch.work +
     -- list copies not inside another primitive (see `pbCopies`)
     ((rx.val.length + 1) + (ry.val.length + 1) + (rx.val.length + 1) + (ld.val.length + 1) +
       (ax.val.length * ay.val.length + 1))⟩

/-- The class flags. -/
def classB (rd : Ready) : Bool := rd.consOK && rd.rankOK && rd.fixOK && rd.isoOK

end Ops

namespace Ops
open Cascade Prep Reduce Costed Inquiry Cascade.FinHigraph

/-! ## 5. The preparation computes the specified objects -/

section PrepVal
variable (I : Input) (sh : Shape) (CT : Nat)

/-- The preparation on the tabulated input. -/
abbrev rdOf : Ready := (prepC I sh CT (tabC I.org).val (subPairs I.org) I.cands.toArray).val

theorem fbT_fun : fbT I I.cands.toArray = fb I := funext (fbT_eq I)

theorem cbT_eq (d : Nat) : cbT I I.cands.toArray d = Cascade.Input.bearers I d := by simp [cbT, Cascade.Input.bearers, candOfT_eq]

theorem isFreeLitT_eq (K : List Lit) (d : Nat) :
    isFreeLitT I I.cands.toArray (K.map Lit.d) d = isFreeLit I K d := by
  simp [isFreeLitT, isFreeLit, fbT_eq, litDs]

theorem allowedT_eq (K : List Lit) (d : Nat) :
    allowedT I I.cands.toArray K (K.map Lit.d) d = allowed I K d := by
  simp only [allowedT, allowed, isFreeLitT_eq, candOfT_eq]

theorem settledT_eq (K : List Lit) : settledT I I.cands.toArray K = settledList I K := by
  simp [settledT, settledList, fbT_eq]

theorem rd_K : (rdOf I sh CT).K = known I := by simp [rdOf, prepC, knownC_val]

theorem rd_es1 : (rdOf I sh CT).es1 = es1 I sh := by
  simp only [rdOf, prepC, ctxEdgesC_val, edgesOfC_val, knownC_val, es1]

theorem regEntry_val (b : Nat) :
    (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm b).val = (b, Reg I sh b) := rfl

theorem rd_regs : (rdOf I sh CT).regs =
    (Cascade.Input.bearers I sh.x).map (fun b => (b, Reg I sh b)) ++ (Cascade.Input.bearers I sh.y).map (fun b => (b, Reg I sh b)) := by
  simp only [rdOf, prepC, mapC_val, cbT_eq, regEntry_val]

theorem union_regs_get (d : Nat) (s : Nat) :
    bget (unionC I.org.n (((Cascade.Input.bearers I d).map (fun b => (b, Reg I sh b))).map Prod.snd)).val s = true ↔
      ∃ a ∈ regList I sh d, a.val = s := by
  rw [unionC_get]
  simp only [List.map_map, List.mem_map, Function.comp_apply]
  constructor
  · rintro ⟨hs, B, ⟨b, hb, rfl⟩, hB⟩
    exact ⟨⟨s, hs⟩, (mem_regList d ⟨s, hs⟩).mpr ⟨b, hb, hB⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hB⟩ := (mem_regList d a).mp ha
    exact ⟨a.isLt, Reg I sh b, ⟨b, hb, rfl⟩, hB⟩

theorem rd_Sx_get (s : Nat) : bget (rdOf I sh CT).Sx s = true ↔ ∃ a ∈ regList I sh sh.x, a.val = s := by
  have h := union_regs_get I sh sh.x s
  have e : (rdOf I sh CT).Sx = (unionC I.org.n
      (((Cascade.Input.bearers I sh.x).map (fun b => (b, Reg I sh b))).map Prod.snd)).val := by
    show (unionC I.org.n ((mapC (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm)
      (cbT I I.cands.toArray sh.x)).val.map Prod.snd)).val = _
    rw [mapC_val, cbT_eq]; rfl
  rw [e]; exact h

theorem rd_Ty_get (s : Nat) : bget (rdOf I sh CT).Ty s = true ↔ ∃ a ∈ regList I sh sh.y, a.val = s := by
  have h := union_regs_get I sh sh.y s
  have e : (rdOf I sh CT).Ty = (unionC I.org.n
      (((Cascade.Input.bearers I sh.y).map (fun b => (b, Reg I sh b))).map Prod.snd)).val := by
    show (unionC I.org.n ((mapC (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm)
      (cbT I I.cands.toArray sh.y)).val.map Prod.snd)).val = _
    rw [mapC_val, cbT_eq]; rfl
  rw [e]; exact h

theorem rd_Sx_size : (rdOf I sh CT).Sx.size = I.org.n := unionC_size _ _
theorem rd_Ty_size : (rdOf I sh CT).Ty.size = I.org.n := unionC_size _ _

theorem rd_es2_def : (rdOf I sh CT).es2 =
    (coneBMC I.org.n (rdOf I sh CT).es1 (rdOf I sh CT).Sx (rdOf I sh CT).Ty sh.ℓ).val := rfl

theorem rd_es2 : (rdOf I sh CT).es2 = es2 I sh := by
  rw [rd_es2_def, coneBMC_eq _ (regList I sh sh.x) (regList I sh sh.y) _ _ sh.ℓ (rd_Sx_size I sh CT)
    (rd_Ty_size I sh CT) (rd_Sx_get I sh CT) (rd_Ty_get I sh CT), rd_es1]
  rfl

theorem rd_gds_def : (rdOf I sh CT).gds = (rdOf I sh CT).es2.flatMap (fun e => e.gate.descs) := rfl
theorem rd_gds : (rdOf I sh CT).gds = gds I sh := by rw [rd_gds_def, rd_es2]; rfl

theorem rd_ld : (rdOf I sh CT).ld = litDs (known I) := by
  show (knownC I).val.map Lit.d = _; rw [knownC_val]; rfl

theorem rd_SL : (rdOf I sh CT).SL = SLof I := by
  show settledT I I.cands.toArray (knownC I).val = _; rw [knownC_val, settledT_eq]; rfl

theorem gateVarsT_eq (g : Gate) : gateVarsT I I.cands.toArray (SLof I) g = gateVars I g := by
  unfold gateVarsT gateVars
  apply List.filterMap_congr
  intro t _
  rw [fbT_eq]
  try (cases fb I t.2.1 <;> rfl)

theorem rd_U_def : (rdOf I sh CT).U =
    nub ((rdOf I sh CT).es2.flatMap (fun e => gateVarsT I I.cands.toArray (rdOf I sh CT).SL e.gate)) := rfl

theorem rd_U : (rdOf I sh CT).U = Uof I sh := by
  rw [rd_U_def, rd_es2, rd_SL]
  unfold Uof
  congr 1
  apply List.flatMap_congr
  intro e _
  exact gateVarsT_eq I e.gate

theorem rd_ces_def : (rdOf I sh CT).ces = (rdOf I sh CT).es2.map
    (fun e => (e, compile (fbT I I.cands.toArray) (rdOf I sh CT).SL (rdOf I sh CT).U e.gate)) := by
  show (mapC _ _).val = _
  rw [mapC_val]; rfl

theorem rd_ces : (rdOf I sh CT).ces = ces I sh := by
  rw [rd_ces_def, rd_es2, rd_SL, rd_U, fbT_fun]; rfl

theorem rd_occ_def : (rdOf I sh CT).occ = (rdOf I sh CT).ces.flatMap (fun p => cgOcc true p.2) := rfl
theorem rd_occ : (rdOf I sh CT).occ = occ I sh := by rw [rd_occ_def, rd_ces]; rfl

theorem rd_ax : (rdOf I sh CT).ax = allowed I (known I) sh.x := by
  show allowedT I I.cands.toArray (knownC I).val ((knownC I).val.map Lit.d) sh.x = _
  rw [knownC_val, allowedT_eq]

theorem rd_ay : (rdOf I sh CT).ay = allowed I (known I) sh.y := by
  show allowedT I I.cands.toArray (knownC I).val ((knownC I).val.map Lit.d) sh.y = _
  rw [knownC_val, allowedT_eq]

theorem rd_chs_def : (rdOf I sh CT).chs = choicesT sh (rdOf I sh CT).ax (rdOf I sh CT).ay := rfl
theorem rd_chs : (rdOf I sh CT).chs = choices I sh := by
  rw [rd_chs_def, rd_ax, rd_ay]; rfl

theorem rd_fbs : (rdOf I sh CT).fbs = FBS I (known I) (gds I sh) := by
  show ((rdOf I sh CT).ld ++ (rdOf I sh CT).gds).filterMap (fbT I I.cands.toArray) = _
  rw [rd_ld, rd_gds, fbT_fun]; rfl

theorem slOKB_iff (SL : List ((Nat × Nat) × Bool)) : slOKB SL = true ↔ SLConsistent SL := by
  simp only [slOKB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    ne_eq, beq_iff_eq, SLConsistent]
  constructor
  · intro h p hp q hq hpq
    rcases h p hp q hq with h | h
    · exact absurd hpq h
    · exact h
  · intro h p hp q hq
    by_cases hpq : p.1 = q.1
    · exact Or.inr (h p hp q hq hpq)
    · exact Or.inl hpq

theorem rd_feas : (rdOf I sh CT).feas = true ↔ Feasible I (known I) := by
  show feasB I I.cands.toArray (knownC I).val ((knownC I).val.map Lit.d)
    (slOKB (settledT I I.cands.toArray (knownC I).val)) = true ↔ _
  rw [knownC_val, settledT_eq]
  simp only [feasB, allowedT_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, slOKB_iff, Feasible, litDs]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem rd_unate (h : (rdOf I sh CT).unate = true) : Unate (occ I sh) := by
  rw [← rd_occ I sh CT]
  exact unateC_sound h

theorem rd_consOK : (rdOf I sh CT).consOK = true → ∀ c ∈ I.constraints, litConj c = true := by
  intro h c hc
  change (!(anyC (fun c => (⟨!(litConjC c).val, (litConjC c).work⟩ : Costed Bool)) I.constraints).val) = true at h
  simp only [Bool.not_eq_true', anyC_val, List.any_eq_false, Bool.not_eq_true] at h
  have := h c hc
  simpa [litConjC_val] using this

theorem rd_fixOK : (rdOf I sh CT).fixOK = true → ∀ e ∈ es2 I sh, ∀ d ∈ e.gate.descs, (fb I d).isSome = true := by
  intro h
  change (rdOf I sh CT).es2.all (fun e => e.gate.descs.all (fun d => (fbT I I.cands.toArray d).isSome)) = true at h
  rw [rd_es2, fbT_fun] at h
  simp only [List.all_eq_true] at h
  exact h

theorem rd_isoOK : (rdOf I sh CT).isoOK = true → Isolated I (known I) (gds I sh) := by
  intro hi
  change isoB I I.cands.toArray (rdOf I sh CT).K (rdOf I sh CT).ld (rdOf I sh CT).fbs = true at hi
  rw [rd_K, rd_ld, rd_fbs] at hi
  simp only [isoB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    beq_iff_eq] at hi
  intro d hd
  have hdm : d ∈ litDs (known I) := by
    simp only [isFreeLit, Bool.and_eq_true, List.contains_iff_mem] at hd; exact hd.2
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hdm
  have hfl : isFreeLitT I I.cands.toArray (litDs (known I)) l.d = true := by
    unfold litDs; rw [isFreeLitT_eq]; exact hd
  rcases hi l hl with h0 | ⟨hA, hB⟩
  · rw [hfl] at h0; cases h0
  · refine ⟨fun b hb hbF => ?_, fun d' hd' hne b hb hb' => ?_⟩
    · have := hA b (by rw [cbT_eq]; exact hb)
      exact absurd hbF (by simpa [List.contains_iff_mem] using this)
    · have hdm' : d' ∈ litDs (known I) := by
        simp only [isFreeLit, Bool.and_eq_true, List.contains_iff_mem] at hd'; exact hd'.2
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hdm'
      have hfl' : isFreeLitT I I.cands.toArray (litDs (known I)) l'.d = true := by
        unfold litDs; rw [isFreeLitT_eq]; exact hd'
      rcases hB l' hl' with (h0 | h0) | h0
      · rw [hfl'] at h0; cases h0
      · exact hne h0
      · have := h0 b (by rw [cbT_eq]; exact hb)
        exact absurd hb' (by simpa [List.contains_iff_mem, cbT_eq] using this)

theorem rd_rankOK : (rdOf I sh CT).rankOK = true →
    (∀ p ∈ subPairs I.org, (rdOf I sh CT).hgt.getD p.2 0 < (rdOf I sh CT).hgt.getD p.1 0) ∧
    (∀ a, a < I.org.n → (rdOf I sh CT).hgt.getD a 0 ≤ I.org.n) := rankOKC_sound

/-- **Class soundness**: a passing class check gives the supported class. -/
theorem classB_sound {S : Catalogue} {r : Request} (hsh : shapeOf S r = some sh)
    (h : classB (rdOf I sh CT) = true) : ClassOK S I r sh (rdOf I sh CT).hgt := by
  simp only [classB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, hr⟩, hf⟩, hi⟩ := h
  exact ⟨hsh, rd_consOK I sh CT hc, (rd_rankOK I sh CT hr).1, (rd_rankOK I sh CT hr).2,
    rd_fixOK I sh CT hf, rd_isoOK I sh CT hi⟩

end PrepVal

end Ops

namespace Ops
open Cascade Prep Reduce Costed Inquiry Cascade.FinHigraph

/-! ## 6. Solving with the chosen direct plan -/

def regOfC (regs : List (Nat × BM)) (b : Nat) : Costed BM :=
  let r := findC (fun p => p.1 == b) regs
  ⟨(r.val.map Prod.snd).getD #[], r.work⟩

def routeC (n ℓ : Nat) (cs : List (GEdge × CGate)) (regs : List (Nat × BM)) (b c m : Nat) :
    Costed Bool :=
  let Rb := regOfC regs b
  let Rc := regOfC regs c
  let A := reachWithinC n (fun p : GEdge × CGate => p.1.src) (fun p => p.1.dst)
    (fun p => cgEvalC m p.2) cs ℓ Rb.val
  let M := bMeetC n A.val Rc.val
  ⟨M.val, Rb.work + Rc.work + A.work + M.work⟩

def routeOptC (n ℓ : Nat) (cs : List (GEdge × CGate)) (regs : List (Nat × BM))
    (rx ry : Option Nat) (m : Nat) : Costed Bool :=
  match rx, ry with
  | some b, some c => routeC n ℓ cs regs b c m
  | _, _ => ⟨false, 1⟩

def yesC (n ℓ : Nat) (cs : List (GEdge × CGate)) (regs : List (Nat × BM)) (g mt : Nat) :
    DPlan → Option Nat × Option Nat → Costed Bool
  | .valuation, c => anyNatC (fun m => routeOptC n ℓ cs regs c.1 c.2 m) (2 ^ g)
  | .extremes, c => routeOptC n ℓ cs regs c.1 c.2 mt

def noC (n ℓ : Nat) (cs : List (GEdge × CGate)) (regs : List (Nat × BM)) (g mb : Nat) :
    DPlan → Option Nat × Option Nat → Costed Bool
  | .valuation, c => anyNatC (fun m => let x := routeOptC n ℓ cs regs c.1 c.2 m; ⟨!x.val, x.work⟩) (2 ^ g)
  | .extremes, c => let x := routeOptC n ℓ cs regs c.1 c.2 mb; ⟨!x.val, x.work⟩

def presupC (sh : Shape) (rx ry : Option Nat) : Costed Bool := ⟨presupOK sh rx ry, sh.ds.length + 1⟩

/-- **The chosen plan, counted.** -/
def solveC (sh : Shape) (rd : Ready) (n : Nat) (p : DPlan) (mt mb : Nat) : Costed Poss :=
  if rd.feas then
    let g := rd.U.length
    let a := anyC (fun c => let pr := presupC sh c.1 c.2
      if pr.val then let y := yesC n sh.ℓ rd.ces rd.regs g mt p c; ⟨y.val, pr.work + y.work⟩
      else ⟨false, pr.work⟩) rd.chs
    let b := anyC (fun c => let pr := presupC sh c.1 c.2
      if pr.val then let y := noC n sh.ℓ rd.ces rd.regs g mb p c; ⟨y.val, pr.work + y.work⟩
      else ⟨false, pr.work⟩) rd.chs
    let i := anyC (fun c => let pr := presupC sh c.1 c.2; ⟨!pr.val, pr.work⟩) rd.chs
    ⟨⟨a.val, b.val, i.val⟩, a.work + b.work + i.work + 1⟩
  else ⟨⟨false, false, false⟩, 1⟩

/-! ### Values -/

theorem anyC_congr {α : Type} (f : α → Costed Bool) (g : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, (f a).val = g a) → (anyC f l).val = l.any g
  | [], _ => rfl
  | a :: l, h => by
    have ih := anyC_congr f g l (fun x hx => h x (by simp [hx]))
    rw [anyC_val] at ih ⊢
    simp only [List.any_cons]
    rw [h a (by simp), ih]

theorem anyNatC_congr (p q : Nat → Costed Bool) (h : ∀ m, (p m).val = (q m).val) :
    ∀ N, (anyNatC p N).val = (anyNatC q N).val
  | 0 => rfl
  | N + 1 => by
    simp only [anyNatC]
    rw [anyNatC_congr p q h N]
    split <;> simp [h N]

section SolveVal
variable (I : Input) (sh : Shape) (CT : Nat)

theorem regOf_val {b : Nat} (hb : b ∈ Cascade.Input.bearers I sh.x ∨ b ∈ Cascade.Input.bearers I sh.y) :
    (regOfC (rdOf I sh CT).regs b).val = Reg I sh b := by
  rw [rd_regs]
  simp only [regOfC, findC_val, val_mk]
  set L := (Cascade.Input.bearers I sh.x).map (fun b => (b, Reg I sh b)) ++ (Cascade.Input.bearers I sh.y).map (fun b => (b, Reg I sh b))
  cases hf : L.find? (fun p => p.1 == b) with
  | none =>
    rw [List.find?_eq_none] at hf
    exfalso
    have hm : (b, Reg I sh b) ∈ L := by
      rcases hb with hb | hb
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    exact absurd (by simp) (hf _ hm)
  | some p =>
    simp only [Option.map_some, Option.getD_some]
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    simp only [L, List.mem_append, List.mem_map] at h1
    rcases h1 with ⟨b', _, rfl⟩ | ⟨b', _, rfl⟩ <;> simp only at h2 <;> subst h2 <;> rfl

theorem routeC_val {b c : Nat} (hb : b ∈ Cascade.Input.bearers I sh.x ∨ b ∈ Cascade.Input.bearers I sh.y) (hc : c ∈ Cascade.Input.bearers I sh.x ∨ c ∈ Cascade.Input.bearers I sh.y)
    (m : Nat) : (routeC I.org.n sh.ℓ (rdOf I sh CT).ces (rdOf I sh CT).regs b c m).val = route I sh b c m := by
  simp only [routeC, val_mk, regOf_val I sh CT hb, regOf_val I sh CT hc, rd_ces]
  rfl

theorem routeOptC_val {rx ry : Option Nat} (hx : rx ∈ allowed I (known I) sh.x)
    (hy : ry ∈ allowed I (known I) sh.y) (m : Nat) :
    (routeOptC I.org.n sh.ℓ (rdOf I sh CT).ces (rdOf I sh CT).regs rx ry m).val = routeOpt I sh rx ry m := by
  cases rx with
  | none => cases ry <;> rfl
  | some b =>
    cases ry with
    | none => rfl
    | some c =>
      have hb : b ∈ Cascade.Input.bearers I sh.x := by
        simp only [Cascade.Input.bearers, List.mem_filterMap, id_eq]; exact ⟨some b, allowed_sub hx, rfl⟩
      have hc : c ∈ Cascade.Input.bearers I sh.y := by
        simp only [Cascade.Input.bearers, List.mem_filterMap, id_eq]; exact ⟨some c, allowed_sub hy, rfl⟩
      exact routeC_val I sh CT (Or.inl hb) (Or.inr hc) m

/-- **The counted solver computes the direct evaluator.** -/
theorem solveC_val (p : DPlan) :
    (solveC sh (rdOf I sh CT) I.org.n p (maskTop (occ I sh) (Uof I sh).length)
      (maskBot (occ I sh) (Uof I sh).length)).val = evalPoss I sh p (rdOf I sh CT).feas := by
  unfold solveC evalPoss
  split
  · rename_i hf
    simp only [hf, ite_true, val_mk]
    rw [rd_chs, rd_U]
    have hmem : ∀ c ∈ choices I sh, c.1 ∈ allowed I (known I) sh.x ∧ c.2 ∈ allowed I (known I) sh.y :=
      fun c hc => ⟨((mem_choices c).mp hc).1, ((mem_choices c).mp hc).2.1⟩
    congr 1
    · refine anyC_congr _ _ _ (fun c hc => ?_)
      obtain ⟨hx, hy⟩ := hmem c hc
      simp only [presupC, val_mk]
      by_cases hp : presupOK sh c.1 c.2 = true
      · simp only [hp, ↓reduceIte, val_mk, Bool.true_and]
        cases p with
        | valuation =>
          simp only [yesC, yesTest, anyNat]
          exact anyNatC_congr _ _ (fun m => by simp [routeOptC_val I sh CT hx hy m]) _
        | extremes => exact routeOptC_val I sh CT hx hy _
      · simp [hp]
    · refine anyC_congr _ _ _ (fun c hc => ?_)
      obtain ⟨hx, hy⟩ := hmem c hc
      simp only [presupC, val_mk]
      by_cases hp : presupOK sh c.1 c.2 = true
      · simp only [hp, ↓reduceIte, val_mk, Bool.true_and]
        cases p with
        | valuation =>
          simp only [noC, noTest, anyNat]
          exact anyNatC_congr _ _ (fun m => by simp [routeOptC_val I sh CT hx hy m]) _
        | extremes => simp [noC, noTest, routeOptC_val I sh CT hx hy]
      · simp [hp]
    · refine anyC_congr _ _ _ (fun c _ => ?_)
      simp [presupC]
  · rename_i hf
    simp only [Bool.not_eq_true] at hf
    simp [hf]

end SolveVal

/-! ### Work -/

/-- Work of one route evaluation. -/
def routeW (n ℓ nregs nces cgM : Nat) : Nat :=
  2 * (nregs + 1) + (n + 2 + ℓ * (2 * n + 4 + nces * (cgM + 3))) + (2 * n + 1)

theorem regOfC_work_le (regs : List (Nat × BM)) (b : Nat) : (regOfC regs b).work ≤ regs.length + 1 := by
  simp only [regOfC, work_mk]; exact findC_work_le _ _

theorem routeC_work_le (n ℓ : Nat) (cs : List (GEdge × CGate)) (regs : List (Nat × BM)) (b c m cgM : Nat)
    (hcg : ∀ p ∈ cs, p.2.size ≤ cgM) :
    (routeC n ℓ cs regs b c m).work ≤ routeW n ℓ regs.length cs.length cgM := by
  simp only [routeC, work_mk, routeW, bMeetC]
  have h1 := regOfC_work_le regs b
  have h2 := regOfC_work_le regs c
  have h3 := reachWithinC_work_le n (fun p : GEdge × CGate => p.1.src) (fun p => p.1.dst)
    (fun p => cgEvalC m p.2) cs cgM (fun p hp => by simpa using hcg p hp) ℓ (regOfC regs b).val
  omega

theorem routeOptC_work_le (n ℓ : Nat) (cs : List (GEdge × CGate)) (regs : List (Nat × BM))
    (rx ry : Option Nat) (m cgM : Nat) (hcg : ∀ p ∈ cs, p.2.size ≤ cgM) :
    (routeOptC n ℓ cs regs rx ry m).work ≤ routeW n ℓ regs.length cs.length cgM := by
  unfold routeOptC
  split
  · exact routeC_work_le n ℓ cs regs _ _ m cgM hcg
  · simp [routeW]; omega

/-- Per-choice work of a plan's test. -/
def testW (p : DPlan) (g rw : Nat) : Nat :=
  match p with
  | .valuation => 2 ^ g * (rw + 1) + 1
  | .extremes => rw

/-- **The plan certificate**, a function of the reduced view only. -/
def solveBound (p : DPlan) (nch nds g rw : Nat) : Nat :=
  3 * (nch * (nds + 2 + testW p g rw + 1) + 1) + 1

theorem solveC_work_le (sh : Shape) (rd : Ready) (n : Nat) (p : DPlan) (mt mb cgM : Nat)
    (hcg : ∀ q ∈ rd.ces, q.2.size ≤ cgM) :
    (solveC sh rd n p mt mb).work ≤
      solveBound p rd.chs.length sh.ds.length rd.U.length
        (routeW n sh.ℓ rd.regs.length rd.ces.length cgM) := by
  set rw := routeW n sh.ℓ rd.regs.length rd.ces.length cgM
  have hro : ∀ rx ry m, (routeOptC n sh.ℓ rd.ces rd.regs rx ry m).work ≤ rw :=
    fun rx ry m => routeOptC_work_le _ _ _ _ rx ry m cgM hcg
  have hyes : ∀ c, (yesC n sh.ℓ rd.ces rd.regs rd.U.length mt p c).work ≤ testW p rd.U.length rw := by
    intro c
    cases p with
    | valuation =>
      simp only [yesC, testW]
      exact anyNatC_work_le _ rw (fun m => hro _ _ m) _
    | extremes => exact hro _ _ _
  have hno : ∀ c, (noC n sh.ℓ rd.ces rd.regs rd.U.length mb p c).work ≤ testW p rd.U.length rw := by
    intro c
    cases p with
    | valuation =>
      simp only [noC, testW]
      exact anyNatC_work_le _ rw (fun m => by simp only [work_mk]; exact hro _ _ m) _
    | extremes => simp only [noC, work_mk, testW]; exact hro _ _ _
  unfold solveC solveBound
  split
  · simp only [work_mk]
    have ha := anyC_work_le (fun c => let pr := presupC sh c.1 c.2
      if pr.val then let y := yesC n sh.ℓ rd.ces rd.regs rd.U.length mt p c; (⟨y.val, pr.work + y.work⟩ : Costed Bool)
      else ⟨false, pr.work⟩) (sh.ds.length + 1 + testW p rd.U.length rw) rd.chs (fun c _ => by
        simp only [presupC]
        by_cases hp : presupOK sh c.1 c.2 = true
        · simp only [hp, ↓reduceIte, work_mk]; have := hyes c; omega
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, work_mk]; omega)
    have hb := anyC_work_le (fun c => let pr := presupC sh c.1 c.2
      if pr.val then let y := noC n sh.ℓ rd.ces rd.regs rd.U.length mb p c; (⟨y.val, pr.work + y.work⟩ : Costed Bool)
      else ⟨false, pr.work⟩) (sh.ds.length + 1 + testW p rd.U.length rw) rd.chs (fun c _ => by
        simp only [presupC]
        by_cases hp : presupOK sh c.1 c.2 = true
        · simp only [hp, ↓reduceIte, work_mk]; have := hno c; omega
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, work_mk]; omega)
    have hi := anyC_work_le (fun c => let pr := presupC sh c.1 c.2; (⟨!pr.val, pr.work⟩ : Costed Bool))
      (sh.ds.length + 1 + testW p rd.U.length rw) rd.chs (fun c _ => by simp [presupC])
    have e : sh.ds.length + 1 + testW p rd.U.length rw + 1 = sh.ds.length + 2 + testW p rd.U.length rw := by omega
    rw [e] at ha hb hi
    have hm : rd.chs.length * (sh.ds.length + 2 + testW p rd.U.length rw) ≤
        rd.chs.length * (sh.ds.length + 2 + testW p rd.U.length rw + 1) := Nat.mul_le_mul_left _ (by omega)
    dsimp only at ha hb hi ⊢
    omega
  · simp only [work_mk]; omega

end Ops

namespace Ops
open Cascade Prep Reduce Costed Inquiry Cascade.FinHigraph

/-! ## 7. Plan selection by certified total work -/

/-- Plan certificates and the choice.  Both certificates are computed (and charged); the
extremes plan is eligible only when the occurrences are unate. -/
structure Selection where
  plan : DPlan
  cert : Nat
  certVal : Nat
  certExt : Nat
  mt : Nat
  mb : Nat
  deriving Repr, Inhabited

def solveE (p : DPlan) (nch nds g rw : Nat) : NE :=
  let tw : NE := match p with
    | .valuation => .add (.mul (.pow2 g) (.add (.lit rw) (.lit 1))) (.lit 1)
    | .extremes => .lit rw
  .add (.mul (.lit 3) (.add (.mul (.lit nch) (.add (.add (.lit (nds + 2)) tw) (.lit 1))) (.lit 1))) (.lit 1)

theorem solveE_eval (p : DPlan) (nch nds g rw : Nat) : (solveE p nch nds g rw).eval = solveBound p nch nds g rw := by
  cases p <;> simp [solveE, NE.eval, solveBound, testW]

theorem solveE_nodes (p : DPlan) (nch nds g rw : Nat) : (solveE p nch nds g rw).nodes ≤ 20 := by
  cases p <;> simp [solveE, NE.nodes]

def selectC (sh : Shape) (rd : Ready) (n : Nat) : Costed Selection :=
  let g := rd.U.length
  -- word range: masks are numbers below `2^g`; they are built only when `g < 62`
  let small := decide (g < 62)
  let mt : Costed Nat := if small then ⟨maskTop rd.occ g, g * (rd.occ.length + 3) + 1⟩ else ⟨0, 1⟩
  let mb : Costed Nat := if small then ⟨maskBot rd.occ g, g * (rd.occ.length + 3) + 1⟩ else ⟨0, 1⟩
  let rw := routeW n sh.ℓ rd.regs.length rd.ces.length rd.cgM
  let cv := (solveE .valuation rd.chs.length sh.ds.length g rw).satC
  let ce := (solveE .extremes rd.chs.length sh.ds.length g rw).satC
  let ext := small && rd.unate && decide (ce.val ≤ cv.val)
  ⟨⟨if ext then .extremes else .valuation, if ext then ce.val else cv.val, cv.val, ce.val, mt.val, mb.val⟩,
   rd.U.length + 1 + mt.work + mb.work + cv.work + ce.work + 12⟩

theorem selectC_cert (sh : Shape) (rd : Ready) (n : Nat) :
    (selectC sh rd n).val.cert = (solveE (selectC sh rd n).val.plan rd.chs.length sh.ds.length rd.U.length
      (routeW n sh.ℓ rd.regs.length rd.ces.length rd.cgM)).satC.val := by
  simp only [selectC]
  split <;> rfl

theorem selectC_ok (sh : Shape) (rd : Ready) (n : Nat) :
    (selectC sh rd n).val.plan = .extremes → rd.unate = true := by
  simp only [selectC]
  split
  · rename_i h; intro _; simp only [Bool.and_eq_true] at h; exact h.1.2
  · intro h; cases h

/-- The extremes plan is chosen only within the word range, with the two extreme masks. -/
theorem selectC_masks (sh : Shape) (rd : Ready) (n : Nat) (h : (selectC sh rd n).val.plan = .extremes) :
    rd.U.length < 62 ∧ (selectC sh rd n).val.mt = maskTop rd.occ rd.U.length ∧
      (selectC sh rd n).val.mb = maskBot rd.occ rd.U.length := by
  by_cases hs : rd.U.length < 62
  · refine ⟨hs, ?_, ?_⟩ <;> simp [selectC, hs]
  · exfalso
    revert h
    simp [selectC, hs]

/-- With the valuation plan the masks passed to the solver are not used. -/
theorem solveC_valuation_masks (sh : Shape) (rd : Ready) (n mt mb mt' mb' : Nat) :
    solveC sh rd n .valuation mt mb = solveC sh rd n .valuation mt' mb' := by
  simp [solveC, yesC, noC]

theorem selectC_work_le (sh : Shape) (rd : Ready) (n : Nat) :
    (selectC sh rd n).work ≤ rd.U.length + 1 + 2 * (rd.U.length * (rd.occ.length + 3) + 1) + 80 + 12 := by
  have h1 := NE.satC_work (solveE .valuation rd.chs.length sh.ds.length rd.U.length
    (routeW n sh.ℓ rd.regs.length rd.ces.length rd.cgM))
  have h2 := NE.satC_work (solveE .extremes rd.chs.length sh.ds.length rd.U.length
    (routeW n sh.ℓ rd.regs.length rd.ces.length rd.cgM))
  have h3 := solveE_nodes .valuation rd.chs.length sh.ds.length rd.U.length
    (routeW n sh.ℓ rd.regs.length rd.ces.length rd.cgM)
  have h4 := solveE_nodes .extremes rd.chs.length sh.ds.length rd.U.length
    (routeW n sh.ℓ rd.regs.length rd.ces.length rd.cgM)
  by_cases hs : rd.U.length < 62
  · simp only [selectC, hs, decide_true, ↓reduceIte, work_mk]; omega
  · simp only [selectC, hs, decide_false, Bool.false_eq_true, ↓reduceIte, work_mk]; omega

/-! ## 8. The run -/

inductive RunResult where
  /-- the verdict, the plan used, and the certificate the whole run's work is within. -/
  | answered (v : Verdict) (plan : DPlan) (cert : Nat)
  /-- the task is outside the supported class (a reason, not an answer). -/
  | outOfClass (reason : String)
  /-- the certificate exceeds the allowance at the named stage: **not certified by this method**,
  never an answer. -/
  | notCertified (stage : String) (cert allowance : Nat)
  deriving Repr, Inhabited

/-- What the trace records about one run (before/after quantities of the reduction). -/
structure Trace where
  blobs : Nat
  admittedEdges : Nat
  settledEdges : Nat
  coneEdges : Nat
  srcRegion : Nat
  tgtRegion : Nat
  vars : Nat
  choices : Nat
  unate : Bool
  deriving Repr, Inhabited

/-- Preflight bound: shape, parameters, preparation, selection, and the preflight's own cost. -/
def preE (S : Catalogue) (sh : Shape) (p : Params) (prepB : Nat) : NE :=
  .add (.lit (sh.φ.size * (sh.φ.size + 1) + (S.length + 2) + (sh.ds.length * 2 + 1) + 1))
    (.add (.lit (paramsBoundOf p)) (.add (.lit prepB)
      (.add (.lit (p.E * p.GM + 1 + 2 * (p.E * p.GM * (2 * (p.E * p.GM) + 3) + 1) + 80 + 12))
        (.lit (40 + traceBoundOf p)))))
where
  traceBoundOf (p : Params) : Nat :=
    3 * (p.E + 1) + 2 * (2 * p.n + 1) + (p.E * p.GM + 1) + ((p.CT + 1) * (p.CT + 1) + 1) + 1
  paramsBoundOf (p : Params) : Nat :=
    (p.subT + p.n * p.muM + 3 * p.n + p.n + 1) + (2 * p.subT + 2 * p.n + 1) + (p.cl + 1) + (p.E + 1) +
      (p.GT + p.E + 1) + (p.E + 1) + (p.E + 1) + (p.cl + 1) + (p.CT + p.cl + 1) + (p.subT + 1) +
      (p.n * p.muM + 2 * p.n + 1) +
      (p.consT + p.nC + 1) + (p.nC + 1) + (p.nC + 1) + (p.R + 1) + (p.P + 1) + 16

end Ops

namespace Ops
open Cascade Prep Reduce Costed Inquiry Cascade.FinHigraph

/-! ## 9. The preparation certificate -/

/-- Bound on admitted literals. -/
def Params.KB (p : Params) : Nat := p.consT + p.R
/-- Bound on the candidates of one description. -/
def Params.CB (p : Params) : Nat := p.CT + 1
/-- Bound on the gate nodes of the edges. -/
def Params.EG (p : Params) : Nat := p.E * p.GM
/-- Work of one region. -/
def Params.RB (p : Params) : Nat :=
  (p.n * (p.muM + 2) + p.n + 1) + (2 * p.n + 3 + p.n * (2 * p.n + 4 + p.subT * 4)) + (p.n * 2 + p.n + 1)
/-- Work of one allowed-referent list. -/
def Params.alB (p : Params) : Nat := (p.KB + 3) + (p.CT + 3) * (p.KB * (p.KB + 1) + 2)

/-- The stage bounds of the preparation, in the order `prepC` runs them. -/
def pbRank (p : Params) : Nat := p.n + 1 + (p.n * (p.n + 3 + p.subT * 4) + 1)
def pbRankOK (p : Params) : Nat := p.subT * 4 + 1 + (p.n * 3 + 1) + 1
def pbLitConj (p : Params) : Nat := p.nC * (2 * p.consT + 1) + 1
def pbKnown (p : Params) : Nat :=
  p.nC * (p.consT * (p.consT + 2) + 1) + 1 + (p.R * (p.P + 4) + 1) + p.consT + p.R + 2 + p.consT
def pbEdges (p : Params) : Nat := p.E * 5 + 1
def pbCtx (p : Params) : Nat := p.E * (p.GM * (p.KB * 14 + 4) + 3) + p.E + 2
def pbCb (p : Params) : Nat := p.CB + 2
def pbRegs (p : Params) : Nat := p.CB * (p.RB + 1) + 1
def pbUnion (p : Params) : Nat := p.n + 1 + (p.CB * (p.n + 2) + 1)
def pbCone (p : Params) : Nat := 2 * (2 * p.n + 3 + p.ℓ * (2 * p.n + 4 + p.E * 4)) + (p.E * 3 + 1)
def pbGates (p : Params) : Nat := p.E * (p.GM * p.GM + p.GM + 1) + 1
def pbLits (p : Params) : Nat := p.KB + 1
def pbSLOK (p : Params) : Nat := p.KB * (p.KB + 1) + 1
def pbFBS (p : Params) : Nat := p.KB + p.EG + 2
def pbIso (p : Params) : Nat :=
  p.KB * ((p.KB + 3) + (p.CT + 3) * (p.KB + p.EG + 2) + p.KB * ((p.KB + 3) + (p.CT + 3) * (p.CT + 4))) + 1
def pbFeas (p : Params) : Nat := (p.nD + p.KB) * (p.alB + 2) + 2
def pbVars (p : Params) : Nat := p.E * (p.GM * (p.KB + 3) + p.GM * p.GM + 1) + 1
def pbNub (p : Params) : Nat := p.EG * (2 * p.EG + 2) + 1
def pbCompile (p : Params) : Nat := p.E * (p.GM * (p.KB + p.EG + 4) + 1) + 1
def pbOcc (p : Params) : Nat := p.E * (2 * p.GM * (2 * p.GM) + 2 * p.GM + 1) + 1
def pbUnate (p : Params) : Nat := (2 * p.EG) * ((2 * p.EG) * 4 + 2) + 2
def pbCgM (p : Params) : Nat := p.E * (2 * p.GM) + p.E + 1
def pbChoices (p : Params) : Nat := p.CB * (p.CB + 1) + 1
/-- List copies not inside another primitive: the two `map Prod.snd` feeding the unions, the `++`
of the two region lists, the `++` copy of `ld` in `fbs`, and the flatten of the choices. -/
def pbCopies (p : Params) : Nat := 3 * (p.CB + 1) + (p.KB + 1) + (p.CB * p.CB + 1)

/-- **The preparation certificate**, a closed form in the input parameters. -/
def prepBound (p : Params) : Nat :=
  pbRank p + pbRankOK p + pbLitConj p + pbKnown p + pbEdges p + pbCtx p + pbCb p + pbCb p +
  pbRegs p + pbRegs p + pbUnion p + pbUnion p + pbCone p + pbGates p + pbGates p + pbLits p + pbLits p +
  pbSLOK p + pbFBS p + pbIso p + p.alB + p.alB + pbFeas p + pbVars p + pbNub p + pbCompile p +
  pbOcc p + pbUnate p + pbCgM p + pbChoices p + pbCopies p

end Ops

namespace Ops
open Cascade Prep Reduce Costed Inquiry Cascade.FinHigraph

/-- Count the members of a bitmap (charged `n + 1`). -/
def bCount (n : Nat) (A : BM) : Nat := (List.range n).countP (fun i => bget A i)

/-- The trace of one run: before/after quantities of the reduction (charged by its scans). -/
def traceC (n : Nat) (rd : Ready) : Costed Trace :=
  ⟨⟨n, rd.es0.length, rd.es1.length, rd.es2.length, bCount n rd.Sx, bCount n rd.Ty, rd.U.length,
    rd.chs.length, rd.unate⟩,
   (rd.es0.length + 1) + (rd.es1.length + 1) + (rd.es2.length + 1) + 2 * (2 * n + 1) + (rd.U.length + 1) +
     (rd.chs.length + 1) + 1⟩

/-- **The certified path.** -/
def runC (S : Catalogue) (I : Input) (r : Request) (B : Nat) : Costed (RunResult × Option Trace) :=
  let s0 := shapeC S r
  match s0.val with
  | none => ⟨(.outOfClass "request shape (presupposition: tt or a conjunction of denotes atoms over the arguments; body: one link slot on two description terms)", none),
      s0.work + 1⟩
  | some sh =>
    let pc := paramsC I sh
    let p := pc.val.1
    let pre := (preE S sh p (prepBound p)).satC
    if decide (cap ≤ B) || decide (B < pre.val) then
      ⟨(.notCertified "preflight" pre.val B, none), s0.work + pc.work + pre.work + 2⟩
    else
      let rd := prepC I sh p.CT pc.val.2.1 pc.val.2.2.1 pc.val.2.2.2
      let tr := traceC I.org.n rd.val
      if !(classB rd.val) then
        ⟨(.outOfClass "class (literal constraints, rank certificate, fixed gate descriptions, isolation)",
          some tr.val), s0.work + pc.work + pre.work + rd.work + tr.work + 3⟩
      else
        let sel := selectC sh rd.val I.org.n
        let C := satAdd pre.val sel.val.cert
        if B < C then
          ⟨(.notCertified "solve" C B, some tr.val), s0.work + pc.work + pre.work + rd.work + tr.work + sel.work + 4⟩
        else
          let ans := solveC sh rd.val I.org.n sel.val.plan sel.val.mt sel.val.mb
          ⟨(.answered (Verdict.ofPoss ans.val) sel.val.plan C, some tr.val),
           s0.work + pc.work + pre.work + rd.work + tr.work + sel.work + ans.work + 5⟩

end Ops

namespace Ops
open Cascade Prep Reduce Costed Inquiry Cascade.FinHigraph

/-! ## 10. Length facts used by the certificates -/

theorem sum_map_le_mul {α : Type} (f : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ a ∈ l, f a ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a (by simp)
    have := sum_map_le_mul f c l (fun x hx => h x (by simp [hx]))
    rw [Nat.succ_mul]; omega

theorem known_length (I : Input) :
    (known I).length ≤ (I.constraints.map Fml.size).sum + I.reports.length := by
  simp only [known, List.length_append, List.length_flatMap]
  have h1 : (I.constraints.map (fun c => (litsOfFml c).length)).sum ≤ (I.constraints.map Fml.size).sum := by
    apply List.sum_le_sum; intro c _; exact litsOfFml_length c
  have h2 : (I.reports.map (fun r => (litsOfReport I r).length)).sum ≤ I.reports.length := by
    have := sum_map_le_mul (fun r => (litsOfReport I r).length) 1 I.reports (fun r _ => by
      unfold litsOfReport; split <;> simp)
    simpa using this
  omega

theorem getD_length_le (L : List (List (Option Nat))) (d : Nat) :
    (L.getD d []).length ≤ (L.map List.length).sum := by
  induction L generalizing d with
  | nil => simp
  | cons a L ih =>
    cases d with
    | zero => simp
    | succ d => simp only [List.getD_cons_succ, List.map_cons, List.sum_cons]; have := ih d; omega

theorem candOfT_length (I : Input) (d : Nat) :
    (candOfT I I.cands.toArray d).length ≤ (I.cands.map List.length).sum + 1 := by
  rw [candOfT_eq]
  unfold Input.candOf
  split
  · have := getD_length_le I.cands d; omega
  · simp

theorem cbT_length (I : Input) (d : Nat) :
    (cbT I I.cands.toArray d).length ≤ (I.cands.map List.length).sum + 1 :=
  le_trans (List.length_filterMap_le _ _) (candOfT_length I d)

theorem allowedT_length (I : Input) (K : List Lit) (ld : List Nat) (d : Nat) :
    (allowedT I I.cands.toArray K ld d).length ≤ (I.cands.map List.length).sum + 1 := by
  unfold allowedT
  split
  · exact le_trans (List.length_filter_le _ _) (candOfT_length I d)
  · exact candOfT_length I d

theorem _root_.Prep.Gate.descs_length_le (g : Gate) : g.descs.length ≤ g.gsize := by
  induction g with
  | always => simp [Gate.descs]
  | attr _ _ _ => simp [Gate.descs, Gate.gsize]
  | not g ih => simp only [Gate.descs, Gate.gsize]; omega
  | and g h ihg ihh => simp only [Gate.descs, Gate.gsize, List.length_append]; omega
  | or g h ihg ihh => simp only [Gate.descs, Gate.gsize, List.length_append]; omega

theorem gateVarsT_length (I : Input) (T : Array (List (Option Nat))) (SL : List ((Nat × Nat) × Bool))
    (g : Gate) : (gateVarsT I T SL g).length ≤ g.gsize :=
  le_trans (List.length_filterMap_le _ _) (Gate.atoms_length_le g)

theorem length_flatMap_le_sum {α β : Type} (f : α → List β) (w : α → Nat) (h : ∀ a, (f a).length ≤ w a) :
    ∀ l : List α, (l.flatMap f).length ≤ (l.map w).sum
  | [] => by simp
  | a :: l => by
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    have := h a; have := length_flatMap_le_sum f w h l; omega

end Ops

namespace Ops
open Cascade Prep Reduce Costed Inquiry Cascade.FinHigraph

/-! ## 11. The preparation is within its certificate -/

section PrepWork
variable (I : Input) (sh : Shape)

abbrev pOf : Params := (paramsC I sh).val.1

theorem p_n : (pOf I sh).n = I.org.n := rfl
theorem p_nD : (pOf I sh).nD = I.nDesc := rfl
theorem p_E : (pOf I sh).E = sh.edges.length := rfl
theorem p_ℓ : (pOf I sh).ℓ = sh.ℓ := rfl
theorem p_CT : (pOf I sh).CT = (I.cands.map List.length).sum := by simp [pOf, paramsC, sumC]
theorem p_subT : (pOf I sh).subT = (subPairs I.org).length := by
  simp [pOf, paramsC, lengthC, subPairsC_val]
theorem p_consT : (pOf I sh).consT = (I.constraints.map Fml.size).sum := by
  simp [pOf, paramsC, sumC, mapC_val, fsizeC]
theorem p_nC : (pOf I sh).nC = I.constraints.length := rfl
theorem p_R : (pOf I sh).R = I.reports.length := rfl
theorem p_P : (pOf I sh).P = I.policy.length := rfl

theorem p_GM : ∀ e ∈ sh.edges, e.gate.gsize ≤ (pOf I sh).GM := by
  intro e he
  have := le_maxC id ((mapC (fun e : GEdge => gsizeC e.gate) sh.edges).val) e.gate.gsize
    (by simp only [mapC_val, gsizeC, val_mk, List.mem_map]; exact ⟨e, he, rfl⟩)
  simpa [pOf, paramsC] using this

theorem p_muM : ∀ y, ((tabC I.org).val.mu.getD y []).length ≤ (pOf I sh).muM := by
  intro y
  by_cases hy : y < I.org.n
  · have := le_maxC (fun a => ((tabC I.org).val.mu.getD a []).length) (List.range I.org.n) y
      (List.mem_range.mpr hy)
    simpa [pOf, paramsC] using this
  · have : (tabC I.org).val.mu.getD y [] = [] := by
      simp only [tabC, Array.getD_eq_getD_getElem?]
      rw [Array.getElem?_eq_none (by simp; omega)]; rfl
    rw [this]; simp

theorem consT_ge {c : Fml} (hc : c ∈ I.constraints) : c.size ≤ (pOf I sh).consT := by
  rw [p_consT]; exact le_sum_map Fml.size hc

theorem K_le : (known I).length ≤ (pOf I sh).KB := by
  simp only [Params.KB, p_consT, p_R]; exact known_length I

/-- Edges after settlement and cone are among the admitted, hence the supplied, edges. -/
theorem es2_sub : ∀ e ∈ es2 I sh, e ∈ es1 I sh := fun e he => cone_sub _ _ _ _ _ e he

theorem es1_len : (es1 I sh).length ≤ sh.edges.length :=
  le_trans (ctxEdges_length_le _ _) (List.length_filter_le _ _)

theorem es2_len : (es2 I sh).length ≤ sh.edges.length :=
  le_trans (List.length_filter_le _ _) (es1_len I sh)

theorem es1_gsize : ∀ e ∈ es1 I sh, e.gate.gsize ≤ (pOf I sh).GM :=
  ctxEdges_gsize _ _ _ (fun e he => p_GM I sh e (List.mem_filter.mp he).1)

theorem es2_gsize : ∀ e ∈ es2 I sh, e.gate.gsize ≤ (pOf I sh).GM :=
  fun e he => es1_gsize I sh e (es2_sub I sh e he)

theorem sum_es2_le (f : GEdge → Nat) (c : Nat) (h : ∀ e ∈ es2 I sh, f e ≤ c) :
    ((es2 I sh).map f).sum ≤ sh.edges.length * c :=
  le_trans (sum_map_le_mul f c _ h) (Nat.mul_le_mul_right c (es2_len I sh))

theorem gds_len : (gds I sh).length ≤ (pOf I sh).EG := by
  unfold gds Params.EG
  refine le_trans (length_flatMap_le_sum _ (fun e => e.gate.gsize) (fun e => Gate.descs_length_le e.gate) _) ?_
  exact sum_es2_le I sh _ _ (es2_gsize I sh)

theorem vars_len :
    ((es2 I sh).flatMap (fun e => gateVarsT I I.cands.toArray (SLof I) e.gate)).length ≤ (pOf I sh).EG := by
  refine le_trans (length_flatMap_le_sum _ (fun e => e.gate.gsize)
    (fun e => gateVarsT_length I _ _ e.gate) _) ?_
  exact sum_es2_le I sh _ _ (es2_gsize I sh)

theorem U_len : (Uof I sh).length ≤ (pOf I sh).EG := by
  unfold Uof
  refine le_trans (length_nub_le _) ?_
  have := vars_len I sh
  simp only [gateVarsT_eq] at this
  exact this

theorem ces_size : ∀ q ∈ ces I sh, q.2.size ≤ 2 * (pOf I sh).GM := by
  intro q hq
  unfold ces at hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  exact le_trans (compile_size _ _ _ e.gate) (by have := es2_gsize I sh e he; omega)

theorem occ_len : (occ I sh).length ≤ 2 * (pOf I sh).EG := by
  unfold occ
  refine le_trans (length_flatMap_le_sum _ (fun q => q.2.size) (fun q => cgOcc_length_le true q.2) _) ?_
  refine le_trans (sum_map_le_mul _ (2 * (pOf I sh).GM) _ (ces_size I sh)) ?_
  unfold ces Params.EG
  rw [List.length_map]
  have := es2_len I sh
  rw [p_E] at *
  calc (es2 I sh).length * (2 * (pOf I sh).GM) ≤ sh.edges.length * (2 * (pOf I sh).GM) :=
        Nat.mul_le_mul_right _ this
    _ = 2 * (sh.edges.length * (pOf I sh).GM) := by ring

end PrepWork

end Ops

namespace Ops
open Cascade Prep Reduce Costed Inquiry Cascade.FinHigraph

section PrepWork2
variable (I : Input) (sh : Shape)

/-- Shorthands for the intermediate values of the preparation on the tabulated input. -/
abbrev vK : List Lit := (knownC I).val
abbrev vE0 : List GEdge := (edgesOfC I.org.n (tabC I.org).val sh.dm sh.edges).val
abbrev vE1 : List GEdge := (ctxEdgesC (vK I) (vE0 I sh)).val
abbrev vRX : List (Nat × BM) :=
  (mapC (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm) (cbT I I.cands.toArray sh.x)).val
abbrev vRY : List (Nat × BM) :=
  (mapC (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm) (cbT I I.cands.toArray sh.y)).val
abbrev vSx : BM := (unionC I.org.n ((vRX I sh).map Prod.snd)).val
abbrev vTy : BM := (unionC I.org.n ((vRY I sh).map Prod.snd)).val
abbrev vE2 : List GEdge := (coneBMC I.org.n (vE1 I sh) (vSx I sh) (vTy I sh) sh.ℓ).val
abbrev vGD : List Nat := (vE2 I sh).flatMap (fun e => e.gate.descs)
abbrev vLD : List Nat := (vK I).map Lit.d
abbrev vSL : List ((Nat × Nat) × Bool) := settledT I I.cands.toArray (vK I)
abbrev vFBS : List Nat := (vLD I ++ vGD I sh).filterMap (fbT I I.cands.toArray)
abbrev vAlW : Nat := ((vLD I).length + 3) +
  ((pOf I sh).CT + 3) * ((vK I).length * ((vK I).length + 1) + 2)
abbrev vVS : List (Nat × Nat) := (vE2 I sh).flatMap (fun e => gateVarsT I I.cands.toArray (vSL I) e.gate)
abbrev vU : List (Nat × Nat) := nub (vVS I sh)
abbrev vCS : List (GEdge × CGate) :=
  (mapC (fun e => let c := compileC (fbT I I.cands.toArray) (vSL I) (vU I sh) e.gate;
    (⟨(e, c.val), c.work⟩ : Costed (GEdge × CGate))) (vE2 I sh)).val
abbrev vOcc : List (Nat × Bool) := (vCS I sh).flatMap (fun p => cgOcc true p.2)
abbrev vAX : List (Option Nat) := allowedT I I.cands.toArray (vK I) (vLD I) sh.x
abbrev vAY : List (Option Nat) := allowedT I I.cands.toArray (vK I) (vLD I) sh.y

/-- The preparation's work, stage by stage (definitional). -/
theorem prepC_work_eq :
    (prepC I sh (pOf I sh).CT (tabC I.org).val (subPairs I.org) I.cands.toArray).work =
      (rankC I.org.n (subPairs I.org)).work +
      (rankOKC I.org.n (subPairs I.org) (rankC I.org.n (subPairs I.org)).val).work +
      (anyC (fun c => (⟨!(litConjC c).val, (litConjC c).work⟩ : Costed Bool)) I.constraints).work +
      (knownC I).work + (edgesOfC I.org.n (tabC I.org).val sh.dm sh.edges).work +
      (ctxEdgesC (vK I) (vE0 I sh)).work +
      ((candOfT I I.cands.toArray sh.x).length + 2) + ((candOfT I I.cands.toArray sh.y).length + 2) +
      (mapC (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm) (cbT I I.cands.toArray sh.x)).work +
      (mapC (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm) (cbT I I.cands.toArray sh.y)).work +
      (unionC I.org.n ((vRX I sh).map Prod.snd)).work + (unionC I.org.n ((vRY I sh).map Prod.snd)).work +
      (coneBMC I.org.n (vE1 I sh) (vSx I sh) (vTy I sh) sh.ℓ).work +
      (((vE2 I sh).map (fun e => e.gate.gsize * e.gate.gsize + e.gate.gsize + 1)).sum + 1) +
      (((vE2 I sh).map (fun e => e.gate.gsize * e.gate.gsize + e.gate.gsize + 1)).sum + 1) +
      ((vK I).length + 1) + ((vK I).length + 1) +
      ((vSL I).length * ((vSL I).length + 1) + 1) +
      ((vLD I).length + (vGD I sh).length + 2) +
      ((vK I).length * (((vLD I).length + 3) + ((pOf I sh).CT + 3) * ((vFBS I sh).length + 2) +
        (vK I).length * (((vLD I).length + 3) + ((pOf I sh).CT + 3) * ((pOf I sh).CT + 4))) + 1) +
      vAlW I sh + vAlW I sh +
      ((I.nDesc + (vLD I).length) * (vAlW I sh + 2) + 2) +
      (((vE2 I sh).map (fun e => e.gate.gsize * ((vSL I).length + 3) + e.gate.gsize * e.gate.gsize + 1)).sum + 1) +
      ((vVS I sh).length * (2 * (vVS I sh).length + 2) + 1) +
      (mapC (fun e => let c := compileC (fbT I I.cands.toArray) (vSL I) (vU I sh) e.gate;
        (⟨(e, c.val), c.work⟩ : Costed (GEdge × CGate))) (vE2 I sh)).work +
      (((vCS I sh).map (fun p => p.2.size * p.2.size + p.2.size + 1)).sum + 1) +
      (unateC (vOcc I sh)).work +
      (((vCS I sh).map (fun p => p.2.size)).sum + (vCS I sh).length + 1) +
      ((vAX I sh).length * ((vAY I sh).length + 1) + 1) +
      (((vRX I sh).length + 1) + ((vRY I sh).length + 1) + ((vRX I sh).length + 1) + ((vLD I).length + 1) +
        ((vAX I sh).length * (vAY I sh).length + 1)) := rfl

theorem vK_eq : vK I = known I := knownC_val I
theorem vE1_eq : vE1 I sh = es1 I sh := by
  simp only [vE1, vE0, vK, ctxEdgesC_val, edgesOfC_val, knownC_val, es1]
theorem vE2_eq : vE2 I sh = es2 I sh := rd_es2 I sh (pOf I sh).CT

theorem vSL_eq : vSL I = SLof I := by simp [vSL, vK, knownC_val, settledT_eq, SLof]

theorem vCS_eq : vCS I sh = ces I sh := rd_ces I sh (pOf I sh).CT

theorem vOcc_eq : vOcc I sh = occ I sh := rd_occ I sh (pOf I sh).CT

theorem prepC_work_le :
    (prepC I sh (pOf I sh).CT (tabC I.org).val (subPairs I.org) I.cands.toArray).work ≤
      prepBound (pOf I sh) := by
  rw [prepC_work_eq]
  have pn := p_n I sh
  have pnD := p_nD I sh
  have pE := p_E I sh
  have pℓ := p_ℓ I sh
  have pCT := p_CT I sh
  have psubT := p_subT I sh
  have pconsT := p_consT I sh
  have pnC := p_nC I sh
  have pR := p_R I sh
  have pP := p_P I sh
  have pGM := p_GM I sh
  have pmu := p_muM I sh
  have pcons : ∀ c ∈ I.constraints, c.size ≤ (pOf I sh).consT := fun c hc => consT_ge I sh hc
  have pK := K_le I sh
  have pes1 := es1_len I sh
  have pes2 := es2_len I sh
  have pg2 := es2_gsize I sh
  have pgds := gds_len I sh
  have pvars := vars_len I sh
  have pU := U_len I sh
  have pces := ces_size I sh
  have pocc := occ_len I sh
  set p := pOf I sh with hp
  have hK : (vK I).length ≤ p.KB := by rw [vK_eq]; exact pK
  have hE1 : (vE1 I sh).length ≤ p.E := by rw [vE1_eq, pE]; exact pes1
  have hE2 : (vE2 I sh).length ≤ p.E := by rw [vE2_eq, pE]; exact pes2
  have hcx : (cbT I I.cands.toArray sh.x).length ≤ p.CB := by
    simp only [Params.CB]; rw [pCT]; exact cbT_length I sh.x
  have hcy : (cbT I I.cands.toArray sh.y).length ≤ p.CB := by
    simp only [Params.CB]; rw [pCT]; exact cbT_length I sh.y
  have hSL : (vSL I).length ≤ p.KB := by
    simp only [vSL, settledT]; exact le_trans (List.length_filterMap_le _ _) hK
  have hLD : (vLD I).length ≤ p.KB := by simp only [vLD, List.length_map]; exact hK
  have hGD : (vGD I sh).length ≤ p.EG := by
    have := pgds; simp only [vGD]; rw [vE2_eq]; exact this
  have hFBS : (vFBS I sh).length ≤ p.KB + p.EG := by
    simp only [vFBS]
    refine le_trans (List.length_filterMap_le _ _) ?_
    rw [List.length_append]; omega
  have hVS : (vVS I sh).length ≤ p.EG := by
    have := pvars; simp only [vVS]; rw [vE2_eq, vSL_eq]; exact this
  have hU : (vU I sh).length ≤ p.EG := le_trans (length_nub_le _) hVS
  have hCSl : (vCS I sh).length ≤ p.E := by rw [vCS_eq]; unfold ces; rw [List.length_map, pE]; exact pes2
  have hOcc : (vOcc I sh).length ≤ 2 * p.EG := by rw [vOcc_eq]; exact pocc
  have hAX : (vAX I sh).length ≤ p.CB := by
    simp only [Params.CB]; rw [pCT]; exact allowedT_length I _ _ sh.x
  have hAY : (vAY I sh).length ≤ p.CB := by
    simp only [Params.CB]; rw [pCT]; exact allowedT_length I _ _ sh.y
  have hG2 : ∀ e ∈ vE2 I sh, e.gate.gsize ≤ p.GM := by rw [vE2_eq]; exact pg2
  -- stage bounds
  have s1 : (rankC I.org.n (subPairs I.org)).work ≤ pbRank p := by
    have := rankC_work_le I.org.n (subPairs I.org); simp only [pbRank]; rw [pn, psubT]; exact this
  have s2 : (rankOKC I.org.n (subPairs I.org) (rankC I.org.n (subPairs I.org)).val).work ≤ pbRankOK p := by
    have := rankOKC_work_le I.org.n (subPairs I.org) (rankC I.org.n (subPairs I.org)).val
    simp only [pbRankOK]; rw [pn, psubT]; exact this
  have s3 : (anyC (fun c => (⟨!(litConjC c).val, (litConjC c).work⟩ : Costed Bool)) I.constraints).work ≤
      pbLitConj p := by
    have := anyC_work_le (fun c => (⟨!(litConjC c).val, (litConjC c).work⟩ : Costed Bool)) (2 * p.consT)
      I.constraints (fun c hc => by
        simp only [work_mk]; exact le_trans (litConjC_work_le c) (by have := pcons c hc; omega))
    simp only [pbLitConj]; rw [pnC]; exact this
  have s4 : (knownC I).work ≤ pbKnown p := by
    simp only [knownC, work_mk, pbKnown]
    have ha := mapC_work_le litsOfFmlC (p.consT * (p.consT + 2)) I.constraints (fun c hc => by
      have h1 := litsOfFmlC_work_le c
      have h2 := pcons c hc
      calc (litsOfFmlC c).work ≤ c.size * (c.size + 2) := h1
        _ ≤ p.consT * (p.consT + 2) := Nat.mul_le_mul h2 (by omega))
    have hb := mapC_work_le (litsOfReportC I) (p.P + 3) I.reports (fun r _ => by
      simp only [litsOfReportC, policyOfC, work_mk]
      have := findC_work_le (fun q : Nat × Policy => q.1 == r.source) I.policy
      rw [pP]; omega)
    have hsa : ((mapC litsOfFmlC I.constraints).val.map List.length).sum ≤ p.consT := by
      rw [mapC_val, List.map_map, pconsT]
      apply List.sum_le_sum; intro c _
      simp only [Function.comp_apply, litsOfFmlC_val]; exact litsOfFml_length c
    have hsb : ((mapC (litsOfReportC I) I.reports).val.map List.length).sum ≤ p.R := by
      rw [mapC_val, List.map_map, pR]
      have := sum_map_le_mul ((List.length ∘ fun r => (litsOfReportC I r).val)) 1 I.reports (fun r _ => by
        simp only [Function.comp_apply, litsOfReportC_val]; unfold litsOfReport; split <;> simp)
      simpa using this
    rw [← pnC] at ha; rw [← pR] at hb
    have e : p.P + 3 + 1 = p.P + 4 := rfl
    rw [e] at hb
    omega
  have s5 : (edgesOfC I.org.n (tabC I.org).val sh.dm sh.edges).work ≤ pbEdges p := by
    have := edgesOfC_work_le I.org.n (tabC I.org).val sh.dm sh.edges
    simp only [pbEdges]; rw [pE]; exact this
  have s6 : (ctxEdgesC (vK I) (vE0 I sh)).work ≤ pbCtx p := by
    have hE0 : (vE0 I sh).length ≤ p.E := by
      simp only [vE0, edgesOfC_val]; rw [pE]; exact List.length_filter_le _ _
    have hG0 : ∀ e ∈ vE0 I sh, e.gate.gsize ≤ p.GM := by
      intro e he; simp only [vE0, edgesOfC_val] at he; exact pGM e (List.mem_filter.mp he).1
    have := ctxEdgesC_work_le (vK I) (vE0 I sh) p.GM hG0
    simp only [pbCtx]
    calc _ ≤ _ := this
      _ ≤ p.E * (p.GM * (p.KB * 14 + 4) + 3) + p.E + 2 := by gcongr
  have s7 : (candOfT I I.cands.toArray sh.x).length + 2 ≤ pbCb p := by
    simp only [pbCb, Params.CB]; rw [pCT]; have := candOfT_length I sh.x; omega
  have s8 : (candOfT I I.cands.toArray sh.y).length + 2 ≤ pbCb p := by
    simp only [pbCb, Params.CB]; rw [pCT]; have := candOfT_length I sh.y; omega
  have hreg : ∀ b, (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm b).work ≤ p.RB := by
    intro b
    have := regC_work_le I.org.n (tabC I.org).val (subPairs I.org) sh.dm b p.muM pmu
    simp only [regEntryC, work_mk, Params.RB]; rw [pn, psubT]; exact this
  have s9 : (mapC (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm) (cbT I I.cands.toArray sh.x)).work ≤
      pbRegs p := by
    have := mapC_work_le _ p.RB (cbT I I.cands.toArray sh.x) (fun b _ => hreg b)
    simp only [pbRegs]
    calc _ ≤ _ := this
      _ ≤ p.CB * (p.RB + 1) + 1 := by gcongr
  have s10 : (mapC (regEntryC I.org.n (tabC I.org).val (subPairs I.org) sh.dm) (cbT I I.cands.toArray sh.y)).work ≤
      pbRegs p := by
    have := mapC_work_le _ p.RB (cbT I I.cands.toArray sh.y) (fun b _ => hreg b)
    simp only [pbRegs]
    calc _ ≤ _ := this
      _ ≤ p.CB * (p.RB + 1) + 1 := by gcongr
  have s11 : (unionC I.org.n ((vRX I sh).map Prod.snd)).work ≤ pbUnion p := by
    have := unionC_work_le I.org.n ((vRX I sh).map Prod.snd)
    have hl : ((vRX I sh).map Prod.snd).length ≤ p.CB := by simp only [vRX, List.length_map, mapC_val]; exact hcx
    simp only [pbUnion]; rw [pn]
    calc _ ≤ _ := this
      _ ≤ I.org.n + 1 + (p.CB * (I.org.n + 2) + 1) := by gcongr
  have s12 : (unionC I.org.n ((vRY I sh).map Prod.snd)).work ≤ pbUnion p := by
    have := unionC_work_le I.org.n ((vRY I sh).map Prod.snd)
    have hl : ((vRY I sh).map Prod.snd).length ≤ p.CB := by simp only [vRY, List.length_map, mapC_val]; exact hcy
    simp only [pbUnion]; rw [pn]
    calc _ ≤ _ := this
      _ ≤ I.org.n + 1 + (p.CB * (I.org.n + 2) + 1) := by gcongr
  have s13 : (coneBMC I.org.n (vE1 I sh) (vSx I sh) (vTy I sh) sh.ℓ).work ≤ pbCone p := by
    have := coneBMC_work_le I.org.n (vE1 I sh) (vSx I sh) (vTy I sh) sh.ℓ
    simp only [pbCone]; rw [pn, pℓ]
    have hl : sh.ℓ - 1 ≤ sh.ℓ := Nat.sub_le _ _
    calc _ ≤ _ := this
      _ ≤ 2 * (2 * I.org.n + 3 + sh.ℓ * (2 * I.org.n + 4 + p.E * 4)) + (p.E * 3 + 1) := by gcongr
  have hgW : ((vE2 I sh).map (fun e => e.gate.gsize * e.gate.gsize + e.gate.gsize + 1)).sum + 1 ≤ pbGates p := by
    have := sum_map_le_mul (fun e : GEdge => e.gate.gsize * e.gate.gsize + e.gate.gsize + 1)
      (p.GM * p.GM + p.GM + 1) (vE2 I sh)
      (fun e he => by
        have h1 := hG2 e he
        have h2 : e.gate.gsize * e.gate.gsize ≤ p.GM * p.GM := Nat.mul_le_mul h1 h1
        omega)
    simp only [pbGates]
    calc _ ≤ (vE2 I sh).length * (p.GM * p.GM + p.GM + 1) + 1 := by omega
      _ ≤ p.E * (p.GM * p.GM + p.GM + 1) + 1 := by gcongr
  have s16 : (vK I).length + 1 ≤ pbLits p := by simp only [pbLits]; omega
  have s18 : (vSL I).length * ((vSL I).length + 1) + 1 ≤ pbSLOK p := by
    simp only [pbSLOK]; gcongr
  have s19 : (vLD I).length + (vGD I sh).length + 2 ≤ pbFBS p := by simp only [pbFBS]; omega
  have s20 : (vK I).length * (((vLD I).length + 3) + (p.CT + 3) * ((vFBS I sh).length + 2) +
        (vK I).length * (((vLD I).length + 3) + (p.CT + 3) * (p.CT + 4))) + 1 ≤ pbIso p := by
    simp only [pbIso]
    have h1 : (vFBS I sh).length + 2 ≤ p.KB + p.EG + 2 := by omega
    gcongr
  have s21 : vAlW I sh ≤ p.alB := by
    simp only [vAlW, Params.alB]
    rw [← hp]
    gcongr
  have s23 : (I.nDesc + (vLD I).length) * (vAlW I sh + 2) + 2 ≤ pbFeas p := by
    simp only [pbFeas]; rw [pnD]; gcongr
  have s24 : ((vE2 I sh).map (fun e => e.gate.gsize * ((vSL I).length + 3) + e.gate.gsize * e.gate.gsize + 1)).sum + 1
      ≤ pbVars p := by
    have := sum_map_le_mul (fun e : GEdge => e.gate.gsize * ((vSL I).length + 3) + e.gate.gsize * e.gate.gsize + 1)
      (p.GM * (p.KB + 3) + p.GM * p.GM + 1) (vE2 I sh) (fun e he => by
        have h1 := hG2 e he
        have : e.gate.gsize * ((vSL I).length + 3) ≤ p.GM * (p.KB + 3) := Nat.mul_le_mul h1 (by omega)
        have h2 : e.gate.gsize * e.gate.gsize ≤ p.GM * p.GM := Nat.mul_le_mul h1 h1
        omega)
    simp only [pbVars]
    calc _ ≤ (vE2 I sh).length * (p.GM * (p.KB + 3) + p.GM * p.GM + 1) + 1 := by omega
      _ ≤ p.E * (p.GM * (p.KB + 3) + p.GM * p.GM + 1) + 1 := by gcongr
  have s25 : (vVS I sh).length * (2 * (vVS I sh).length + 2) + 1 ≤ pbNub p := by
    simp only [pbNub]; gcongr
  have s26 : (mapC (fun e => (⟨(e, (compileC (fbT I I.cands.toArray) (vSL I) (vU I sh) e.gate).val),
        (compileC (fbT I I.cands.toArray) (vSL I) (vU I sh) e.gate).work⟩ : Costed (GEdge × CGate)))
        (vE2 I sh)).work ≤ pbCompile p := by
    have := mapC_work_le (fun e => (⟨(e, (compileC (fbT I I.cands.toArray) (vSL I) (vU I sh) e.gate).val),
        (compileC (fbT I I.cands.toArray) (vSL I) (vU I sh) e.gate).work⟩ : Costed (GEdge × CGate)))
        (p.GM * (p.KB + p.EG + 4)) (vE2 I sh)
      (fun e he => by
        simp only [compileC, work_mk]
        exact Nat.mul_le_mul (hG2 e he) (by omega))
    simp only [pbCompile]
    calc _ ≤ _ := this
      _ ≤ p.E * (p.GM * (p.KB + p.EG + 4) + 1) + 1 := by gcongr
  have hsz : ∀ q ∈ vCS I sh, q.2.size ≤ 2 * p.GM := by rw [vCS_eq]; exact pces
  have s27 : ((vCS I sh).map (fun p => p.2.size * p.2.size + p.2.size + 1)).sum + 1 ≤ pbOcc p := by
    have := sum_map_le_mul (fun q : GEdge × CGate => q.2.size * q.2.size + q.2.size + 1)
      (2 * p.GM * (2 * p.GM) + 2 * p.GM + 1) (vCS I sh)
      (fun q hq => by
        have h1 := hsz q hq
        have h2 : q.2.size * q.2.size ≤ 2 * p.GM * (2 * p.GM) := Nat.mul_le_mul h1 h1
        omega)
    simp only [pbOcc]
    calc _ ≤ (vCS I sh).length * (2 * p.GM * (2 * p.GM) + 2 * p.GM + 1) + 1 := by omega
      _ ≤ p.E * (2 * p.GM * (2 * p.GM) + 2 * p.GM + 1) + 1 := by gcongr
  have s28 : (unateC (vOcc I sh)).work ≤ pbUnate p := by
    have := unateC_work_le (vOcc I sh)
    simp only [pbUnate]
    calc _ ≤ _ := this
      _ ≤ (2 * p.EG) * ((2 * p.EG) * 4 + 2) + 2 := by gcongr
  have s29 : ((vCS I sh).map (fun p => p.2.size)).sum + (vCS I sh).length + 1 ≤ pbCgM p := by
    have := sum_map_le_mul (fun q : GEdge × CGate => q.2.size) (2 * p.GM) (vCS I sh) hsz
    simp only [pbCgM]
    have h3 : (vCS I sh).length * (2 * p.GM) ≤ p.E * (2 * p.GM) := Nat.mul_le_mul_right _ hCSl
    omega
  have s30 : (vAX I sh).length * ((vAY I sh).length + 1) + 1 ≤ pbChoices p := by
    simp only [pbChoices]; gcongr
  have s31 : ((vRX I sh).length + 1) + ((vRY I sh).length + 1) + ((vRX I sh).length + 1) + ((vLD I).length + 1) +
      ((vAX I sh).length * (vAY I sh).length + 1) ≤ pbCopies p := by
    have hrx : (vRX I sh).length ≤ p.CB := by simp only [vRX, mapC_val, List.length_map]; exact hcx
    have hry : (vRY I sh).length ≤ p.CB := by simp only [vRY, mapC_val, List.length_map]; exact hcy
    have hxy : (vAX I sh).length * (vAY I sh).length ≤ p.CB * p.CB := Nat.mul_le_mul hAX hAY
    simp only [pbCopies]; omega
  simp only [prepBound]
  omega

end PrepWork2

end Ops

namespace Ops
open Cascade Prep Reduce Costed Inquiry Cascade.FinHigraph

/-! ## 12. The parameter pass and the shape recognition are within their bounds -/

theorem sum_range_add (n : Nat) (f g : Nat → Nat) :
    ((List.range n).map (fun a => f a + g a)).sum = ((List.range n).map f).sum + ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.range_succ, List.map_append, List.sum_append, ih, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]; omega

theorem sum_range_const (n c : Nat) : ((List.range n).map (fun _ => c)).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.range_succ, List.map_append, List.sum_append, ih, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]; rw [Nat.succ_mul]; omega

theorem subPairs_len_eq (O : Org) :
    (subPairs O).length = ((List.range O.n).map (fun a => ((tabC O).val.sub.getD a []).length)).sum := by
  rw [← subPairsC_val]
  simp [subPairsC, List.length_flatMap]

theorem paramsC_work_le (I : Input) (sh : Shape) :
    (paramsC I sh).work ≤ preE.paramsBoundOf (pOf I sh) := by
  simp only [paramsC, work_mk, preE.paramsBoundOf]
  have hmu : ((List.range I.org.n).map (fun a => ((tabC I.org).val.mu.getD a []).length)).sum ≤
      I.org.n * (pOf I sh).muM := by
    have := sum_map_le_mul (fun a => ((tabC I.org).val.mu.getD a []).length) (pOf I sh).muM
      (List.range I.org.n) (fun a _ => p_muM I sh a)
    simpa using this
  have htab : (tabC I.org).work = (subPairs I.org).length +
      ((List.range I.org.n).map (fun a => ((tabC I.org).val.mu.getD a []).length)).sum + 3 * I.org.n + I.org.n + 1 := by
    have e1 := sum_range_add I.org.n (fun a => ((tabC I.org).val.sub.getD a []).length +
      ((tabC I.org).val.mu.getD a []).length) (fun _ => 3)
    have e2 := sum_range_add I.org.n (fun a => ((tabC I.org).val.sub.getD a []).length)
      (fun a => ((tabC I.org).val.mu.getD a []).length)
    have e3 := sum_range_const I.org.n 3
    rw [subPairs_len_eq]
    show ((List.range I.org.n).map (fun a => ((tabC I.org).val.sub.getD a []).length +
      ((tabC I.org).val.mu.getD a []).length + 3)).sum + I.org.n + 1 = _
    rw [e1, e2, e3]; omega
  have hps : (subPairsC I.org (tabC I.org).val).work = 2 * (subPairs I.org).length + 2 * I.org.n + 1 := by
    simp only [subPairsC, work_mk]
    rw [sum_range_add, sum_range_const, subPairs_len_eq]; omega
  have hgs : (mapC (fun e : GEdge => gsizeC e.gate) sh.edges).work = (pOf I sh).GT + sh.edges.length + 1 := by
    rw [mapC_work_eq]; simp [pOf, paramsC, sumC, gsizeC]
  have hcs : (mapC fsizeC I.constraints).work = (pOf I sh).consT + I.constraints.length + 1 := by
    rw [mapC_work_eq]; simp [pOf, paramsC, sumC, fsizeC]
  have hsubT : (pOf I sh).subT = (subPairs I.org).length := p_subT I sh
  simp only [lengthC, sumC, maxC, work_mk, mapC_val, List.length_map, List.length_range, subPairsC_val]
  rw [htab, hps, hgs, hcs, ← hsubT]
  simp only [pOf, paramsC, lengthC, sumC, maxC, val_mk] at hmu ⊢
  omega

theorem shapeC_work_le (S : Catalogue) (r : Request) (sh : Shape) (h : (shapeC S r).val = some sh) :
    (shapeC S r).work ≤ sh.φ.size * (sh.φ.size + 1) + (S.length + 2) + (sh.ds.length * 2 + 1) + 1 := by
  have hs : shapeOf S r = some sh := h
  obtain ⟨hp, ha, _, hb, hl⟩ := shapeOf_spec hs
  unfold shapeC at h ⊢
  rw [hp, hb] at h ⊢
  simp only [presupAtomsC_val, lookupC_val, ha, hl] at h ⊢
  split at h
  · have h1 := presupAtomsC_work_le sh.φ
    have h2 := lookupC_work_le S sh.name
    have h3 := anyC_work_le (fun i => (⟨!(i == sh.x || i == sh.y), 1⟩ : Costed Bool)) 1 sh.ds (fun _ _ => le_refl _)
    simp only [Nat.reduceAdd] at h3
    omega
  · cases h

/-! ## 13. The end-to-end theorems -/

theorem paramsC_snd (I : Input) (sh : Shape) :
    (paramsC I sh).val.2.1 = (tabC I.org).val ∧ (paramsC I sh).val.2.2.1 = subPairs I.org ∧
      (paramsC I sh).val.2.2.2 = I.cands.toArray := by
  simp [paramsC, subPairsC_val]

theorem preE_nodes (S : Catalogue) (sh : Shape) (p : Params) (b : Nat) : (preE S sh p b).nodes = 9 := rfl

theorem satAdd_exact {a b : Nat} {x y : Nat} (ha : a = min cap x) (hb : b = min cap y)
    (h : satAdd a b < cap) : satAdd a b = x + y := by
  unfold satAdd at *; subst ha hb; omega

theorem choicesT_len (sh : Shape) (ax ay : List (Option Nat)) (c : Nat) (hx : ax.length ≤ c) (hy : ay.length ≤ c) :
    (choicesT sh ax ay).length ≤ c * c := by
  unfold choicesT
  split
  · rw [List.length_map]
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · subst h0; omega
    · exact le_trans hx (Nat.le_mul_of_pos_left c hpos)
  · rw [List.length_flatMap]
    have := sum_map_le_mul (fun rx => (ay.map (fun ry => (rx, ry))).length) c ax (fun _ _ => by simpa using hy)
    calc _ ≤ ax.length * c := this
      _ ≤ c * c := Nat.mul_le_mul_right c hx

/-- **The certified path is correct and within its certificate.**  If the run answers, its
verdict is the request's semantic answer under every completion of the catalogue, the
whole run's counted work is at most the certificate `C`, and `C ≤ B`. -/
theorem runC_answered {S : Catalogue} {I : Input} {r : Request} {B : Nat} {v : Verdict} {pl : DPlan}
    {C : Nat} {tr : Option Trace} (h : (runC S I r B).val = (.answered v pl C, tr)) :
    (∀ σ, ExtendsAt σ S I → v = rSemanticAnswer σ I r) ∧ (runC S I r B).work ≤ C ∧ C ≤ B := by
  cases hs : (shapeC S r).val with
  | none => simp [runC, hs] at h
  | some sh =>
    have hsh : shapeOf S r = some sh := by rw [← shapeC_val]; exact hs
    obtain ⟨ht, hps, hT⟩ := paramsC_snd I sh
    set p := pOf I sh with hp
    set pre := (preE S sh p (prepBound p)).satC with hpre
    by_cases h1 : (decide (cap ≤ B) || decide (B < pre.val)) = true
    · simp [runC, hs, ← hp, ← hpre, h1] at h
    · have hB : B < cap := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1; omega
      have hpreB : pre.val ≤ B := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1; omega
      set rd := rdOf I sh p.CT with hrd
      have hprep : prepC I sh p.CT (paramsC I sh).val.2.1 (paramsC I sh).val.2.2.1 (paramsC I sh).val.2.2.2 =
          prepC I sh p.CT (tabC I.org).val (subPairs I.org) I.cands.toArray := by rw [ht, hps, hT]
      by_cases h2 : classB rd = true
      · set sel := selectC sh rd I.org.n with hsel
        by_cases h3 : B < satAdd pre.val sel.val.cert
        · simp [runC, hs, ← hp, ← hpre, h1, hprep, ← hrd, h2, ← hsel, h3] at h
        · simp only [runC, hs, ← hp, ← hpre, h1, hprep, ← hrd, h2, ← hsel, h3, Bool.false_eq_true,
            ite_false, Bool.not_true, Prod.mk.injEq, RunResult.answered.injEq] at h ⊢
          obtain ⟨⟨hv, hpl, hC⟩, _⟩ := h
          subst hv hpl hC
          have hcls := classB_sound I sh p.CT hsh h2
          have hsolve : solveC sh rd I.org.n sel.val.plan sel.val.mt sel.val.mb =
              solveC sh rd I.org.n sel.val.plan (maskTop (occ I sh) (Uof I sh).length)
                (maskBot (occ I sh) (Uof I sh).length) := by
            cases hpl' : sel.val.plan with
            | valuation => exact solveC_valuation_masks _ _ _ _ _ _ _
            | extremes =>
              obtain ⟨_, e1, e2⟩ := selectC_masks sh rd I.org.n hpl'
              rw [e1, e2, hrd, rd_occ, rd_U]
          have hok : sel.val.plan.OK I sh := by
            cases hpl' : sel.val.plan with
            | valuation => trivial
            | extremes => exact rd_unate I sh p.CT (selectC_ok sh rd I.org.n hpl')
          refine ⟨fun σ hσ => ?_, ?_, by omega⟩
          · rw [hsolve, hrd, solveC_val I sh p.CT]
            exact evalPoss_correct hcls _ hok _ (rd_feas I sh p.CT) σ hσ
          · -- work
            have hcert : sel.val.cert = min cap (solveE sel.val.plan rd.chs.length sh.ds.length rd.U.length
                (routeW I.org.n sh.ℓ rd.regs.length rd.ces.length rd.cgM)).eval := by
              rw [hsel, selectC_cert, NE.satC_val]
            have hpreV : pre.val = min cap (preE S sh p (prepBound p)).eval := NE.satC_val _
            have hC := satAdd_exact hpreV hcert (by omega)
            have w0 := shapeC_work_le S r sh hs
            have w1 : (paramsC I sh).work ≤ preE.paramsBoundOf p := paramsC_work_le I sh
            have w2 : pre.work ≤ 18 := by have := NE.satC_work (preE S sh p (prepBound p)); rw [preE_nodes] at this; omega
            have w3 : (prepC I sh p.CT (tabC I.org).val (subPairs I.org) I.cands.toArray).work ≤ prepBound p :=
              prepC_work_le I sh
            have w4 : (traceC I.org.n rd).work ≤ preE.traceBoundOf p := by
              simp only [traceC, work_mk, preE.traceBoundOf]
              have pn : p.n = I.org.n := rfl
              have a1 : rd.es0.length ≤ p.E := by
                simp only [hrd, rdOf, prepC, edgesOfC_val]; rw [p_E]; exact List.length_filter_le _ _
              have a2 : rd.es1.length ≤ p.E := by rw [rd_es1]; rw [p_E]; exact es1_len I sh
              have a3 : rd.es2.length ≤ p.E := by rw [rd_es2]; rw [p_E]; exact es2_len I sh
              have a4 : rd.U.length ≤ p.E * p.GM := by rw [rd_U]; exact U_len I sh
              have a5 : rd.chs.length ≤ (p.CT + 1) * (p.CT + 1) := by
                simp only [hrd, rdOf, prepC]
                apply choicesT_len
                · rw [p_CT]; exact allowedT_length I _ _ _
                · rw [p_CT]; exact allowedT_length I _ _ _
              omega
            have w5 : sel.work ≤ rd.U.length + 1 + 2 * (rd.U.length * (rd.occ.length + 3) + 1) + 80 + 12 :=
              selectC_work_le sh rd I.org.n
            have a6 : rd.U.length ≤ p.E * p.GM := by rw [rd_U]; exact U_len I sh
            have a7 : rd.occ.length ≤ 2 * (p.E * p.GM) := by rw [rd_occ]; exact occ_len I sh
            have w5' : sel.work ≤ p.E * p.GM + 1 + 2 * (p.E * p.GM * (2 * (p.E * p.GM) + 3) + 1) + 80 + 12 := by
              have : rd.U.length * (rd.occ.length + 3) ≤ p.E * p.GM * (2 * (p.E * p.GM) + 3) := by
                apply Nat.mul_le_mul a6; omega
              omega
            have hcg : ∀ q ∈ rd.ces, q.2.size ≤ rd.cgM := by
              intro q hq
              have e : rd.cgM = (maxC (fun p : GEdge × CGate => p.2.size) rd.ces).val := rfl
              rw [e]; exact le_maxC (fun p : GEdge × CGate => p.2.size) rd.ces q hq
            have w6 := solveC_work_le sh rd I.org.n sel.val.plan sel.val.mt sel.val.mb rd.cgM hcg
            rw [hC]
            simp only [preE, NE.eval]
            rw [solveE_eval]
            omega
      · simp [runC, hs, ← hp, ← hpre, h1, hprep, ← hrd, h2] at h

end Ops


namespace Ops
open Cascade Prep Reduce Costed Inquiry Cascade.FinHigraph

/-- **Every run's work is bounded, refusals included.** Once the request shape is recognized, the
counted work of `runC` is at most the allowance `B`, except for a preflight refusal, whose work is
at most the linear shape-and-parameter pass plus 20. So a refusal after preparation never costs
more than the allowance it reports, and a preflight refusal never runs the reduction. -/
theorem runC_work_le {S : Catalogue} {I : Input} {r : Request} {B : Nat} {sh : Shape}
    (hs : (shapeC S r).val = some sh) :
    (runC S I r B).work ≤ max B ((shapeC S r).work + preE.paramsBoundOf (pOf I sh) + 20) := by
  obtain ⟨ht, hps, hT⟩ := paramsC_snd I sh
  set p := pOf I sh with hp
  set pre := (preE S sh p (prepBound p)).satC with hpre
  have w1 : (paramsC I sh).work ≤ preE.paramsBoundOf p := paramsC_work_le I sh
  have w2 : pre.work ≤ 18 := by
    have := NE.satC_work (preE S sh p (prepBound p)); rw [preE_nodes] at this; omega
  by_cases h1 : (decide (cap ≤ B) || decide (B < pre.val)) = true
  · have e : (runC S I r B).work = (shapeC S r).work + (paramsC I sh).work + pre.work + 2 := by
      simp [runC, hs, ← hp, ← hpre, h1]
    rw [e]; omega
  · have hB : B < cap := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1; omega
    have hpreB : pre.val ≤ B := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1; omega
    have hpreV : pre.val = min cap (preE S sh p (prepBound p)).eval := NE.satC_val _
    have hpreE : pre.val = (preE S sh p (prepBound p)).eval := by rw [hpreV]; omega
    set rd := rdOf I sh p.CT with hrd
    have hprep : prepC I sh p.CT (paramsC I sh).val.2.1 (paramsC I sh).val.2.2.1 (paramsC I sh).val.2.2.2 =
        prepC I sh p.CT (tabC I.org).val (subPairs I.org) I.cands.toArray := by rw [ht, hps, hT]
    have w0 := shapeC_work_le S r sh hs
    have w3 : (prepC I sh p.CT (tabC I.org).val (subPairs I.org) I.cands.toArray).work ≤ prepBound p :=
      prepC_work_le I sh
    have w4 : (traceC I.org.n rd).work ≤ preE.traceBoundOf p := by
      simp only [traceC, work_mk, preE.traceBoundOf]
      have a1 : rd.es0.length ≤ p.E := by
        simp only [hrd, rdOf, prepC, edgesOfC_val]; rw [p_E]; exact List.length_filter_le _ _
      have a2 : rd.es1.length ≤ p.E := by rw [rd_es1]; rw [p_E]; exact es1_len I sh
      have a3 : rd.es2.length ≤ p.E := by rw [rd_es2]; rw [p_E]; exact es2_len I sh
      have a4 : rd.U.length ≤ p.E * p.GM := by rw [rd_U]; exact U_len I sh
      have a5 : rd.chs.length ≤ (p.CT + 1) * (p.CT + 1) := by
        simp only [hrd, rdOf, prepC]
        apply choicesT_len
        · rw [p_CT]; exact allowedT_length I _ _ _
        · rw [p_CT]; exact allowedT_length I _ _ _
      have pn : p.n = I.org.n := rfl
      omega
    have hsum : (preE S sh p (prepBound p)).eval =
        (sh.φ.size * (sh.φ.size + 1) + (S.length + 2) + (sh.ds.length * 2 + 1) + 1) +
        (preE.paramsBoundOf p + (prepBound p +
          ((p.E * p.GM + 1 + 2 * (p.E * p.GM * (2 * (p.E * p.GM) + 3) + 1) + 80 + 12) +
            (40 + preE.traceBoundOf p)))) := by
      simp only [preE, NE.eval]
    by_cases h2 : classB rd = true
    · set sel := selectC sh rd I.org.n with hsel
      have w5 : sel.work ≤ rd.U.length + 1 + 2 * (rd.U.length * (rd.occ.length + 3) + 1) + 80 + 12 :=
        selectC_work_le sh rd I.org.n
      have a6 : rd.U.length ≤ p.E * p.GM := by rw [rd_U]; exact U_len I sh
      have a7 : rd.occ.length ≤ 2 * (p.E * p.GM) := by rw [rd_occ]; exact occ_len I sh
      have w5' : sel.work ≤ p.E * p.GM + 1 + 2 * (p.E * p.GM * (2 * (p.E * p.GM) + 3) + 1) + 80 + 12 := by
        have : rd.U.length * (rd.occ.length + 3) ≤ p.E * p.GM * (2 * (p.E * p.GM) + 3) := by
          apply Nat.mul_le_mul a6; omega
        omega
      by_cases h3 : B < satAdd pre.val sel.val.cert
      · have e : (runC S I r B).work = (shapeC S r).work + (paramsC I sh).work + pre.work +
            (prepC I sh p.CT (tabC I.org).val (subPairs I.org) I.cands.toArray).work +
            (traceC I.org.n rd).work + sel.work + 4 := by
          simp [runC, hs, ← hp, ← hpre, h1, hprep, ← hrd, h2, ← hsel, h3]
        rw [e]; omega
      · cases hv : (runC S I r B).val with
        | mk res tr =>
          cases res with
          | answered v pl C =>
            have := runC_answered hv
            omega
          | outOfClass why =>
            simp [runC, hs, ← hp, ← hpre, h1, hprep, ← hrd, h2, ← hsel, h3] at hv
          | notCertified st C B' =>
            simp [runC, hs, ← hp, ← hpre, h1, hprep, ← hrd, h2, ← hsel, h3] at hv
    · have e : (runC S I r B).work = (shapeC S r).work + (paramsC I sh).work + pre.work +
          (prepC I sh p.CT (tabC I.org).val (subPairs I.org) I.cands.toArray).work +
          (traceC I.org.n rd).work + 3 := by
        simp [runC, hs, ← hp, ← hpre, h1, hprep, ← hrd, h2]
      rw [e]; omega

end Ops


namespace Ops
open Cascade Prep Reduce Costed Inquiry Cascade.FinHigraph

/-- **Word range of an answered run.** Every mask the run builds or tests is below `2^62`: an
answered run has fewer than 62 unsettled variables, or it used the valuation plan on an input with
no endpoint choices (so it tested no mask). The extremes plan is chosen only below 62 variables
(`selectC_masks`); for the valuation plan a larger count saturates the certificate, which then
exceeds every admissible allowance. -/
theorem runC_answered_wordRange {S : Catalogue} {I : Input} {r : Request} {B : Nat} {v : Verdict}
    {pl : DPlan} {C : Nat} {tr : Option Trace} (h : (runC S I r B).val = (.answered v pl C, tr)) :
    ∃ sh, (shapeC S r).val = some sh ∧
      ((Uof I sh).length < 62 ∨ (pl = .valuation ∧ choices I sh = [])) := by
  cases hs : (shapeC S r).val with
  | none => simp [runC, hs] at h
  | some sh =>
    refine ⟨sh, rfl, ?_⟩
    obtain ⟨ht, hps, hT⟩ := paramsC_snd I sh
    set p := pOf I sh with hp
    set pre := (preE S sh p (prepBound p)).satC with hpre
    by_cases h1 : (decide (cap ≤ B) || decide (B < pre.val)) = true
    · simp [runC, hs, ← hp, ← hpre, h1] at h
    · have hB : B < cap := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1; omega
      set rd := rdOf I sh p.CT with hrd
      have hprep : prepC I sh p.CT (paramsC I sh).val.2.1 (paramsC I sh).val.2.2.1 (paramsC I sh).val.2.2.2 =
          prepC I sh p.CT (tabC I.org).val (subPairs I.org) I.cands.toArray := by rw [ht, hps, hT]
      by_cases h2 : classB rd = true
      · set sel := selectC sh rd I.org.n with hsel
        by_cases h3 : B < satAdd pre.val sel.val.cert
        · simp [runC, hs, ← hp, ← hpre, h1, hprep, ← hrd, h2, ← hsel, h3] at h
        · simp only [runC, hs, ← hp, ← hpre, h1, hprep, ← hrd, h2, ← hsel, h3, Bool.false_eq_true,
            ite_false, Bool.not_true, Prod.mk.injEq, RunResult.answered.injEq] at h
          obtain ⟨⟨_, hpl, hC⟩, _⟩ := h
          have hU : rd.U = Uof I sh := rd_U I sh p.CT
          have hch : rd.chs = choices I sh := rd_chs I sh p.CT
          cases hpl' : sel.val.plan with
          | extremes =>
            left
            rw [← hU]; exact (selectC_masks sh rd I.org.n hpl').1
          | valuation =>
            rw [hpl'] at hpl
            by_cases hg : (Uof I sh).length < 62
            · exact Or.inl hg
            · right
              refine ⟨hpl.symm, ?_⟩
              rw [← hch]
              cases hc : rd.chs with
              | nil => rfl
              | cons c cs =>
                exfalso
                have hcert : sel.val.cert = min cap (solveE .valuation rd.chs.length sh.ds.length rd.U.length
                    (routeW I.org.n sh.ℓ rd.regs.length rd.ces.length rd.cgM)).eval := by
                  rw [hsel, selectC_cert, NE.satC_val, ← hsel, hpl']
                rw [solveE_eval] at hcert
                have hpow : cap ≤ 2 ^ rd.U.length := by
                  rw [hU]; unfold cap; exact Nat.pow_le_pow_right (by omega) (by omega)
                have hbig : cap ≤ solveBound .valuation rd.chs.length sh.ds.length rd.U.length
                    (routeW I.org.n sh.ℓ rd.regs.length rd.ces.length rd.cgM) := by
                  simp only [solveBound, testW]
                  rw [hc, List.length_cons]
                  have : 2 ^ rd.U.length ≤ 2 ^ rd.U.length *
                      (routeW I.org.n sh.ℓ rd.regs.length rd.ces.length rd.cgM + 1) :=
                    Nat.le_mul_of_pos_right _ (by omega)
                  have : (cs.length + 1) * (sh.ds.length + 2 + (2 ^ rd.U.length *
                      (routeW I.org.n sh.ℓ rd.regs.length rd.ces.length rd.cgM + 1) + 1) + 1) ≥
                      2 ^ rd.U.length := by
                    calc 2 ^ rd.U.length ≤ sh.ds.length + 2 + (2 ^ rd.U.length *
                          (routeW I.org.n sh.ℓ rd.regs.length rd.ces.length rd.cgM + 1) + 1) + 1 := by omega
                      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
                  omega
                have hcap : sel.val.cert = cap := by rw [hcert]; omega
                have : satAdd pre.val sel.val.cert = cap := by
                  rw [hcap]; unfold satAdd; omega
                omega
      · simp [runC, hs, ← hp, ← hpre, h1, hprep, ← hrd, h2] at h

end Ops
