import Reduce.Context

/-!
# Reduce.Plan — the reduced link representation, its meaning, three constructions and their sizes

A **view** `V : View O` is the reduced object the constructions consume: an edge list
(context-resolved and cone-pruned), the step bound, and explicit lists of candidate source and
target blobs.  `ViewSem` is its meaning — stated over interpretations, the declarative Harel
constituency and `GWalk`, mentioning no formula and no construction.

Three constructions (*plans*) build a formula from a view; each is proved exact for
`ViewSem` in **every** interpretation (`planFml_correct`), and each has a size bound computed
from the view **without building the formula** (`planFml_size_le`):

| plan | applicable | formula | certified size |
|---|---|---|---|
| `frontier` | every edge of the view ungated | ⋁ over source/target pairs joined by a frontier walk | `4·|joined pairs| + 1` (exact) ≤ `4·|src|·|tgt| + 1` |
| `unrolled` | always | the bounded unrolling `Prep.gReach1`, one tree per pair | `unrolledSize V`, the **exact** size, by a row-by-row dynamic program |
| `valuation` | always | ⋁ over truth patterns of the *distinct* gates of the view other than `always`: pattern ∧ frontier plan on the edges active under it | `2^g·(P + 4·|src|·|tgt| + 3) + 1`, `g` distinct non-`always` gates, `P` their pattern size |

The unrolled size grows with out-degree^ℓ; the valuation size grows with 2^(distinct gates) and
not with ℓ or out-degree; the frontier size grows with neither.  `choosePlan` takes the frontier
plan when it applies, otherwise the smaller of the two other certified sizes.  **The bound is
computed before the formula exists**, so a formula whose certified size exceeds the allowance is
never built (`Reduce.Prepare`).  This protects against an oversized *formula* only: the work of
computing the view and the certificate, validation, and grounding are not bounded by it.
-/

namespace Reduce
open Cascade Prep Cascade.FinHigraph

/-- **The reduced link representation** (over the blobs of `O`). -/
structure View (O : Org) where
  es : List GEdge
  ℓ : Nat
  src : List (Fin O.n)
  tgt : List (Fin O.n)

/-- **Meaning of a view** (independent of every construction): `x` refers to `b`, `y` to `c`;
some listed source blob holds `b` and some listed target blob holds `c` (σ*-constituency); and a
walk of `1 … ℓ` edges of the view whose gates all hold in `W` joins them. -/
def ViewSem (O : Org) (V : View O) (W : World) (x y : Nat) : Prop :=
  ∃ b c, W.ref x = some b ∧ W.ref y = some c ∧
    ∃ a ∈ V.src, ∃ z ∈ V.tgt, ConstituentOf O.H O.μ a b ∧ ConstituentOf O.H O.μ z c ∧
      ∃ k, 1 ≤ k ∧ k ≤ V.ℓ ∧ GWalk W O.n V.es k a z

/-- The endpoint test of a pair. -/
def pairTest (n : Nat) (t u : Tm) (p : Fin n × Fin n) : Fml :=
  .and (.constituent p.1.val t) (.constituent p.2.val u)

theorem fsem_pairTest (I : Input) (W : World) (L : List Law) (env : List Nat) (t u : Tm)
    (p : Fin I.org.n × Fin I.org.n) :
    fsem I W L env (pairTest I.org.n t u p) ↔
      (∃ b, W.ref (t.eval env) = some b ∧ ConstituentOf I.org.H I.org.μ p.1 b) ∧
      (∃ c, W.ref (u.eval env) = some c ∧ ConstituentOf I.org.H I.org.μ p.2 c) := by
  rw [pairTest, fsem_and, fsem_constituent_fin, fsem_constituent_fin]

theorem size_foldr_or (l : List Fml) :
    (l.foldr Fml.or .ff).size = (l.map (fun φ => φ.size + 1)).sum + 1 := by
  induction l with
  | nil => simp [Fml.size]
  | cons φ l ih => simp only [List.foldr_cons, Fml.size, ih, List.map_cons, List.sum_cons]; omega

/-! ## Plan 1: frontier (all edges of the view ungated) -/

def frontierPairs (O : Org) (V : View O) : List (Fin O.n × Fin O.n) :=
  V.tgt.flatMap (fun z =>
    let B := back1 O.n V.es z V.ℓ
    (V.src.filter (fun a => decide (a ∈ B))).map (fun a => (a, z)))

def frontierFml (O : Org) (V : View O) (t u : Tm) : Fml :=
  ((frontierPairs O V).map (pairTest O.n t u)).foldr Fml.or .ff

theorem frontierFml_correct (I : Input) (V : View I.org) (hall : allAlways V.es = true)
    (W : World) (L : List Law) (env : List Nat) (t u : Tm) :
    fsem I W L env (frontierFml I.org V t u) ↔ ViewSem I.org V W (t.eval env) (u.eval env) := by
  unfold frontierFml frontierPairs ViewSem
  rw [fsem_orFold]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨z, hz, a, ⟨ha, hB⟩, rfl⟩, hf⟩
    rw [fsem_pairTest] at hf
    obtain ⟨⟨b, hb, hcb⟩, ⟨c, hc, hcc⟩⟩ := hf
    obtain ⟨k, hk1, hk2, hw⟩ := (mem_back1 W hall z V.ℓ a).mp hB
    exact ⟨b, c, hb, hc, a, ha, z, hz, hcb, hcc, k, hk1, hk2, hw⟩
  · rintro ⟨b, c, hb, hc, a, ha, z, hz, hcb, hcc, k, hk1, hk2, hw⟩
    refine ⟨(a, z), ⟨z, hz, a, ⟨ha, (mem_back1 W hall z V.ℓ a).mpr ⟨k, hk1, hk2, hw⟩⟩, rfl⟩, ?_⟩
    rw [fsem_pairTest]
    exact ⟨⟨b, hb, hcb⟩, ⟨c, hc, hcc⟩⟩

theorem frontierPairs_length (O : Org) (V : View O) :
    (frontierPairs O V).length ≤ V.tgt.length * V.src.length := by
  unfold frontierPairs
  refine Prep.length_flatMap_le _ _ _ (fun z _ => ?_)
  simp only [List.length_map]
  exact List.length_filter_le _ _

/-- Frontier plan size: at most `4·|src|·|tgt| + 1`. -/
theorem frontierFml_size (O : Org) (V : View O) (t u : Tm) :
    (frontierFml O V t u).size ≤ 4 * (V.src.length * V.tgt.length) + 1 := by
  unfold frontierFml
  have hs := size_orFold (k := 3) (pairTest O.n t u) (fun p => by simp [pairTest, Fml.size])
    (frontierPairs O V)
  have hl := frontierPairs_length O V
  have : V.tgt.length * V.src.length = V.src.length * V.tgt.length := Nat.mul_comm _ _
  rw [this] at hl
  generalize V.src.length * V.tgt.length = m at hl ⊢
  omega

/-- Frontier plan size, exactly: `4·|pairs| + 1`, where the pairs are the source/target pairs
joined by a conservative walk (computed without building the formula). -/
theorem frontierFml_size_eq (O : Org) (V : View O) (t u : Tm) :
    (frontierFml O V t u).size = 4 * (frontierPairs O V).length + 1 := by
  unfold frontierFml
  rw [size_foldr_or, List.map_map]
  have : ∀ p ∈ frontierPairs O V, ((fun φ : Fml => φ.size + 1) ∘ pairTest O.n t u) p = 4 :=
    fun p _ => by simp [pairTest, Fml.size]
  rw [List.map_congr_left this, Cascade.Frontier.Problem.sum_map_const_nat]
  ring

/-! ## Plan 2: bounded unrolling (any gates) -/

def unrolledPairs (O : Org) (V : View O) : List (Fin O.n × Fin O.n) :=
  V.tgt.flatMap (fun z => V.src.map (fun a => (a, z)))

def unrolledTest (O : Org) (V : View O) (t u : Tm) (p : Fin O.n × Fin O.n) : Fml :=
  .and (pairTest O.n t u p) (gReach1 O.n V.es p.2 V.ℓ p.1)

def unrolledFml (O : Org) (V : View O) (t u : Tm) : Fml :=
  ((unrolledPairs O V).map (unrolledTest O V t u)).foldr Fml.or .ff

theorem unrolledFml_correct (I : Input) (V : View I.org) (W : World) (L : List Law)
    (env : List Nat) (t u : Tm) :
    fsem I W L env (unrolledFml I.org V t u) ↔ ViewSem I.org V W (t.eval env) (u.eval env) := by
  unfold unrolledFml unrolledPairs ViewSem
  rw [fsem_orFold]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨p, ⟨z, hz, a, ha, rfl⟩, hf⟩
    rw [unrolledTest, fsem_and, fsem_pairTest, fsem_gReach1] at hf
    obtain ⟨⟨⟨b, hb, hcb⟩, ⟨c, hc, hcc⟩⟩, k, hk1, hk2, hw⟩ := hf
    exact ⟨b, c, hb, hc, a, ha, z, hz, hcb, hcc, k, hk1, hk2, hw⟩
  · rintro ⟨b, c, hb, hc, a, ha, z, hz, hcb, hcc, k, hk1, hk2, hw⟩
    refine ⟨(a, z), ⟨z, hz, a, ha, rfl⟩, ?_⟩
    rw [unrolledTest, fsem_and, fsem_pairTest, fsem_gReach1]
    exact ⟨⟨⟨b, hb, hcb⟩, ⟨c, hc, hcc⟩⟩, k, hk1, hk2, hw⟩

/-! ### Exact size of the unrolled plan by dynamic programming (no formula is built) -/

/-- Row `k` of the size table: entry `a` is the size of `gReach n es z k a`. -/
def reachRow (n : Nat) (es : List GEdge) (z : Fin n) : Nat → List Nat
  | 0 => List.replicate n 1
  | k + 1 =>
    let R := reachRow n es z k
    (List.finRange n).map (fun a => if a = z then 1 else
      ((stepsFrom n es a).map (fun p => p.1.toFml.size + R.getD p.2.val 0 + 2)).sum + 1)

theorem getD_finRange_map {n : Nat} (f : Fin n → Nat) (a : Fin n) :
    ((List.finRange n).map f).getD a.val 0 = f a := by
  simp [List.getD_eq_getElem?_getD]

theorem reachRow_eq (n : Nat) (es : List GEdge) (z : Fin n) :
    ∀ (k : Nat) (a : Fin n), (reachRow n es z k).getD a.val 0 = (gReach n es z k a).size
  | 0, a => by
    simp only [reachRow, gReach]
    rw [show (List.replicate n 1).getD a.val 0 = 1 by simp [List.getD_eq_getElem?_getD, a.isLt]]
    by_cases h : a = z <;> simp [h, Fml.size]
  | k + 1, a => by
    simp only [reachRow]
    rw [getD_finRange_map]
    simp only [gReach]
    by_cases h : a = z
    · simp [h, Fml.size]
    · rw [if_neg h, if_neg h, size_foldr_or, List.map_map]
      congr 1
      congr 1
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply, Fml.size, reachRow_eq n es z k p.2]

/-- Exact size of `gReach1 n es z ℓ a` from row `ℓ - 1` of the size table (`reach1Size_eq`). -/
def reach1Size (n : Nat) (es : List GEdge) (R : List Nat) (ℓ : Nat) (a : Fin n) : Nat :=
  match ℓ with
  | 0 => 1
  | _ + 1 => ((stepsFrom n es a).map (fun p => p.1.toFml.size + R.getD p.2.val 0 + 2)).sum + 1

theorem reach1Size_eq (n : Nat) (es : List GEdge) (z : Fin n) (ℓ : Nat) (a : Fin n) :
    reach1Size n es (reachRow n es z (ℓ - 1)) ℓ a = (gReach1 n es z ℓ a).size := by
  cases ℓ with
  | zero => simp [reach1Size, gReach1, Fml.size]
  | succ k =>
    simp only [reach1Size, gReach1, Nat.add_sub_cancel]
    rw [size_foldr_or, List.map_map]
    congr 1
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, Fml.size, reachRow_eq n es z k p.2]

/-- **Exact size of the unrolled plan**, computed row by row: for each target, `ℓ` rows of
`n` entries, each summing over the edges of the view out of one blob. -/
def unrolledSize (O : Org) (V : View O) : Nat :=
  (V.tgt.map (fun z =>
    let R := reachRow O.n V.es z (V.ℓ - 1)
    (V.src.map (fun a => reach1Size O.n V.es R V.ℓ a + 5)).sum)).sum + 1

theorem sum_flatMap_map {α β : Type} (f : α → List β) (g : β → Nat) :
    ∀ l : List α, ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum
  | [] => by simp
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      sum_flatMap_map f g l]

/-- **The unrolled plan's size is exactly `unrolledSize`.** -/
theorem unrolledFml_size (O : Org) (V : View O) (t u : Tm) :
    (unrolledFml O V t u).size = unrolledSize O V := by
  unfold unrolledFml unrolledSize unrolledPairs
  rw [size_foldr_or, List.map_map, sum_flatMap_map]
  congr 1
  congr 1
  apply List.map_congr_left
  intro z _
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply, unrolledTest, pairTest, Fml.size, reach1Size_eq]
  omega

/-! ## Plan 3: one frontier per truth pattern of the distinct gates of the view -/

/-- The distinct gates of the edges, **excluding `always`** (an ungated edge is active under every
pattern; counting it as a gate would double the plan for nothing). -/
def gatesOf (es : List GEdge) : List Gate := ((es.map GEdge.gate).filter (fun g => !g.isAlways)).dedup

/-- The value a pattern assigns to gate `g`: `true` for `always`; otherwise the first matching
entry, `false` if absent. -/
def gateVal (gs : List Gate) (v : List Bool) (g : Gate) : Bool :=
  if g.isAlways then true else ((gs.zip v).find? (fun p => p.1 == g)).elim false Prod.snd

theorem holds_of_isAlways {g : Gate} (h : g.isAlways = true) (W : World) : g.Holds W := by
  cases g <;> simp_all [Gate.isAlways, Gate.Holds]

/-- An edge with its gate removed. -/
def strip (e : GEdge) : GEdge := ⟨e.src, e.dst, .always⟩

/-- The view whose edges are those active under pattern `v`, ungated. -/
def activeView (O : Org) (V : View O) (gs : List Gate) (v : List Bool) : View O :=
  { V with es := (V.es.filter (fun e => gateVal gs v e.gate)).map strip }

theorem allAlways_active (O : Org) (V : View O) (gs : List Gate) (v : List Bool) :
    allAlways (activeView O V gs v).es = true := by
  simp [allAlways, activeView, strip, Gate.isAlways]

def valuationFml (O : Org) (V : View O) (t u : Tm) : Fml :=
  let gs := gatesOf V.es
  ((patterns gs.length).map (fun v =>
    Fml.and (patternFml (gs.map Gate.toFml) v) (frontierFml O (activeView O V gs v) t u))).foldr
    Fml.or .ff

theorem find?_zip_mem {gs : List Gate} {v : List Bool} {g : Gate} {p : Gate × Bool}
    (h : (gs.zip v).find? (fun p => p.1 == g) = some p) : p ∈ gs.zip v ∧ p.1 = g := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [beq_iff_eq] at h2
  exact ⟨h1, h2⟩

theorem gateVal_true {gs : List Gate} {v : List Bool} {g : Gate} (h : gateVal gs v g = true)
    (hna : g.isAlways = false) : (g, true) ∈ gs.zip v := by
  unfold gateVal at h
  rw [hna] at h
  simp only [Bool.false_eq_true, ite_false] at h
  cases hf : (gs.zip v).find? (fun p => p.1 == g) with
  | none => rw [hf] at h; simp at h
  | some p =>
    rw [hf] at h
    simp only [Option.elim_some] at h
    obtain ⟨hm, he⟩ := find?_zip_mem hf
    have : p = (g, true) := Prod.ext he h
    rw [← this]; exact hm

theorem zip_map_map {α β γ : Type} (f : α → β) (h : α → γ) :
    ∀ l : List α, (l.map f).zip (l.map h) = l.map (fun x => (f x, h x))
  | [] => rfl
  | x :: l => by simp only [List.map_cons, List.zip_cons_cons, zip_map_map f h l]

open Classical in
theorem gateVal_of_holds (W : World) {gs : List Gate} {g : Gate} (hg : g ∈ gs) (hh : g.Holds W) :
    gateVal gs (gs.map (fun g => decide (g.Holds W))) g = true := by
  unfold gateVal
  split
  · rfl
  have hz : gs.zip (gs.map (fun g => decide (g.Holds W))) =
      gs.map (fun g => (g, decide (g.Holds W))) := by
    have := zip_map_map id (fun g => decide (g.Holds W)) gs
    simpa using this
  rw [hz]
  cases hf : (gs.map (fun g => (g, decide (g.Holds W)))).find? (fun p => p.1 == g) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp : ((g, decide (g.Holds W)).1 == g) = true)
      (hf _ (List.mem_map.mpr ⟨g, hg, rfl⟩))
  | some p =>
    simp only [Option.elim_some]
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h1
    simp only at h2
    subst h2
    simpa using hh

theorem gwalk_active_of {I : Input} {W : World} {L : List Law} {env : List Nat} {V : View I.org}
    {gs : List Gate} {v : List Bool}
    (hpat : ∀ p ∈ (gs.map Gate.toFml).zip v, (fsem I W L env p.1 ↔ p.2 = true))
    {k : Nat} {a z : Fin I.org.n} (h : GWalk W I.org.n (activeView I.org V gs v).es k a z) :
    GWalk W I.org.n V.es k a z := by
  induction h with
  | nil a => exact GWalk.nil a
  | cons e' he' hs hd _ _ ih =>
    simp only [activeView, List.mem_map, List.mem_filter] at he'
    obtain ⟨e, ⟨he, hv⟩, rfl⟩ := he'
    cases ha : e.gate.isAlways with
    | true => exact GWalk.cons e he hs hd (holds_of_isAlways ha W) ih
    | false =>
      have hz := gateVal_true hv ha
      have hz' : (e.gate.toFml, true) ∈ (gs.map Gate.toFml).zip v := by
        rw [List.zip_map_left]
        exact List.mem_map.mpr ⟨(e.gate, true), hz, rfl⟩
      have hg : fsem I W L env e.gate.toFml := (hpat _ hz').mpr rfl
      rw [Gate.fsem_toFml] at hg
      exact GWalk.cons e he hs hd hg ih

open Classical in
theorem gwalk_active_to {I : Input} {W : World} {V : View I.org} {k : Nat} {a z : Fin I.org.n}
    (h : GWalk W I.org.n V.es k a z) :
    GWalk W I.org.n (activeView I.org V (gatesOf V.es)
      ((gatesOf V.es).map (fun g => decide (g.Holds W)))).es k a z := by
  induction h with
  | nil a => exact GWalk.nil a
  | cons e he hs hd hg _ ih =>
    have hv : gateVal (gatesOf V.es) ((gatesOf V.es).map (fun g => decide (g.Holds W))) e.gate =
        true := by
      cases ha : e.gate.isAlways with
      | true => simp [gateVal, ha]
      | false =>
        have hgm : e.gate ∈ gatesOf V.es := by
          simp only [gatesOf, List.mem_dedup, List.mem_filter, List.mem_map, ha, Bool.not_false,
            and_true]
          exact ⟨e, he, rfl⟩
        exact gateVal_of_holds W hgm hg
    refine GWalk.cons (strip e) ?_ hs hd (by simp [strip, Gate.Holds]) ih
    simp only [activeView, List.mem_map, List.mem_filter]
    exact ⟨e, ⟨he, hv⟩, rfl⟩

open Classical in
theorem valuationFml_correct (I : Input) (V : View I.org) (W : World) (L : List Law)
    (env : List Nat) (t u : Tm) :
    fsem I W L env (valuationFml I.org V t u) ↔ ViewSem I.org V W (t.eval env) (u.eval env) := by
  unfold valuationFml
  simp only
  rw [fsem_orFold]
  constructor
  · rintro ⟨v, _, hf⟩
    rw [fsem_and, fsem_patternFml, frontierFml_correct I _ (allAlways_active _ _ _ _)] at hf
    obtain ⟨hpat, ⟨b, c, hb, hc, a, ha, z, hz, hcb, hcc, k, hk1, hk2, hw⟩⟩ := hf
    exact ⟨b, c, hb, hc, a, ha, z, hz, hcb, hcc, k, hk1, hk2, gwalk_active_of hpat hw⟩
  · rintro ⟨b, c, hb, hc, a, ha, z, hz, hcb, hcc, k, hk1, hk2, hw⟩
    refine ⟨(gatesOf V.es).map (fun g => decide (g.Holds W)), ?_, ?_⟩
    · exact (mem_patterns _ _).mpr (by simp)
    · rw [fsem_and, fsem_patternFml, frontierFml_correct I _ (allAlways_active _ _ _ _)]
      refine ⟨?_, ⟨b, c, hb, hc, a, ha, z, hz, hcb, hcc, k, hk1, hk2, gwalk_active_to hw⟩⟩
      intro p hp
      rw [zip_map_map] at hp
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hp
      simp only [Gate.fsem_toFml, decide_eq_true_eq]

/-! ### Certified size of the valuation plan -/

/-- Size bound of a pattern formula over the distinct gates. -/
def patternBound (gs : List Gate) : Nat := (gs.map (fun g => g.toFml.size + 2)).sum + 1

theorem lit_size (p : Fml × Bool) : (lit p).size ≤ p.1.size + 1 := by
  unfold lit; split <;> simp [Fml.size]

theorem size_foldr_and (l : List Fml) :
    (l.foldr Fml.and .tt).size = (l.map (fun φ => φ.size + 1)).sum + 1 := by
  induction l with
  | nil => simp [Fml.size]
  | cons φ l ih => simp only [List.foldr_cons, Fml.size, ih, List.map_cons, List.sum_cons]; omega

theorem zip_lit_sum : ∀ (gs : List Gate) (v : List Bool),
    (((gs.map Gate.toFml).zip v).map ((fun φ : Fml => φ.size + 1) ∘ lit)).sum ≤
      (gs.map (fun g => g.toFml.size + 2)).sum
  | [], v => by simp
  | g :: gs, [] => by simp
  | g :: gs, b :: v => by
    have h1 := lit_size (g.toFml, b)
    have h2 := zip_lit_sum gs v
    simp only at h1
    simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, Function.comp_apply]
    omega

theorem patternFml_size (gs : List Gate) (v : List Bool) :
    (patternFml (gs.map Gate.toFml) v).size ≤ patternBound gs := by
  unfold patternFml patternBound
  rw [size_foldr_and, List.map_map]
  have := zip_lit_sum gs v
  omega

/-- **Certified size of the valuation plan**: `2^g·(P + 4·|src|·|tgt| + 3) + 1`. -/
def valBound (O : Org) (V : View O) : Nat :=
  2 ^ (gatesOf V.es).length *
    (patternBound (gatesOf V.es) + 4 * (V.src.length * V.tgt.length) + 3) + 1

theorem valuationFml_size (O : Org) (V : View O) (t u : Tm) :
    (valuationFml O V t u).size ≤ valBound O V := by
  unfold valuationFml valBound
  simp only
  have hs := size_orFold
    (k := patternBound (gatesOf V.es) + 4 * (V.src.length * V.tgt.length) + 2)
    (fun v => Fml.and (patternFml ((gatesOf V.es).map Gate.toFml) v)
      (frontierFml O (activeView O V (gatesOf V.es) v) t u))
    (fun v => by
      have h1 := patternFml_size (gatesOf V.es) v
      have h2 : (frontierFml O (activeView O V (gatesOf V.es) v) t u).size ≤
          4 * (V.src.length * V.tgt.length) + 1 := frontierFml_size O _ t u
      simp only [Fml.size]
      omega)
    (patterns (gatesOf V.es).length)
  rw [length_patterns] at hs
  have : (patternBound (gatesOf V.es) + 4 * (V.src.length * V.tgt.length) + 2 + 1) *
      2 ^ (gatesOf V.es).length = 2 ^ (gatesOf V.es).length *
      (patternBound (gatesOf V.es) + 4 * (V.src.length * V.tgt.length) + 3) := by ring
  rw [this] at hs
  exact hs

/-! ## Plans, selection, exactness and certified sizes -/

inductive Plan where
  | frontier
  | unrolled
  | valuation
  deriving Repr, DecidableEq, Inhabited

def planFml (O : Org) (V : View O) (t u : Tm) : Plan → Fml
  | .frontier => frontierFml O V t u
  | .unrolled => unrolledFml O V t u
  | .valuation => valuationFml O V t u

/-- A plan's precondition (only the frontier plan has one). -/
def planOK {O : Org} (V : View O) : Plan → Bool
  | .frontier => allAlways V.es
  | _ => true

/-- A plan's certified size, computed from the view without building the formula. -/
def planBound (O : Org) (V : View O) : Plan → Nat
  | .frontier => 4 * (frontierPairs O V).length + 1
  | .unrolled => unrolledSize O V
  | .valuation => valBound O V

/-- **Plan selection by certified size.** The frontier plan when it applies (its exact size
`4·|joined pairs|+1` is never larger than the unrolled plan's on the same view, whose every pair
costs at least 5 nodes); otherwise the smaller of the unrolled (exact) and valuation bounds. -/
def choosePlan (O : Org) (V : View O) : Plan :=
  if allAlways V.es then .frontier
  else if unrolledSize O V ≤ valBound O V then .unrolled else .valuation

theorem choosePlan_ok (O : Org) (V : View O) : planOK V (choosePlan O V) = true := by
  unfold choosePlan
  split
  · simpa [planOK]
  · split <;> rfl

theorem planFml_correct (I : Input) (V : View I.org) (p : Plan) (hp : planOK V p = true)
    (W : World) (L : List Law) (env : List Nat) (t u : Tm) :
    fsem I W L env (planFml I.org V t u p) ↔ ViewSem I.org V W (t.eval env) (u.eval env) := by
  cases p with
  | frontier => exact frontierFml_correct I V hp W L env t u
  | unrolled => exact unrolledFml_correct I V W L env t u
  | valuation => exact valuationFml_correct I V W L env t u

theorem planFml_size_le (O : Org) (V : View O) (t u : Tm) :
    ∀ p : Plan, (planFml O V t u p).size ≤ planBound O V p
  | .frontier => le_of_eq (frontierFml_size_eq O V t u)
  | .unrolled => le_of_eq (unrolledFml_size O V t u)
  | .valuation => valuationFml_size O V t u

end Reduce
