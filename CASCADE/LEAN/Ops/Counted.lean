import Ops.Direct

/-!
# Ops.Counted — counted versions of the preparation and reduction steps

Each function here is the code the certified path runs. Its value is proved equal to the uncounted
function (of the core, `Prep`, `Reduce`, `Ops.Class` or `Ops.Direct`) that it implements, and its
counted work is bounded. List scans go through the counted combinators of `Ops.Costed`, and formula
or gate traversals are counted recursions (one step per visited node). Where a stage is written as
`⟨value, charge⟩` — a *primitive* — the charge is an annotation stating which loop it covers; these
annotations are the trusted base of the work model, checked by inspection, not derived from an
instrumented semantics.
-/

namespace Ops
open Cascade Prep Reduce Costed Inquiry Cascade.FinHigraph

theorem shapeC_val (S : Catalogue) (r : Request) : (shapeC S r).val = shapeOf S r := rfl

/-! ## Literal premises -/

def litConjC : Fml → Costed Bool
  | .tt => ⟨true, 1⟩
  | .and p q => let a := litConjC p; let b := litConjC q; ⟨a.val && b.val, a.work + b.work + 1⟩
  | .attrIs _ t _ => match t with
    | .d _ => ⟨true, 1⟩
    | .v _ => ⟨false, 1⟩
  | .not p => match p with
    | .attrIs _ t _ => match t with
      | .d _ => ⟨true, 2⟩
      | .v _ => ⟨false, 2⟩
    | _ => ⟨false, 2⟩
  | _ => ⟨false, 1⟩

theorem litConjC_val : ∀ c : Fml, (litConjC c).val = litConj c := by
  intro c
  induction c with
  | and p q ihp ihq => simp only [litConjC, litConj, ihp, ihq]
  | attrIs a t v => cases t <;> rfl
  | not p _ =>
    cases p
    all_goals try rfl
    case attrIs n t v _ => cases t <;> rfl
  | _ => rfl

theorem litConjC_work_le : ∀ c : Fml, (litConjC c).work ≤ 2 * c.size := by
  intro c
  induction c with
  | and p q ihp ihq => simp only [litConjC, work_mk, Fml.size]; omega
  | attrIs a t v => cases t <;> simp [litConjC, Fml.size]
  | not p _ =>
    cases p
    all_goals try (simp [litConjC, Fml.size]; done)
    case attrIs n t v _ => cases t <;> simp [litConjC, Fml.size]
  | _ => simp only [litConjC, Fml.size]; omega

def litsOfFmlC : Fml → Costed (List Lit)
  | .and p q =>
    let a := litsOfFmlC p
    let b := litsOfFmlC q
    ⟨a.val ++ b.val, a.work + b.work + a.val.length + 1⟩
  | .attrIs a t v => ⟨litOfAtom true (.attrIs a t v), 1⟩
  | .not p => ⟨litOfAtom false p, 2⟩
  | _ => ⟨[], 1⟩

theorem litOfAtom_length (pos : Bool) (φ : Fml) : (litOfAtom pos φ).length ≤ 1 := by
  unfold litOfAtom; split
  · split <;> simp
  · simp

theorem litsOfFml_length : ∀ c : Fml, (litsOfFml c).length ≤ c.size := by
  intro c
  induction c with
  | and p q ihp ihq => simp only [litsOfFml, List.length_append, Fml.size]; omega
  | attrIs a t v => have := litOfAtom_length true (.attrIs a t v); simp only [litsOfFml, Fml.size]; omega
  | not p _ => have := litOfAtom_length false p; simp only [litsOfFml, Fml.size]; omega
  | _ => simp [litsOfFml, Fml.size]

theorem litsOfFmlC_val : ∀ c : Fml, (litsOfFmlC c).val = litsOfFml c := by
  intro c
  induction c with
  | and p q ihp ihq => simp only [litsOfFmlC, litsOfFml, ihp, ihq]
  | _ => rfl

theorem litsOfFmlC_work_le : ∀ c : Fml, (litsOfFmlC c).work ≤ c.size * (c.size + 2) := by
  intro c
  induction c with
  | and p q ihp ihq =>
    simp only [litsOfFmlC, work_mk, Fml.size]
    have := litsOfFml_length p
    rw [litsOfFmlC_val]
    have e : (p.size + q.size + 1) * (p.size + q.size + 1 + 2) =
        p.size * (p.size + 2) + q.size * (q.size + 2) + (2 * p.size * q.size + 2 * p.size +
          2 * q.size + 3) := by ring
    rw [e]; omega
  | not p _ => simp only [litsOfFmlC, work_mk, Fml.size]; have := Nat.zero_le (p.size * (p.size + 3)); nlinarith
  | _ => simp only [litsOfFmlC, Fml.size]; apply Nat.succ_le_of_lt; positivity

def policyOfC (I : Input) (src : Nat) : Costed Policy :=
  let r := findC (fun p => p.1 == src) I.policy
  ⟨(r.val.map Prod.snd).getD .record, r.work + 1⟩

theorem policyOfC_val (I : Input) (src : Nat) : (policyOfC I src).val = I.policyOf src := by
  simp [policyOfC, Input.policyOf]

def litsOfReportC (I : Input) (r : Report) : Costed (List Lit) :=
  let p := policyOfC I r.source
  ⟨match p.val with
    | .strict => [⟨r.attr, r.desc, r.claim, true⟩]
    | .ifDenotes => [⟨r.attr, r.desc, !r.claim, false⟩]
    | .record => [],
   p.work + 1⟩

theorem litsOfReportC_val (I : Input) (r : Report) : (litsOfReportC I r).val = litsOfReport I r := by
  simp only [litsOfReportC, policyOfC_val, litsOfReport]
  cases I.policyOf r.source <;> rfl

/-- Counted extraction of the admitted literals (constraints, then reports). -/
def knownC (I : Input) : Costed (List Lit) :=
  let a := mapC litsOfFmlC I.constraints
  let b := mapC (litsOfReportC I) I.reports
  -- two flattens, and the copy of the first made by `++`
  ⟨a.val.flatten ++ b.val.flatten, a.work + b.work + (a.val.map List.length).sum +
    (b.val.map List.length).sum + 2 + (a.val.map List.length).sum⟩

theorem knownC_val (I : Input) : (knownC I).val = known I := by
  simp only [knownC, val_mk, mapC_val, known, List.flatMap]
  congr 1
  · congr 1; apply List.map_congr_left; intro c _; exact litsOfFmlC_val c
  · congr 1; apply List.map_congr_left; intro r _; exact litsOfReportC_val I r

/-! ## Tabulated candidates and fixed bearers -/

def candOfT (I : Input) (T : Array (List (Option Nat))) (d : Nat) : List (Option Nat) :=
  if d < I.nDesc then T.getD d [] else [none]

theorem candOfT_eq (I : Input) (d : Nat) : candOfT I I.cands.toArray d = I.candOf d := by
  simp [candOfT, Input.candOf, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

def fbT (I : Input) (T : Array (List (Option Nat))) (d : Nat) : Option Nat := fixedOf (candOfT I T d)

theorem fbT_eq (I : Input) (d : Nat) : fbT I I.cands.toArray d = fb I d := by
  simp [fbT, fb, candOfT_eq]

/-! ## Admitted edges from the table -/

def edgeOKTab (n : Nat) (t : Tab) : Descent → GEdge → Bool
  | .all, _ => true
  | .atomic, e => decide (e.src < n) && decide (e.dst < n) && t.atomic.getD e.src false &&
      t.atomic.getD e.dst false

theorem edgeOKTab_eq (O : Org) (dm : Descent) (e : GEdge) :
    edgeOKTab O.n (tabC O).val dm e = dm.edgeOK O e := by
  cases dm with
  | all => rfl
  | atomic =>
    simp only [edgeOKTab, Descent.edgeOK]
    by_cases hs : e.src < O.n
    · by_cases hd : e.dst < O.n
      · have h1 : toFin? O.n e.src = some ⟨e.src, hs⟩ := by simp [toFin?, hs]
        have h2 : toFin? O.n e.dst = some ⟨e.dst, hd⟩ := by simp [toFin?, hd]
        rw [h1, h2]
        simp only [hs, hd, decide_true, Bool.true_and]
        rw [tab_atomic O ⟨e.src, hs⟩, tab_atomic O ⟨e.dst, hd⟩]
      · have h2 : toFin? O.n e.dst = none := by simp [toFin?, hd]
        rw [h2]
        simp [hd]
        try (split <;> rfl)
    · have h1 : toFin? O.n e.src = none := by simp [toFin?, hs]
      rw [h1]
      simp [hs]

def edgesOfC (n : Nat) (t : Tab) (dm : Descent) (edges : List GEdge) : Costed (List GEdge) :=
  filterC (fun e => ⟨edgeOKTab n t dm e, 4⟩) edges

theorem edgesOfC_val (O : Org) (dm : Descent) (edges : List GEdge) :
    (edgesOfC O.n (tabC O).val dm edges).val = dm.edgesOf O edges := by
  simp only [edgesOfC, filterC_val, Descent.edgesOf]
  apply List.filter_congr; intro e _; exact edgeOKTab_eq O dm e

theorem edgesOfC_work_le (n : Nat) (t : Tab) (dm : Descent) (edges : List GEdge) :
    (edgesOfC n t dm edges).work ≤ edges.length * 5 + 1 :=
  filterC_work_le _ 4 edges (fun _ _ => le_refl _)

/-! ## Context settlement, counted -/

def litValC (K : List Lit) (a d : Nat) (v : Bool) : Costed (Option Bool) :=
  let p := anyC (fun l => ⟨l.pos && l.a == a && l.d == d && l.v == v, 4⟩) K
  if p.val then ⟨some true, p.work + 1⟩
  else
    let q := anyC (fun l => ⟨(!l.pos && l.a == a && l.d == d && l.v == v) ||
      (l.pos && l.a == a && l.d == d && l.v == !v), 8⟩) K
    ⟨if q.val then some false else none, p.work + q.work + 1⟩

theorem litValC_val (K : List Lit) (a d : Nat) (v : Bool) : (litValC K a d v).val = litVal K a d v := by
  unfold litValC litVal
  simp only [anyC_val]
  split
  · rename_i h; simp [h]
  · rename_i h; simp_all

theorem litValC_work_le (K : List Lit) (a d : Nat) (v : Bool) :
    (litValC K a d v).work ≤ K.length * 14 + 3 := by
  unfold litValC
  have h1 := anyC_work_le (fun l : Lit => (⟨l.pos && l.a == a && l.d == d && l.v == v, 4⟩ : Costed Bool))
    4 K (fun _ _ => le_refl _)
  have h2 := anyC_work_le (fun l : Lit => (⟨(!l.pos && l.a == a && l.d == d && l.v == v) ||
      (l.pos && l.a == a && l.d == d && l.v == !v), 8⟩ : Costed Bool)) 8 K (fun _ _ => le_refl _)
  simp only [Nat.reduceAdd] at h1 h2
  dsimp only
  split <;> simp only [work_mk] <;> omega

def gEval3C (K : List Lit) : Gate → Costed (Option Bool)
  | .always => ⟨some true, 1⟩
  | .attr a d v => let r := litValC K a d v; ⟨r.val, r.work + 1⟩
  | .not g => let r := gEval3C K g; ⟨r.val.map (!·), r.work + 1⟩
  | .and g h => let r := gEval3C K g; let s := gEval3C K h; ⟨and3 r.val s.val, r.work + s.work + 1⟩
  | .or g h => let r := gEval3C K g; let s := gEval3C K h; ⟨or3 r.val s.val, r.work + s.work + 1⟩

theorem gEval3C_val (K : List Lit) : ∀ g : Gate, (gEval3C K g).val = gEval3 K g
  | .always => rfl
  | .attr a d v => by simp [gEval3C, gEval3, litValC_val]
  | .not g => by simp [gEval3C, gEval3, gEval3C_val K g]
  | .and g h => by simp [gEval3C, gEval3, gEval3C_val K g, gEval3C_val K h]
  | .or g h => by simp [gEval3C, gEval3, gEval3C_val K g, gEval3C_val K h]

theorem gEval3C_work_le (K : List Lit) : ∀ g : Gate, (gEval3C K g).work ≤ g.gsize * (K.length * 14 + 4)
  | .always => by simp [gEval3C, Gate.gsize]
  | .attr a d v => by
    simp only [gEval3C, work_mk, Gate.gsize]; have := litValC_work_le K a d v; omega
  | .not g => by
    simp only [gEval3C, work_mk, Gate.gsize]; have := gEval3C_work_le K g; rw [Nat.succ_mul]; omega
  | .and g h => by
    simp only [gEval3C, work_mk, Gate.gsize]
    have := gEval3C_work_le K g; have := gEval3C_work_le K h
    rw [Nat.succ_mul, Nat.add_mul]; omega
  | .or g h => by
    simp only [gEval3C, work_mk, Gate.gsize]
    have := gEval3C_work_le K g; have := gEval3C_work_le K h
    rw [Nat.succ_mul, Nat.add_mul]; omega

def ctxEdgeC (K : List Lit) (e : GEdge) : Costed (Option GEdge) :=
  let r := gEval3C K e.gate
  ⟨match r.val with
    | some false => none
    | some true => some ⟨e.src, e.dst, .always⟩
    | none => some e,
   r.work + 1⟩

def ctxEdgesC (K : List Lit) (es : List GEdge) : Costed (List GEdge) :=
  let r := mapC (ctxEdgeC K) es
  ⟨r.val.filterMap id, r.work + r.val.length + 1⟩

theorem ctxEdgesC_val (K : List Lit) (es : List GEdge) : (ctxEdgesC K es).val = ctxEdges K es := by
  simp only [ctxEdgesC, val_mk, mapC_val, ctxEdges, List.filterMap_map]
  congr 1; funext e
  simp only [Function.comp_apply, id_eq, ctxEdgeC, gEval3C_val, ctxEdge]
  cases gEval3 K e.gate with
  | none => rfl
  | some b => cases b <;> rfl

theorem ctxEdgesC_work_le (K : List Lit) (es : List GEdge) (GM : Nat)
    (hG : ∀ e ∈ es, e.gate.gsize ≤ GM) :
    (ctxEdgesC K es).work ≤ es.length * (GM * (K.length * 14 + 4) + 3) + es.length + 2 := by
  simp only [ctxEdgesC, work_mk, mapC_val, List.length_map]
  have := mapC_work_le (ctxEdgeC K) (GM * (K.length * 14 + 4) + 1) es (fun e he => by
    simp only [ctxEdgeC, work_mk]
    have h1 := gEval3C_work_le K e.gate
    have h2 := Nat.mul_le_mul_right (K.length * 14 + 4) (hG e he)
    omega)
  rw [show GM * (K.length * 14 + 4) + 1 + 1 = GM * (K.length * 14 + 4) + 2 by omega] at this
  have h3 : es.length * (GM * (K.length * 14 + 4) + 2) ≤ es.length * (GM * (K.length * 14 + 4) + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem _root_.Prep.Gate.gsize_pos (g : Gate) : 1 ≤ g.gsize := by
  cases g <;> simp [Gate.gsize] <;> omega

theorem ctxEdges_length_le (K : List Lit) (es : List GEdge) : (ctxEdges K es).length ≤ es.length :=
  List.length_filterMap_le _ _

theorem ctxEdges_gsize (K : List Lit) (es : List GEdge) (GM : Nat) (hG : ∀ e ∈ es, e.gate.gsize ≤ GM) :
    ∀ e ∈ ctxEdges K es, e.gate.gsize ≤ GM := by
  intro e he
  obtain ⟨e0, he0, hc⟩ := List.mem_filterMap.mp he
  unfold ctxEdge at hc
  split at hc
  · cases hc
  · cases hc; simp only [Gate.gsize]; have := hG e0 he0; have := Gate.gsize_pos e0.gate; omega
  · cases hc; exact hG _ he0

end Ops
