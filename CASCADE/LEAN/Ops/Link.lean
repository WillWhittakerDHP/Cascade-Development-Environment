import Reduce
import Ops.Bitmap

/-!
# Ops.Link — counted implementations of the `Reduce` operations, proved equal to them

* `coneBMC` computes **exactly `Reduce.cone`** (`coneBMC_eq`), with bitmaps instead of
  list membership scans: `O(ℓ·(n + |E|))` counted steps instead of `O(ℓ·n²·|E|)`.
* `tabC` reads the organization's `sub`/`μ` functions once per blob (the declared input
  representation) into arrays.
* `rankC` / `rankOKC` is a polynomial acyclicity certificate (`n` relaxation rounds); the core `acyclicCheck` is defined by recomputing heights along containment paths, which is exponential on shared-descendant hierarchies; the compiled code runs its one-pass form `Cascade.FinHigraph.acyclicFast` instead (`Cascade.FinHigraph.acyclicCheck_eq_fast`).
* `regC` is the candidate endpoint region of one bearer, computed by backward containment
  reachability with sharing.  `regC_get` characterizes it by the declarative
  `FinHigraph.ConstituentOf` under the rank certificate alone (no `acyclicCheck`).
-/

namespace Ops
open Cascade Prep Reduce Costed Cascade.FinHigraph

/-- Conservative activity: every edge is active (charged 1). -/
def onTrue {α : Type} : α → Costed Bool := fun _ => ⟨true, 1⟩

/-! ## Conservative walks as walks of the induced step relation -/

theorem uwalk_cwalk {n : Nat} {es : List GEdge} {k : Nat} {a z : Fin n} (h : UWalk n es k a z) :
    CWalk (StepRel n GEdge.src GEdge.dst onTrue es) k a.val z.val := by
  induction h with
  | nil a => exact CWalk.nil _
  | @cons k a m z e he hs hd _ ih => exact CWalk.cons ⟨m.isLt, e, he, rfl, hs, hd⟩ ih

theorem cwalk_uwalk {n : Nat} {es : List GEdge} {k a b : Nat}
    (h : CWalk (StepRel n GEdge.src GEdge.dst onTrue es) k a b) :
    ∀ ha : a < n, ∃ hb : b < n, UWalk n es k ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | nil a => intro ha; exact ⟨ha, UWalk.nil _⟩
  | @cons k a m b hr _ ih =>
    intro ha
    obtain ⟨hm, e, he, _, hs, hd⟩ := hr
    obtain ⟨hb, hw⟩ := ih hm
    exact ⟨hb, UWalk.cons e he hs hd hw⟩

theorem uwalk_cwalk_rev {n : Nat} {es : List GEdge} {k : Nat} {a z : Fin n}
    (h : UWalk n es k a z) : CWalk (StepRel n GEdge.dst GEdge.src onTrue es) k z.val a.val := by
  induction h with
  | nil a => exact CWalk.nil _
  | @cons k a m z e he hs hd _ ih => exact CWalk.snoc ⟨a.isLt, e, he, rfl, hd, hs⟩ ih

theorem cwalk_rev_uwalk {n : Nat} {es : List GEdge} {k t a : Nat}
    (h : CWalk (StepRel n GEdge.dst GEdge.src onTrue es) k t a) :
    ∀ ht : t < n, ∃ ha : a < n, UWalk n es k ⟨a, ha⟩ ⟨t, ht⟩ := by
  induction h with
  | nil a => intro ha; exact ⟨ha, UWalk.nil _⟩
  | @cons k t m a hr _ ih =>
    intro ht
    obtain ⟨hm, e, he, _, hd, hs⟩ := hr
    obtain ⟨ha, hw⟩ := ih hm
    exact ⟨ha, UWalk.snoc he hd hw hs⟩

/-! ## The cone with bitmaps -/

/-- Bitmap of a blob list (charged `n + 1 + |l|`). -/
def bOfListC (n : Nat) (l : List (Fin n)) : Costed BM :=
  ⟨l.foldl (fun acc a => acc.setIfInBounds a.val true) (Array.replicate n false), n + 1 + l.length + 1⟩

theorem foldl_set_get {n : Nat} (j : Nat) :
    ∀ (l : List (Fin n)) (acc : BM),
      bget (l.foldl (fun acc a => acc.setIfInBounds a.val true) acc) j = true ↔
        bget acc j = true ∨ (j < acc.size ∧ ∃ a ∈ l, a.val = j)
  | [], acc => by simp
  | a :: l, acc => by
    simp only [List.foldl_cons]
    rw [foldl_set_get j l, Array.size_setIfInBounds, bget_set]
    constructor
    · rintro ((⟨rfl, h⟩ | h) | ⟨h, b, hb, rfl⟩)
      · exact Or.inr ⟨h, a, by simp, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, b, by simp [hb], rfl⟩
    · rintro (h | ⟨h, b, hb, rfl⟩)
      · exact Or.inl (Or.inr h)
      · simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact Or.inl (Or.inl ⟨rfl, h⟩)
        · exact Or.inr ⟨h, b, hb, rfl⟩

theorem foldl_set_size {n : Nat} :
    ∀ (l : List (Fin n)) (acc : BM),
      (l.foldl (fun acc a => acc.setIfInBounds a.val true) acc).size = acc.size
  | [], acc => rfl
  | a :: l, acc => by simp only [List.foldl_cons]; rw [foldl_set_size l]; simp

theorem bOfListC_get (n : Nat) (l : List (Fin n)) (j : Nat) :
    bget (bOfListC n l).val j = true ↔ ∃ a ∈ l, a.val = j := by
  simp only [bOfListC, val_mk]
  rw [foldl_set_get, bget_replicate, Array.size_replicate]
  constructor
  · rintro (h | ⟨_, h⟩)
    · cases h
    · exact h
  · rintro ⟨a, ha, rfl⟩; exact Or.inr ⟨a.isLt, a, ha, rfl⟩

theorem bOfListC_size (n : Nat) (l : List (Fin n)) : (bOfListC n l).val.size = n := by
  simp [bOfListC, foldl_set_size]

/-- Forward conservative closure within `k` steps. -/
def fwdBM (n : Nat) (es : List GEdge) (k : Nat) (S : BM) : Costed BM :=
  closureC n GEdge.src GEdge.dst onTrue es k S

/-- Backward conservative closure within `k` steps. -/
def backBM (n : Nat) (es : List GEdge) (k : Nat) (T : BM) : Costed BM :=
  closureC n GEdge.dst GEdge.src onTrue es k T

theorem fwdBM_agree {n : Nat} (es : List GEdge) (k : Nat) (Sl : List (Fin n)) (S : BM)
    (hsz : S.size = n) (hS : ∀ s, bget S s = true ↔ ∃ a ∈ Sl, a.val = s) (a : Fin n) :
    bget (fwdBM n es k S).val a.val = true ↔ a ∈ fwdSet n es Sl k := by
  unfold fwdBM
  rw [closureC_get n _ _ _ es k S hsz, mem_fwdSet]
  constructor
  · rintro ⟨i, hi, s, hs, hw⟩
    obtain ⟨s', hs', rfl⟩ := (hS s).mp hs
    obtain ⟨_, hw'⟩ := cwalk_uwalk hw s'.isLt
    exact ⟨s', hs', i, hi, hw'⟩
  · rintro ⟨s, hs, i, hi, hw⟩
    exact ⟨i, hi, s.val, (hS s.val).mpr ⟨s, hs, rfl⟩, uwalk_cwalk hw⟩

theorem backBM_agree {n : Nat} (es : List GEdge) (k : Nat) (Tl : List (Fin n)) (T : BM)
    (hsz : T.size = n) (hT : ∀ s, bget T s = true ↔ ∃ a ∈ Tl, a.val = s) (a : Fin n) :
    bget (backBM n es k T).val a.val = true ↔ a ∈ backSet n es Tl k := by
  unfold backBM
  rw [closureC_get n _ _ _ es k T hsz, mem_backSet]
  constructor
  · rintro ⟨i, hi, t, ht, hw⟩
    obtain ⟨t', ht', rfl⟩ := (hT t).mp ht
    obtain ⟨_, hw'⟩ := cwalk_rev_uwalk hw t'.isLt
    exact ⟨t', ht', i, hi, hw'⟩
  · rintro ⟨z, hz, i, hi, hw⟩
    exact ⟨i, hi, z.val, (hT z.val).mpr ⟨z, hz, rfl⟩, uwalk_cwalk_rev hw⟩

theorem closureC_size {α : Type} (n : Nat) (src dst : α → Nat) (on : α → Costed Bool)
    (es : List α) (k : Nat) (S : BM) : (closureC n src dst on es k S).val.size = n := by
  simp [closureC, bOrC_size]

/-- **The cone, computed with bitmaps.** -/
def coneBMC (n : Nat) (es : List GEdge) (S T : BM) (ℓ : Nat) : Costed (List GEdge) :=
  let F := fwdBM n es (ℓ - 1) S
  let B := backBM n es (ℓ - 1) T
  let r := filterC (fun e => ⟨bget F.val e.src && bget B.val e.dst, 2⟩) es
  ⟨r.val, F.work + B.work + r.work⟩

theorem any_fin_eq_bget {n : Nat} (L : List (Fin n)) (X : BM) (hsz : X.size = n)
    (hX : ∀ a : Fin n, bget X a.val = true ↔ a ∈ L) (j : Nat) :
    L.any (fun m => j == m.val) = bget X j := by
  by_cases hj : j < n
  · have := hX ⟨j, hj⟩
    cases hb : bget X j
    · simp only [List.any_eq_false, beq_iff_eq]
      intro m hm hmj
      subst hmj
      rw [hb] at this
      exact absurd (this.mpr hm) (by simp)
    · simp only [List.any_eq_true, beq_iff_eq]
      rw [hb] at this
      exact ⟨⟨j, hj⟩, this.mp rfl, rfl⟩
  · have hb : bget X j = false := by
      cases h : bget X j
      · rfl
      · have := bget_lt h; omega
    rw [hb]
    simp only [List.any_eq_false, beq_iff_eq]
    intro m _ hm; subst hm; exact hj m.isLt

/-- **The bitmap cone is exactly `Reduce.cone`.** -/
theorem coneBMC_eq {n : Nat} (es : List GEdge) (Sl Tl : List (Fin n)) (S T : BM) (ℓ : Nat)
    (hSs : S.size = n) (hTs : T.size = n)
    (hS : ∀ s, bget S s = true ↔ ∃ a ∈ Sl, a.val = s)
    (hT : ∀ s, bget T s = true ↔ ∃ a ∈ Tl, a.val = s) :
    (coneBMC n es S T ℓ).val = cone n es Sl Tl ℓ := by
  simp only [coneBMC, val_mk, filterC_val, cone, inCone]
  apply List.filter_congr
  intro e _
  simp only [inCone]
  rw [any_fin_eq_bget (fwdSet n es Sl (ℓ - 1)) (fwdBM n es (ℓ - 1) S).val
      (closureC_size _ _ _ _ _ _ _) (fwdBM_agree es (ℓ - 1) Sl S hSs hS) e.src,
    any_fin_eq_bget (backSet n es Tl (ℓ - 1)) (backBM n es (ℓ - 1) T).val
      (closureC_size _ _ _ _ _ _ _) (backBM_agree es (ℓ - 1) Tl T hTs hT) e.dst]

theorem coneBMC_work_le (n : Nat) (es : List GEdge) (S T : BM) (ℓ : Nat) :
    (coneBMC n es S T ℓ).work ≤
      2 * (2 * n + 3 + (ℓ - 1) * (2 * n + 4 + es.length * 4)) + (es.length * 3 + 1) := by
  simp only [coneBMC, work_mk]
  have h1 := closureC_work_le n GEdge.src GEdge.dst onTrue es 1 (fun _ _ => le_refl _) (ℓ - 1) S
  have h2 := closureC_work_le n GEdge.dst GEdge.src onTrue es 1 (fun _ _ => le_refl _) (ℓ - 1) T
  have h3 := filterC_work_le (fun e : GEdge => (⟨bget (fwdBM n es (ℓ - 1) S).val e.src &&
    bget (backBM n es (ℓ - 1) T).val e.dst, 2⟩ : Costed Bool)) 2 es (fun _ _ => le_refl _)
  simp only [fwdBM, backBM] at h3 ⊢
  simp only [Nat.reduceAdd] at h1 h2
  omega

/-! ## The organization, tabulated -/

/-- The declared input representation of an organization: per blob, its children, whether it
is atomic, and its bearers. -/
structure Tab where
  sub : Array (List Nat)
  atomic : Array Bool
  mu : Array (List Nat)

/-- Read `sub` and `μ` once per blob (charged by the lengths read). -/
def tabC (O : Org) : Costed Tab :=
  let t : Tab := ⟨Array.ofFn (fun a => (O.H.sub a).map Fin.val),
    Array.ofFn (fun a => (O.H.sub a).isEmpty), Array.ofFn O.μ⟩
  ⟨t, ((List.range O.n).map (fun a => (t.sub.getD a []).length + (t.mu.getD a []).length + 3)).sum +
    O.n + 1⟩

theorem tab_sub (O : Org) (a : Fin O.n) : (tabC O).val.sub.getD a.val [] = (O.H.sub a).map Fin.val := by
  simp [tabC, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, a.isLt]

theorem tab_atomic (O : Org) (a : Fin O.n) : (tabC O).val.atomic.getD a.val false = (O.H.sub a).isEmpty := by
  simp [tabC, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, a.isLt]

theorem tab_mu (O : Org) (a : Fin O.n) : (tabC O).val.mu.getD a.val [] = O.μ a := by
  simp [tabC, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, a.isLt]

/-- The containment pairs `(parent, child)`. -/
def subPairs (O : Org) : List (Nat × Nat) :=
  (List.finRange O.n).flatMap (fun a => (O.H.sub a).map (fun y => (a.val, y.val)))

theorem mem_subPairs (O : Org) (p : Nat × Nat) :
    p ∈ subPairs O ↔ ∃ a y : Fin O.n, y ∈ O.H.sub a ∧ p = (a.val, y.val) := by
  simp only [subPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨a, y, hy, rfl⟩; exact ⟨a, y, hy, rfl⟩
  · rintro ⟨a, y, hy, rfl⟩; exact ⟨a, y, hy, rfl⟩

/-- `subPairs` from the table: charged per pair and per blob for the scan, plus the materialized
`0 … n-1` (n) and the copy of the pairs made by `flatMap` (one per pair). -/
def subPairsC (O : Org) (t : Tab) : Costed (List (Nat × Nat)) :=
  ⟨(List.range O.n).flatMap (fun a => (t.sub.getD a []).map (fun y => (a, y))),
   ((List.range O.n).map (fun a => (t.sub.getD a []).length + 1)).sum + 1 + O.n +
     ((List.range O.n).map (fun a => (t.sub.getD a []).length)).sum⟩

theorem range_flatMap_fin {β : Type} (n : Nat) (f : Nat → List β) :
    (List.range n).flatMap f = (List.finRange n).flatMap (fun a => f a.val) := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

theorem subPairsC_val (O : Org) : (subPairsC O (tabC O).val).val = subPairs O := by
  simp only [subPairsC, val_mk, subPairs]
  rw [range_flatMap_fin]
  congr 1; funext a
  rw [tab_sub, List.map_map]; rfl

/-! ## A polynomial acyclicity (rank) certificate -/

/-- One relaxation round over the containment pairs (charged 3 per pair, plus allocation). -/
def rankRoundC (n : Nat) (ps : List (Nat × Nat)) (h : Array Nat) : Costed (Array Nat) :=
  let r := foldlC (fun (acc : Array Nat) (p : Nat × Nat) =>
    (⟨acc.setIfInBounds p.1 (max (acc.getD p.1 0) (min n (h.getD p.2 0 + 1))), 3⟩ : Costed (Array Nat)))
    (Array.replicate n 0) ps
  ⟨r.val, n + 1 + r.work⟩

/-- Heights after `n` rounds. -/
def rankC (n : Nat) (ps : List (Nat × Nat)) : Costed (Array Nat) :=
  let r := iterC (rankRoundC n ps) n (Array.replicate n 0)
  ⟨r.val, n + 1 + r.work⟩

/-- The certificate check: every child has a smaller height, every height is at most `n`. -/
def rankOKC (n : Nat) (ps : List (Nat × Nat)) (h : Array Nat) : Costed Bool :=
  let c1 := anyC (fun p : Nat × Nat => ⟨!(decide (h.getD p.2 0 < h.getD p.1 0)), 3⟩) ps
  let c2 := anyNatC (fun a => ⟨!(decide (h.getD a 0 ≤ n)), 2⟩) n
  ⟨!c1.val && !c2.val, c1.work + c2.work + 1⟩

theorem rankRoundC_work_le (n : Nat) (ps : List (Nat × Nat)) (h : Array Nat) :
    (rankRoundC n ps h).work ≤ n + 1 + (ps.length * 4 + 1) := by
  simp only [rankRoundC, work_mk]
  have := foldlC_work_le (fun (acc : Array Nat) (p : Nat × Nat) =>
    (⟨acc.setIfInBounds p.1 (max (acc.getD p.1 0) (min n (h.getD p.2 0 + 1))), 3⟩ :
      Costed (Array Nat))) 3 (fun _ _ => le_refl _) (Array.replicate n 0) ps
  omega

theorem rankC_work_le (n : Nat) (ps : List (Nat × Nat)) :
    (rankC n ps).work ≤ n + 1 + (n * (n + 3 + ps.length * 4) + 1) := by
  simp only [rankC, work_mk]
  have := iterC_work_le (rankRoundC n ps) (n + 1 + (ps.length * 4 + 1))
    (rankRoundC_work_le n ps) n (Array.replicate n 0)
  have e : n + 1 + (ps.length * 4 + 1) + 1 = n + 3 + ps.length * 4 := by omega
  rw [e] at this
  omega

theorem rankOKC_work_le (n : Nat) (ps : List (Nat × Nat)) (h : Array Nat) :
    (rankOKC n ps h).work ≤ ps.length * 4 + 1 + (n * 3 + 1) + 1 := by
  simp only [rankOKC, work_mk]
  have h1 := anyC_work_le (fun p : Nat × Nat => (⟨!(decide (h.getD p.2 0 < h.getD p.1 0)), 3⟩ :
    Costed Bool)) 3 ps (fun _ _ => le_refl _)
  have h2 := anyNatC_work_le (fun a => (⟨!(decide (h.getD a 0 ≤ n)), 2⟩ : Costed Bool)) 2
    (fun _ => le_refl _) n
  omega

theorem rankOKC_sound {n : Nat} {ps : List (Nat × Nat)} {h : Array Nat}
    (hc : (rankOKC n ps h).val = true) :
    (∀ p ∈ ps, h.getD p.2 0 < h.getD p.1 0) ∧ (∀ a, a < n → h.getD a 0 ≤ n) := by
  simp only [rankOKC, val_mk, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨h1, h2⟩ := hc
  rw [anyC_val, List.any_eq_false] at h1
  refine ⟨fun p hp => ?_, fun a ha => ?_⟩
  · have := h1 p hp; simpa using this
  · cases e : (anyNatC (fun a => (⟨!(decide (h.getD a 0 ≤ n)), 2⟩ : Costed Bool)) n).val
    · have := (anyNatC_val (fun a => (⟨!(decide (h.getD a 0 ≤ n)), 2⟩ : Costed Bool)) n)
      rw [e] at this
      by_contra hne
      exact absurd (this.mpr ⟨a, ha, by
        simp only [val_mk, Bool.not_eq_true', decide_eq_false_iff_not]; exact hne⟩) (by simp)
    · rw [e] at h2; cases h2

/-- The containment step relation (parent → child) from the pairs. -/
abbrev subRel (O : Org) := StepRel O.n (Prod.fst : Nat × Nat → Nat) Prod.snd onTrue (subPairs O)

theorem subRel_iff (O : Org) (x y : Nat) :
    subRel O x y ↔ ∃ a b : Fin O.n, b ∈ O.H.sub a ∧ a.val = x ∧ b.val = y := by
  simp only [StepRel, onTrue, val_mk, true_and]
  constructor
  · rintro ⟨_, p, hp, rfl, rfl⟩
    obtain ⟨a, b, hb, rfl⟩ := (mem_subPairs O p).mp hp
    exact ⟨a, b, hb, rfl, rfl⟩
  · rintro ⟨a, b, hb, rfl, rfl⟩
    exact ⟨b.isLt, (a.val, b.val), (mem_subPairs O _).mpr ⟨a, b, hb, rfl⟩, rfl, rfl⟩

/-- **Under the rank certificate**, a containment path has length at most its source's height. -/
theorem subStar_cwalk (O : Org) {h : Array Nat}
    (hr : ∀ p ∈ subPairs O, h.getD p.2 0 < h.getD p.1 0) :
    ∀ x y : Fin O.n, SubStar O.H x y → ∃ i, i ≤ h.getD x.val 0 ∧ CWalk (subRel O) i x.val y.val := by
  intro x y hxy
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, Nat.zero_le _, CWalk.nil _⟩
  | @head x' m hxm _ ih =>
    obtain ⟨i, hi, hw⟩ := ih
    have hlt := hr (x'.val, m.val) ((mem_subPairs O _).mpr ⟨x', m, hxm, rfl⟩)
    exact ⟨i + 1, by simp only at hlt; omega,
      CWalk.cons ((subRel_iff O _ _).mpr ⟨x', m, hxm, rfl, rfl⟩) hw⟩

theorem cwalk_subStar (O : Org) : ∀ {i a b : Nat}, CWalk (subRel O) i a b →
    ∀ (ha : a < O.n) (hb : b < O.n), SubStar O.H ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro i a b h
  induction h with
  | nil a => intro _ _; exact Relation.ReflTransGen.refl
  | @cons k a m b hr _ ih =>
    intro ha hb
    obtain ⟨a', m', hm', ha', hm''⟩ := (subRel_iff O _ _).mp hr
    subst ha' hm''
    exact Relation.ReflTransGen.head hm' (ih m'.isLt hb)

/-! ## The candidate region of one bearer, with sharing -/

/-- Allowed as an endpoint, from the table. -/
def allowsTab (t : Tab) : Descent → Nat → Bool
  | .all, _ => true
  | .atomic, a => t.atomic.getD a false

theorem allowsTab_iff (O : Org) (dm : Descent) (a : Fin O.n) :
    allowsTab (tabC O).val dm a.val = true ↔ dm.Allows O a := by
  cases dm with
  | all => simp [allowsTab, Descent.Allows]
  | atomic => simp only [allowsTab, Descent.Allows]; rw [tab_atomic]; simp

/-- Seed blobs: atomic blobs whose bearers include `b`. -/
def seedsC (n : Nat) (t : Tab) (b : Nat) : Costed BM :=
  bOfC n (fun y => ⟨t.atomic.getD y false && (t.mu.getD y []).contains b, (t.mu.getD y []).length + 2⟩)

/-- **The region of bearer `b`**: allowed blobs from which some seed is reachable by containment
(computed upward from the seeds, `n` rounds, with sharing). -/
def regC (n : Nat) (t : Tab) (ps : List (Nat × Nat)) (dm : Descent) (b : Nat) : Costed BM :=
  let sd := seedsC n t b
  let cl := closureC n Prod.snd Prod.fst onTrue ps n sd.val
  let r := bOfC n (fun a => ⟨allowsTab t dm a && bget cl.val a, 2⟩)
  ⟨r.val, sd.work + cl.work + r.work⟩

theorem regC_size (n : Nat) (t : Tab) (ps : List (Nat × Nat)) (dm : Descent) (b : Nat) :
    (regC n t ps dm b).val.size = n := by simp [regC, bOfC]

/-- **Exactness of the region** under the rank certificate. -/
theorem regC_get (O : Org) {h : Array Nat}
    (hr : ∀ p ∈ subPairs O, h.getD p.2 0 < h.getD p.1 0) (hn : ∀ a, a < O.n → h.getD a 0 ≤ O.n)
    (dm : Descent) (b : Nat) (j : Nat) :
    bget (regC O.n (tabC O).val (subPairs O) dm b).val j = true ↔
      ∃ hj : j < O.n, dm.Allows O ⟨j, hj⟩ ∧ ConstituentOf O.H O.μ ⟨j, hj⟩ b := by
  simp only [regC, val_mk]
  rw [bOfC_get]
  simp only [val_mk, Bool.and_eq_true]
  rw [closureC_get _ _ _ _ _ _ _ (by simp [seedsC, bOfC])]
  constructor
  · rintro ⟨hj, ha, i, _, s, hs, hw⟩
    rw [seedsC, bOfC_get] at hs
    obtain ⟨hsn, hs⟩ := hs
    simp only [val_mk, Bool.and_eq_true, List.contains_iff_mem] at hs
    refine ⟨hj, (allowsTab_iff O dm ⟨j, hj⟩).mp ha, ⟨s, hsn⟩, ?_, ?_, ?_⟩
    · have hw' := CWalk.rev hw
      have hw'' : CWalk (subRel O) i j s := by
        refine CWalk.mono (fun x y hxy => ?_) hw'
        obtain ⟨_, p, hp, _, h2, h1⟩ := hxy
        obtain ⟨a', y', hy', rfl⟩ := (mem_subPairs O p).mp hp
        exact (subRel_iff O _ _).mpr ⟨a', y', hy', h1, h2⟩
      exact cwalk_subStar O hw'' hj hsn
    · have := hs.1; rw [tab_atomic O ⟨s, hsn⟩] at this; simpa using this
    · have := hs.2; rw [tab_mu O ⟨s, hsn⟩] at this; exact this
  · rintro ⟨hj, ha, s, hsub, hat, hb⟩
    refine ⟨hj, (allowsTab_iff O dm ⟨j, hj⟩).mpr ha, ?_⟩
    obtain ⟨i, hi, hw⟩ := subStar_cwalk O hr ⟨j, hj⟩ s hsub
    have hw' : CWalk (StepRel O.n Prod.snd Prod.fst onTrue (subPairs O)) i s.val j := by
      have := CWalk.rev hw
      refine CWalk.mono (fun x y hxy => ?_) this
      obtain ⟨a', y', hy', h1, h2⟩ := (subRel_iff O _ _).mp hxy
      exact ⟨h1 ▸ a'.isLt, (a'.val, y'.val), (mem_subPairs O _).mpr ⟨a', y', hy', rfl⟩, rfl, h2, h1⟩
    refine ⟨i, le_trans hi (hn j hj), s.val, ?_, hw'⟩
    rw [seedsC, bOfC_get]
    refine ⟨s.isLt, ?_⟩
    simp only [val_mk, Bool.and_eq_true, List.contains_iff_mem]
    rw [tab_atomic O s, tab_mu O s]
    exact ⟨by simpa using hat, hb⟩

theorem seedsC_work_le (n : Nat) (t : Tab) (b : Nat) (M : Nat) (hM : ∀ y, (t.mu.getD y []).length ≤ M) :
    (seedsC n t b).work ≤ n * (M + 2) + n + 1 :=
  bOfC_work_le n (M + 2) _ (fun y => by simp only [work_mk]; have := hM y; omega)

theorem regC_work_le (n : Nat) (t : Tab) (ps : List (Nat × Nat)) (dm : Descent) (b : Nat) (M : Nat)
    (hM : ∀ y, (t.mu.getD y []).length ≤ M) :
    (regC n t ps dm b).work ≤
      (n * (M + 2) + n + 1) + (2 * n + 3 + n * (2 * n + 4 + ps.length * 4)) + (n * 2 + n + 1) := by
  simp only [regC, work_mk]
  have h1 := seedsC_work_le n t b M hM
  have h2 := closureC_work_le n Prod.snd Prod.fst onTrue ps 1 (fun _ _ => le_refl _) n (seedsC n t b).val
  have h3 := bOfC_work_le n 2 (fun a => (⟨allowsTab t dm a && bget (closureC n Prod.snd Prod.fst
    onTrue ps n (seedsC n t b).val).val a, 2⟩ : Costed Bool)) (fun _ => le_refl _)
  simp only [Nat.reduceAdd] at h2
  omega

end Ops
