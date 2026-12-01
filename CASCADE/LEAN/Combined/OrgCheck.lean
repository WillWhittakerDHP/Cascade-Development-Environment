import Mathlib.Algebra.BigOperators.Ring.List
import Ops.Certified
import Combined.Admission
import Combined.Counted
import Combined.CostP

/-!
# Combined.OrgCheck — the organization conjuncts of input validity, counted

The organization part `Org.wellFormed` of `Input.checkWF` is `acyclicCheck && disjointSource &&
atomic disjointness`.  As *defined*, both `acyclicCheck` (`rankF`) and `disjointSource`
(`desc = descF n`) unroll the containment DAG without sharing, so evaluating the definition can take
time exponential in the depth of a DAG with shared subblobs.  This module computes the **same
Boolean** over the tabulated organization (`orgOKC`, `orgOKC_val`), for the counted admission
check `Combined.Public.wfC`:

* **acyclicity** — an organization in index order (every child after its parent, or every child
  before it, `orderedC`) is cycle-free (`acyclic_of_ordered`); otherwise height rounds
  (`rankRoundC`) run until two consecutive rounds agree (`heightsUntilC`): a fixpoint is a rank
  certificate, and no fixpoint within `n + 1` rounds means a σ-cycle (`heightsUntil_isSome`).  The
  rounds are bounded by the height plus one (`heightsUntilC_work_le`, `heightOf`), not by `n`;
* **orthogonal disjointness** — only when some blob has children with two labels (`unpartedC`):
  descendant bitmaps, one build per non-atomic blob from its children's bitmaps (an atomic child
  costs `O(1)`), in one pass for an organization in index order (`passC`, `pass_ok`) or level by
  level from the validated heights (`descLevelsC`, `descLevels_ok`); then, per blob with two
  labels, an owner table claimed and verified child by child (`disjOwnC`, `disjOwn_eq`), one pass
  over each child's bitmap;
* **atomic disjointness** — the pairs (bearer, atomic blob) sorted by bearer (`msortC`) have no two
  adjacent cells with one bearer and two blobs (`atomSortC`, `atomSort_eq`).

No precomputed height, order or label is trusted before it is checked: the order is tested, the
heights are a computed fixpoint, the labels are read from the organization.

**Counts.**  Every loop is written in the primitive model P of `Combined.CostP` (list steps, loop
steps, array reads and writes, word operations, allocation), extended by an index loop and a list
fold that carry a state (`loopP`, `foldP`) and a write of any cell type (`setP`).  Each `*_work_le`
is a theorem about the derived count.  The inputs are the tables, not the closures: children,
atomic flags and member lists from `Ops.tabC`, component labels from `compTabC`; reading the
closures into those two tables is the only annotated charge (input reading, I1).  The stage counts
are combined in `acycDisjC_work_le` and, with the declaration conjuncts, in
`Combined.Public.wfC_work_le_height`.
-/

set_option linter.unusedSimpArgs false

namespace Combined.Public
open Cascade Prep Reduce Ops Costed Inquiry Cascade.FinHigraph Combined Combined.CostP

section OrgTables

/-- Total number of tabulated children. -/
def subTOf (n : Nat) (t : Tab) : Nat := ((List.range n).map (fun a => (t.sub.getD a []).length)).sum

theorem subTOf_eq (n : Nat) (t : Tab) :
    subTOf n t = ((List.range n).map (fun a => (t.sub[a]?.getD []).length)).sum := by
  simp only [subTOf, Array.getD_eq_getD_getElem?]

/-- One round of the height recurrence `rankF` on the tabulated children. -/
def rankRound (n : Nat) (t : Tab) (prev : Array Nat) : Array Nat :=
  Array.ofFn (n := n) (fun x => (t.sub.getD x.val []).foldr (fun y m => max m (prev.getD y 0 + 1)) 0)

/-- Model P, one blob: a read of its children; per child a list step, a read of the child's
height from the preceding round (`prev`), `+ 1` and `max`; the end of the list. -/
def rankCell (t : Tab) (prev : Array Nat) (x : Nat) : Costed Nat :=
  rdP t.sub x [] >>= fun ch =>
    foldrP (fun y m => rdP prev y 0 >>= fun hy => opP (hy + 1) >>= fun h1 => opP (max m h1)) 0 ch

/-- One round in model P (derived count; allocation `n + 1` plus the cells). -/
def rankRoundC (n : Nat) (t : Tab) (prev : Array Nat) : Costed (Array Nat) :=
  ofFnP n (rankCell t prev)

theorem rankRoundC_val (n : Nat) (t : Tab) (prev : Array Nat) :
    (rankRoundC n t prev).val = rankRound n t prev := by
  simp only [rankRoundC, rankCell, rankRound, ofFnP_val, val_bind, rdP_val, foldrP_val, opP_val,
    Array.getD_eq_getD_getElem?]

theorem rankCell_work_le (t : Tab) (prev : Array Nat) (x : Nat) :
    (rankCell t prev x).work ≤ 4 * (t.sub[x]?.getD []).length + 2 := by
  simp only [rankCell, work_bind, rdP_work, rdP_val]
  have := foldrP_work_le (fun y m => rdP prev y 0 >>= fun hy => opP (hy + 1) >>= fun h1 => opP (max m h1)) 0 3
    (fun a s => by simp) (t.sub[x]?.getD [])
  omega

theorem rankRoundC_work_le (n : Nat) (t : Tab) (prev : Array Nat) :
    (rankRoundC n t prev).work ≤ 3 * n + 1 + 4 * subTOf n t := by
  rw [rankRoundC, ofFnP_work]
  have h1 := sum_range_mono n (fun i => (rankCell t prev i).work)
    (fun i => 4 * (t.sub[i]?.getD []).length + 2) (fun i _ => rankCell_work_le t prev i)
  rw [sum_range_affine] at h1
  rw [subTOf_eq]
  omega

theorem getD_ofFn_nat {n : Nat} (f : Fin n → Nat) (x : Fin n) : (Array.ofFn f).getD x.val 0 = f x := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, x.isLt]

theorem rankRound_get (O : Org) (prev : Array Nat) (j : Nat)
    (hp : ∀ y : Fin O.n, prev.getD y.val 0 = O.H.rankF j y) (x : Fin O.n) :
    (rankRound O.n (tabC O).val prev).getD x.val 0 = O.H.rankF (j + 1) x := by
  unfold rankRound
  rw [getD_ofFn_nat, tab_sub, List.foldr_map]
  simp only [FinHigraph.rankF]
  congr 1
  funext y m
  rw [hp y]

/-- **Input reading (I1)** of the component labels: per blob, its children paired with their
labels, read once per containment pair.  The charge is an annotation of input reading (like
`Ops.tabC`): allocation `n + 1`; per blob a read of its children and an end step; per child a
cell and a label read.  (The clause `disjointSource` calls the closures `H.sub` and `H.comp`; the
counted check reads this table.) -/
def compTabC (O : Org) (t : Tab) : Costed (Array (List (Nat × Nat))) :=
  ⟨Array.ofFn (fun x : Fin O.n => (O.H.sub x).map (fun y => (y.val, O.H.comp x y))),
   3 * O.n + 1 + 2 * subTOf O.n t⟩

theorem compTab_get (O : Org) (t : Tab) (x : Fin O.n) :
    (compTabC O t).val[x.val]?.getD [] = (O.H.sub x).map (fun y => (y.val, O.H.comp x y)) := by
  simp [compTabC, Array.getElem?_ofFn, x.isLt]

theorem compTab_len (O : Org) (t : Tab) (i : Nat) :
    ((compTabC O t).val[i]?.getD []).length = ((tabC O).val.sub[i]?.getD []).length := by
  by_cases hi : i < O.n
  · have h1 := compTab_get O t ⟨i, hi⟩
    have h2 := tab_sub O ⟨i, hi⟩
    rw [Array.getD_eq_getD_getElem?] at h2
    simp only at h1 h2
    rw [h1, h2, List.length_map, List.length_map]
  · simp [compTabC, tabC, Array.getElem?_ofFn, hi]

theorem range_all_fin (n : Nat) (f : Nat → Bool) :
    (List.range n).all f = (List.finRange n).all (fun x => f x.val) := by
  rw [← List.map_coe_finRange_eq_range, List.all_map]
  rfl

/-- Total length of a label table over the first `n` blobs. -/
def ctT (n : Nat) (ct : Array (List (Nat × Nat))) : Nat := ((List.range n).map (fun a => (ct[a]?.getD []).length)).sum

theorem ctT_compTab (O : Org) (t : Tab) : ctT O.n (compTabC O t).val = subTOf O.n (tabC O).val := by
  rw [ctT, subTOf_eq]
  congr 1
  apply List.map_congr_left
  intro i _
  exact compTab_len O t i

/-- The atomic-disjointness conjunct of `Org.wellFormed`, restated literally (value reference). -/
def atomB (O : Org) : Bool :=
  (List.finRange O.n).all (fun x => (List.finRange O.n).all (fun y =>
    x == y || !(O.H.sub x).isEmpty || !(O.H.sub y).isEmpty ||
      (O.μ x).all (fun b => !(O.μ y).contains b)))

/-- The maximum tabulated member-list length (as in `Ops.paramsC`). -/
def muMOf (n : Nat) (t : Tab) : Nat := (maxC (fun a => (t.mu.getD a []).length) (List.range n)).val

end OrgTables

section OrgCheck

/-! ### Loops carrying a state -/

/-- **P2** an index loop over `0 … N-1` carrying a state: one step per iteration and one for the
exit.  (The state is taken apart before the next step, so an array state is updated in place.) -/
def loopP {β : Type} (f : Nat → β → Costed β) : Nat → β → Costed β
  | 0, b => ⟨b, 1⟩
  | N + 1, b =>
    match loopP f N b with
    | ⟨v, w⟩ => match f N v with
      | ⟨v', w'⟩ => ⟨v', w + w' + 1⟩

theorem loopP_zero {β : Type} (f : Nat → β → Costed β) (b : β) : loopP f 0 b = ⟨b, 1⟩ := rfl

theorem loopP_succ {β : Type} (f : Nat → β → Costed β) (N : Nat) (b : β) :
    loopP f (N + 1) b = ⟨(f N (loopP f N b).val).val,
      (loopP f N b).work + (f N (loopP f N b).val).work + 1⟩ := by
  show (match loopP f N b with
    | ⟨v, w⟩ => match f N v with
      | ⟨v', w'⟩ => (⟨v', w + w' + 1⟩ : Costed β)) = _
  rcases loopP f N b with ⟨v, w⟩
  show (match f N v with | ⟨v', w'⟩ => (⟨v', w + w' + 1⟩ : Costed β)) = _
  rcases f N v with ⟨v', w'⟩
  rfl

theorem loopP_val {β : Type} (f : Nat → β → Costed β) :
    ∀ (N : Nat) (b : β), (loopP f N b).val = (List.range N).foldl (fun s i => (f i s).val) b
  | 0, b => rfl
  | N + 1, b => by
    rw [loopP_succ, List.range_succ, List.foldl_append, ← loopP_val f N b]
    rfl

/-- Invariant reasoning for `loopP`: a property preserved by every step holds at the end. -/
theorem loopP_inv {β : Type} (f : Nat → β → Costed β) (P : Nat → β → Prop)
    (step : ∀ i s, P i s → P (i + 1) (f i s).val) : ∀ (N : Nat) (b : β), P 0 b → P N (loopP f N b).val
  | 0, b, h => h
  | N + 1, b, h => by
    rw [loopP_succ]
    exact step N _ (loopP_inv f P step N b h)

theorem loopP_work_le {β : Type} (f : Nat → β → Costed β) (g : Nat → Nat)
    (hg : ∀ i s, (f i s).work ≤ g i) :
    ∀ (N : Nat) (b : β), (loopP f N b).work ≤ ((List.range N).map g).sum + N + 1
  | 0, b => by simp [loopP_zero]
  | N + 1, b => by
    rw [loopP_succ, List.range_succ, List.map_append, List.sum_append]
    have := loopP_work_le f g hg N b
    have := hg N (loopP f N b).val
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem loopP_work_le_const {β : Type} (f : Nat → β → Costed β) (c : Nat)
    (hg : ∀ i s, (f i s).work ≤ c) (N : Nat) (b : β) : (loopP f N b).work ≤ N * (c + 1) + 1 := by
  have h1 := loopP_work_le f (fun _ => c) hg N b
  have h2 : ((List.range N).map (fun _ => c)).sum = N * c := by simp
  rw [h2] at h1
  rw [Nat.mul_succ]
  omega

/-- **P1** a left fold over a list carrying a state (one step per cell and one for the end); the
same value and count as `Ops.Costed.foldlC`, with the state taken apart before the next step. -/
def foldP {α β : Type} (f : β → α → Costed β) : β → List α → Costed β
  | b, [] => ⟨b, 1⟩
  | b, a :: l => match f b a with
    | ⟨v, w⟩ => match foldP f v l with
      | ⟨v', w'⟩ => ⟨v', w + w' + 1⟩

theorem foldP_eq {α β : Type} (f : β → α → Costed β) : ∀ (b : β) (l : List α), foldP f b l = foldlC f b l
  | b, [] => rfl
  | b, a :: l => by
    show (match f b a with
      | ⟨v, w⟩ => match foldP f v l with
        | ⟨v', w'⟩ => (⟨v', w + w' + 1⟩ : Costed β)) = _
    rw [foldlC]
    rcases f b a with ⟨v, w⟩
    show (match foldP f v l with | ⟨v', w'⟩ => (⟨v', w + w' + 1⟩ : Costed β)) = _
    rw [foldP_eq f v l]

/-- **P4** one array write (any cell type). -/
@[inline] def setP {α : Type} (a : Array α) (i : Nat) (v : α) : Costed (Array α) := ⟨a.setIfInBounds i v, 1⟩

@[simp] theorem setP_val {α : Type} (a : Array α) (i : Nat) (v : α) : (setP a i v).val = a.setIfInBounds i v := rfl
@[simp] theorem setP_work {α : Type} (a : Array α) (i : Nat) (v : α) : (setP a i v).work = 1 := rfl

/-! ### Heights, round by round until two rounds agree -/

/-- Do two height arrays agree on the first `n` cells?  Per cell two reads and a comparison. -/
def eqHeightsC (n : Nat) (a b : Array Nat) : Costed Bool :=
  natAllP (fun i => rdP a i 0 >>= fun x => rdP b i 0 >>= fun y => opP (x == y)) n

theorem eqHeightsC_work_le (n : Nat) (a b : Array Nat) : (eqHeightsC n a b).work ≤ 4 * n + 1 := by
  have := natAllP_work_le (fun i => rdP a i 0 >>= fun x => rdP b i 0 >>= fun y => opP (x == y)) 3 n
    (fun i _ => by simp)
  simp only [eqHeightsC]
  omega

theorem eqHeightsC_val (n : Nat) (a b : Array Nat) :
    (eqHeightsC n a b).val = true ↔ ∀ i, i < n → a.getD i 0 = b.getD i 0 := by
  simp [eqHeightsC, List.all_eq_true, Array.getD_eq_getD_getElem?]

/-- Height rounds (`rankRoundC`) until two consecutive rounds agree, for at most `fuel` rounds:
`some h` when round `j + 1` reproduces round `j = h`, `none` when no two consecutive rounds within
the fuel agree. -/
def rankLoopC (n : Nat) (t : Tab) : Nat → Array Nat → Costed (Option (Array Nat))
  | 0, _ => ⟨none, 1⟩
  | k + 1, prev =>
    let nx := rankRoundC n t prev
    let e := eqHeightsC n prev nx.val
    if e.val then ⟨some prev, nx.work + e.work + 1⟩
    else
      let r := rankLoopC n t k nx.val
      ⟨r.val, nx.work + e.work + r.work + 1⟩

/-- **Heights until stable**: rounds from the zero array, at most `n + 1` of them (allocation of the
initial array `n + 1`). -/
def heightsUntilC (n : Nat) (t : Tab) : Costed (Option (Array Nat)) :=
  let r := rankLoopC n t (n + 1) (Array.replicate n 0)
  ⟨r.val, n + 1 + r.work⟩

/-! #### The value -/

section RankFacts
variable {m : Nat} (H : FinHigraph m)

theorem foldr_max_ge' (g : Fin m → ℕ) :
    ∀ (l : List (Fin m)) (y : Fin m), y ∈ l → g y + 1 ≤ l.foldr (fun y m => max m (g y + 1)) 0
  | [], _, h => by simp at h
  | z :: l, y, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_right _ _
    · exact le_trans (foldr_max_ge' g l y h) (le_max_left _ _)

theorem rankF_mono (k : ℕ) (x : Fin m) : H.rankF k x ≤ H.rankF (k + 1) x :=
  H.le_rankF_of_walkLen (k + 1) x _ (H.walkLen_of_rankF k x) (by have := H.rankF_le k x; omega)

/-- A fixpoint of the height rounds is a rank certificate. -/
theorem rankOK_of_fix (j : ℕ) (hfix : ∀ x, H.rankF j x = H.rankF (j + 1) x) : H.RankOK (H.rankF j) := by
  intro x y hy
  rw [hfix x]
  simp only [FinHigraph.rankF]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (foldr_max_ge' (fun y => H.rankF j y) (H.sub x) y hy)

/-- In a cycle-free presentation every walk from `x` is at most the height `rankF m x`. -/
theorem walk_le_rankF (hA : H.Acyclic) {x : Fin m} {k : ℕ} (hw : H.WalkLen x k) : k ≤ H.rankF m x :=
  H.le_rankF_of_walkLen m x k hw (Nat.le_of_lt (H.walkLen_lt hA hw))

/-- In a cycle-free presentation the rounds agree from any `j` bounding every height on. -/
theorem rankF_fix_of_acyclic (hA : H.Acyclic) (j : ℕ) (hj : ∀ y, H.rankF m y ≤ j) (x : Fin m) :
    H.rankF j x = H.rankF (j + 1) x := by
  apply Nat.le_antisymm (rankF_mono H j x)
  have hw := H.walkLen_of_rankF (j + 1) x
  have h1 := walk_le_rankF H hA hw
  exact H.le_rankF_of_walkLen j x _ hw (le_trans h1 (hj x))

/-- A walk with both ends named. -/
def PathLen (x y : Fin m) (k : ℕ) : Prop :=
  ∃ f : ℕ → Fin m, f 0 = x ∧ f k = y ∧ ∀ i < k, f (i + 1) ∈ H.sub (f i)

theorem pathLen_of_transGen {x y : Fin m} (h : H.SubPlus x y) : ∃ k, 0 < k ∧ PathLen H x y k := by
  induction h with
  | @single b hb => exact ⟨1, by omega, fun i => if i = 0 then x else b, by simp, by simp, by
      intro i hi; have : i = 0 := by omega
      subst this; simp only [Nat.zero_add, one_ne_zero, ite_false, ite_true]; exact hb⟩
  | @tail b c _ hbc ih =>
    obtain ⟨k, hk, f, hf0, hfk, hf⟩ := ih
    refine ⟨k + 1, by omega, fun i => if i ≤ k then f i else c, by simp [hf0], by simp, ?_⟩
    intro i hi
    by_cases hik : i + 1 ≤ k
    · simp only [hik, Nat.le_of_succ_le hik, ite_true]; exact hf i (by omega)
    · have : i = k := by omega
      subst this
      simp only [le_refl, ite_true, show ¬ i + 1 ≤ i by omega, ite_false, hfk]
      exact hbc

theorem pathLen_append {x y z : Fin m} {k l : ℕ} (h1 : PathLen H x y k) (h2 : PathLen H y z l) :
    PathLen H x z (k + l) := by
  obtain ⟨f, hf0, hfk, hf⟩ := h1
  obtain ⟨g, hg0, hgl, hg⟩ := h2
  refine ⟨fun i => if i ≤ k then f i else g (i - k), by simp [hf0], ?_, ?_⟩
  · by_cases hl : l = 0
    · subst hl; simp [hfk, ← hg0, hgl]
    · simp only [show ¬ k + l ≤ k by omega, ite_false, Nat.add_sub_cancel_left, hgl]
  · intro i hi
    by_cases hik : i + 1 ≤ k
    · simp only [hik, Nat.le_of_succ_le hik, ite_true]; exact hf i (by omega)
    · by_cases hik' : i = k
      · subst hik'
        simp only [le_refl, ite_true, show ¬ i + 1 ≤ i by omega, ite_false, hfk,
          show i + 1 - i = 0 + 1 by omega]
        have := hg 0 (by omega)
        rwa [hg0] at this
      · simp only [show ¬ i ≤ k by omega, show ¬ i + 1 ≤ k by omega, ite_false,
          show i + 1 - k = (i - k) + 1 by omega]
        exact hg (i - k) (by omega)

theorem walkLen_of_pathLen {x y : Fin m} {k : ℕ} (h : PathLen H x y k) : H.WalkLen x k := by
  obtain ⟨f, hf0, -, hf⟩ := h
  exact ⟨f, hf0, hf⟩

theorem walkLen_prefix {x : Fin m} {k l : ℕ} (h : H.WalkLen x k) (hl : l ≤ k) : H.WalkLen x l := by
  obtain ⟨f, hf0, hf⟩ := h
  exact ⟨f, hf0, fun i hi => hf i (by omega)⟩

/-- A blob on a σ-cycle starts walks of every length. -/
theorem walkLen_of_cycle {x : Fin m} (h : H.SubPlus x x) (L : ℕ) : H.WalkLen x L := by
  obtain ⟨k, hk, hp⟩ := pathLen_of_transGen H h
  have : ∀ q, PathLen H x x (q * k) := by
    intro q
    induction q with
    | zero => exact ⟨fun _ => x, rfl, rfl, by intro i hi; simp at hi⟩
    | succ q ih => rw [Nat.succ_mul]; exact pathLen_append H ih hp
  exact walkLen_prefix H (walkLen_of_pathLen H (this L)) (by
    have : L ≤ L * k := Nat.le_mul_of_pos_right L hk
    exact this)

end RankFacts

/-- The **height** of an organization: the largest computed height `rankF n` of a blob (its σ-height
when the presentation is cycle-free, `n` when some blob lies on a σ-cycle). -/
def heightOf (O : Org) : Nat := (List.finRange O.n).foldl (fun h x => max h (O.H.rankF O.n x)) 0

theorem le_heightOf (O : Org) (x : Fin O.n) : O.H.rankF O.n x ≤ heightOf O := by
  have := (Ops.le_foldl_max (fun x => O.H.rankF O.n x) (List.finRange O.n) 0).2 x (List.mem_finRange x)
  exact this

theorem heightOf_le (O : Org) : heightOf O ≤ O.n := by
  unfold heightOf
  suffices ∀ (l : List (Fin O.n)) (h : Nat), h ≤ O.n → l.foldl (fun h x => max h (O.H.rankF O.n x)) h ≤ O.n from
    this _ 0 (Nat.zero_le _)
  intro l
  induction l with
  | nil => intro h hh; exact hh
  | cons a l ih => intro h hh; exact ih _ (max_le hh (O.H.rankF_le O.n a))

theorem heightOf_cyclic (O : Org) (hc : ¬ O.H.Acyclic) : heightOf O = O.n := by
  apply Nat.le_antisymm (heightOf_le O)
  simp only [FinHigraph.Acyclic, not_forall, not_not] at hc
  obtain ⟨x, hx⟩ := hc
  have := O.H.le_rankF_of_walkLen O.n x O.n (walkLen_of_cycle O.H hx O.n) le_rfl
  exact le_trans this (le_heightOf O x)

/-- Arrays representing a height round. -/
def RepR (O : Org) (j : Nat) (a : Array Nat) : Prop := ∀ y : Fin O.n, a.getD y.val 0 = O.H.rankF j y

theorem eqHeights_iff (O : Org) {j : Nat} {a b : Array Nat} (ha : RepR O j a) (hb : RepR O (j + 1) b) :
    (eqHeightsC O.n a b).val = true ↔ ∀ x, O.H.rankF j x = O.H.rankF (j + 1) x := by
  rw [eqHeightsC_val]
  constructor
  · intro h x; rw [← ha x, ← hb x]; exact h x.val x.isLt
  · intro h i hi; have := h ⟨i, hi⟩; rw [← ha ⟨i, hi⟩, ← hb ⟨i, hi⟩] at this; exact this

theorem rankLoop_some (O : Org) : ∀ (k j : Nat) (prev : Array Nat) (h : Array Nat), RepR O j prev →
    (rankLoopC O.n (tabC O).val k prev).val = some h →
      ∃ j', RepR O j' h ∧ ∀ x, O.H.rankF j' x = O.H.rankF (j' + 1) x
  | 0, _, _, _, _, hv => by simp [rankLoopC] at hv
  | k + 1, j, prev, h, hp, hv => by
    have hn : RepR O (j + 1) (rankRoundC O.n (tabC O).val prev).val := by
      intro y; rw [rankRoundC_val]; exact rankRound_get O prev j hp y
    simp only [rankLoopC] at hv
    split at hv
    · rename_i he
      simp only [Option.some.injEq] at hv
      subst hv
      exact ⟨j, hp, (eqHeights_iff O hp hn).mp he⟩
    · exact rankLoop_some O k (j + 1) _ h hn hv

theorem rankLoop_none (O : Org) : ∀ (k j : Nat) (prev : Array Nat), RepR O j prev →
    (rankLoopC O.n (tabC O).val k prev).val = none →
      ∀ i, i < k → ¬ ∀ x, O.H.rankF (j + i) x = O.H.rankF (j + i + 1) x
  | 0, _, _, _, _, i, hi => by omega
  | k + 1, j, prev, hp, hv, i, hi => by
    have hn : RepR O (j + 1) (rankRoundC O.n (tabC O).val prev).val := by
      intro y; rw [rankRoundC_val]; exact rankRound_get O prev j hp y
    simp only [rankLoopC] at hv
    split at hv
    · simp at hv
    · rename_i he
      rcases i with _ | i
      · simp only [Nat.add_zero]
        intro hfix
        exact he ((eqHeights_iff O hp hn).mpr hfix)
      · have := rankLoop_none O k (j + 1) _ hn hv i (by omega)
        rwa [show j + 1 + i = j + (i + 1) by omega] at this

theorem repR_zero (O : Org) : RepR O 0 (Array.replicate O.n 0) := by
  intro y
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, y.isLt, FinHigraph.rankF]

/-- **The stable heights decide acyclicity**: `some` exactly when `acyclicCheck` holds. -/
theorem heightsUntil_isSome (O : Org) :
    (heightsUntilC O.n (tabC O).val).val.isSome = O.H.acyclicCheck := by
  show (rankLoopC O.n (tabC O).val (O.n + 1) (Array.replicate O.n 0)).val.isSome = _
  cases hv : (rankLoopC O.n (tabC O).val (O.n + 1) (Array.replicate O.n 0)).val with
  | some h =>
    obtain ⟨j', -, hfix⟩ := rankLoop_some O (O.n + 1) 0 _ h (repR_zero O) hv
    exact (O.H.check_of_acyclic (O.H.acyclic_of_rank (rankOK_of_fix O.H j' hfix))).symm
  | none =>
    have := rankLoop_none O (O.n + 1) 0 _ (repR_zero O) hv O.n (by omega)
    simp only [Nat.zero_add] at this
    cases hc : O.H.acyclicCheck
    · rfl
    · exfalso
      exact this (rankF_fix_of_acyclic O.H (O.H.acyclic_of_check hc) O.n (O.H.rankF_le O.n))

/-- **The stable heights are a rank certificate.** -/
theorem heightsUntil_rankOK (O : Org) {h : Array Nat} (hv : (heightsUntilC O.n (tabC O).val).val = some h) :
    ∀ x : Fin O.n, ∀ y ∈ O.H.sub x, h.getD y.val 0 < h.getD x.val 0 := by
  obtain ⟨j', hr, hfix⟩ := rankLoop_some O (O.n + 1) 0 _ h (repR_zero O) hv
  intro x y hy
  rw [hr x, hr y]
  exact rankOK_of_fix O.H j' hfix x y hy

/-- The stable heights are the computed heights `rankF n`, hence at most `heightOf`. -/
theorem heightsUntil_le (O : Org) {h : Array Nat} (hv : (heightsUntilC O.n (tabC O).val).val = some h)
    (x : Fin O.n) : h.getD x.val 0 ≤ heightOf O := by
  obtain ⟨j', hr, hfix⟩ := rankLoop_some O (O.n + 1) 0 _ h (repR_zero O) hv
  rw [hr x]
  have hA := O.H.acyclic_of_rank (rankOK_of_fix O.H j' hfix)
  have := walk_le_rankF O.H hA (O.H.walkLen_of_rankF j' x)
  exact le_trans this (le_heightOf O x)

/-! #### The count: rounds bounded by the height plus one -/

/-- One round and its comparison, in model P. -/
def roundW (n s : Nat) : Nat := (3 * n + 1 + 4 * s) + (4 * n + 1) + 1

theorem rankLoop_work_fuel (n : Nat) (t : Tab) :
    ∀ (k : Nat) (prev : Array Nat), (rankLoopC n t k prev).work ≤ k * roundW n (subTOf n t) + 1
  | 0, _ => by simp [rankLoopC]
  | k + 1, prev => by
    have h1 := rankRoundC_work_le n t prev
    have h2 := eqHeightsC_work_le n prev (rankRoundC n t prev).val
    have ih := rankLoop_work_fuel n t k (rankRoundC n t prev).val
    simp only [rankLoopC]
    rw [Nat.succ_mul]
    split
    · simp only [roundW] at *; omega
    · simp only [roundW] at *; omega

theorem rankLoop_work_stop (O : Org) : ∀ (k j i : Nat) (prev : Array Nat), RepR O j prev → i < k →
    (∀ x, O.H.rankF (j + i) x = O.H.rankF (j + i + 1) x) →
      (rankLoopC O.n (tabC O).val k prev).work ≤ (i + 1) * roundW O.n (subTOf O.n (tabC O).val)
  | 0, _, _, _, _, hi, _ => by omega
  | k + 1, j, i, prev, hp, hi, hfix => by
    have hn : RepR O (j + 1) (rankRoundC O.n (tabC O).val prev).val := by
      intro y; rw [rankRoundC_val]; exact rankRound_get O prev j hp y
    have h1 := rankRoundC_work_le O.n (tabC O).val prev
    have h2 := eqHeightsC_work_le O.n prev (rankRoundC O.n (tabC O).val prev).val
    simp only [rankLoopC]
    split
    · rw [Nat.succ_mul]; simp only [roundW] at *; omega
    · rename_i he
      rcases i with _ | i
      · exfalso; exact he ((eqHeights_iff O hp hn).mpr (by simpa using hfix))
      · have := rankLoop_work_stop O k (j + 1) i _ hn (by omega)
          (by rw [show j + 1 + i = j + (i + 1) by omega]; exact hfix)
        rw [Nat.succ_mul]
        simp only [roundW] at *
        omega

/-- **Rounds bounded by the height plus one**: the count of `heightsUntilC` is at most
`(heightOf O + 1)` rounds, each a height round and a comparison, on every input (cyclic included,
where the height is `n`). -/
theorem heightsUntilC_work_le (O : Org) :
    (heightsUntilC O.n (tabC O).val).work ≤
      O.n + 2 + (heightOf O + 1) * roundW O.n (subTOf O.n (tabC O).val) := by
  show O.n + 1 + (rankLoopC O.n (tabC O).val (O.n + 1) (Array.replicate O.n 0)).work ≤ _
  by_cases hA : O.H.Acyclic
  · have := rankLoop_work_stop O (O.n + 1) 0 (heightOf O) _ (repR_zero O)
      (by have := heightOf_le O; omega)
      (by intro x; simpa using rankF_fix_of_acyclic O.H hA (heightOf O) (le_heightOf O) x)
    omega
  · have := rankLoop_work_fuel O.n (tabC O).val (O.n + 1) (Array.replicate O.n 0)
    rw [heightOf_cyclic O hA]
    omega


/-! ### Descendant bitmaps, level by level -/

/-- Or `src` into `acc` on the indices `0 … n-1`: per index a loop step, a read, a branch and at
most one write. -/
def orIntoC (n : Nat) (src acc : BM) : Costed BM :=
  loopP (fun i a => rdP src i false >>= fun b => opP b >>= fun b' => if b' then wrP a i else pure a) n acc

/-- One child `y` into the bitmap being built: a write of `y`'s bit, a read of `y`'s atomic flag and
a branch, and for a non-atomic `y` a read of its bitmap and its union (`orIntoC`). -/
def childBitsC (n : Nat) (t : Tab) (D : Array BM) (acc : BM) (y : Nat) : Costed BM :=
  wrP acc y >>= fun acc1 => rdP t.atomic y false >>= fun ay => opP ay >>= fun ay' =>
    if ay' then pure acc1 else rdP D y #[] >>= fun Dy => orIntoC n Dy acc1

/-- The bitmap of `x`'s strict descendants from its children's bitmaps: a read of `x`'s atomic flag
and a branch (an atomic blob keeps the empty bitmap); otherwise a read of its children, an
allocation `n + 1`, and one `childBitsC` per child. -/
def buildDescC (n : Nat) (t : Tab) (D : Array BM) (x : Nat) : Costed BM :=
  rdP t.atomic x false >>= fun ax => opP ax >>= fun ax' => if ax' then pure #[] else
    rdP t.sub x [] >>= fun ch => allocP (Array.replicate n false) n >>= fun z => foldP (childBitsC n t D) z ch

/-- One blob of one level: read its height and compare it with the level; at that level build its
bitmap and write it. -/
def levelStepC (n : Nat) (t : Tab) (r : Array Nat) (j x : Nat) (D : Array BM) : Costed (Array BM) :=
  rdP r x 0 >>= fun rx => opP (rx == j) >>= fun hit =>
    if hit then buildDescC n t D x >>= fun b => setP D x b else pure D

/-- One level: every blob once. -/
def levelC (n : Nat) (t : Tab) (r : Array Nat) (j : Nat) (D : Array BM) : Costed (Array BM) :=
  loopP (fun x D => levelStepC n t r j x D) n D

/-- Levels `1 … m`. -/
def levelsC (n : Nat) (t : Tab) (r : Array Nat) (m : Nat) (D : Array BM) : Costed (Array BM) :=
  loopP (fun j D => levelC n t r (j + 1) D) m D

/-- The largest of the first `n` heights: per index a loop step, a read and a `max`. -/
def maxHC (n : Nat) (r : Array Nat) : Costed Nat :=
  loopP (fun i m => rdP r i 0 >>= fun v => opP (max m v)) n 0

/-- **Descendant bitmaps by levels** from validated heights `r`: the levels `1 … max r`, each blob
built once, at its own level, from the bitmaps of its children (lower levels).  Atomic blobs keep
the empty bitmap `#[]`. -/
def descLevelsC (n : Nat) (t : Tab) (r : Array Nat) : Costed (Array BM) :=
  maxHC n r >>= fun m => allocP (Array.replicate n #[]) n >>= fun D0 => levelsC n t r m D0

/-! #### The value -/

/-- `b` is the bitmap of `x`'s strict descendants `σ⁺(x)`. -/
def DescBM (O : Org) (b : BM) (x : Fin O.n) : Prop :=
  ∀ a : Nat, bget b a = true ↔ ∃ a' : Fin O.n, a'.val = a ∧ O.H.SubPlus x a'

theorem orIntoC_get (n : Nat) (src acc : BM) (hs : acc.size = n) :
    (orIntoC n src acc).val.size = n ∧
      ∀ a, bget (orIntoC n src acc).val a = true ↔ bget acc a = true ∨ (a < n ∧ bget src a = true) := by
  have := loopP_inv (fun i a => rdP src i false >>= fun b => opP b >>= fun b' => if b' then wrP a i else pure a)
    (fun i s => i ≤ n → s.size = n ∧ ∀ a, bget s a = true ↔ bget acc a = true ∨ (a < i ∧ bget src a = true))
    (by
      intro i s hP hi
      obtain ⟨h1, h2⟩ := hP (by omega)
      simp only [val_bind, rdP_val, opP_val]
      cases hb : src[i]?.getD false
      · refine ⟨h1, fun a => ?_⟩
        simp only [Bool.false_eq_true, ite_false, val_pure, h2]
        constructor
        · rintro (h | ⟨ha, h⟩); exact .inl h; exact .inr ⟨by omega, h⟩
        · rintro (h | ⟨ha, h⟩)
          · exact .inl h
          · right; refine ⟨?_, h⟩
            by_contra hne
            have : a = i := by omega
            subst this; unfold bget at h; rw [hb] at h; cases h
      · refine ⟨by simp [h1], fun a => ?_⟩
        simp only [ite_true, wrP_val, bget_set, h1, h2]
        constructor
        · rintro (⟨rfl, -⟩ | h | ⟨ha, h⟩)
          · exact .inr ⟨by omega, by unfold bget; rw [hb]⟩
          · exact .inl h
          · exact .inr ⟨by omega, h⟩
        · rintro (h | ⟨ha, h⟩)
          · exact .inr (.inl h)
          · by_cases hai : a = i
            · subst hai; exact .inl ⟨rfl, by omega⟩
            · exact .inr (.inr ⟨by omega, h⟩))
    n acc (fun _ => ⟨hs, fun a => by simp⟩)
  exact this le_rfl

theorem orIntoC_work_le (n : Nat) (src acc : BM) : (orIntoC n src acc).work ≤ 4 * n + 1 := by
  unfold orIntoC
  refine le_trans (loopP_work_le_const _ 3 ?_ n acc) (by omega)
  intro i s
  simp only [work_bind, rdP_work, opP_work, val_bind, rdP_val, opP_val]
  cases src[i]?.getD false <;> simp

variable (O : Org)

theorem atomic_tab (x : Fin O.n) : (tabC O).val.atomic[x.val]?.getD false = (O.H.sub x).isEmpty := by
  have := tab_atomic O x; rwa [Array.getD_eq_getD_getElem?] at this

theorem sub_tab (x : Fin O.n) : (tabC O).val.sub[x.val]?.getD [] = (O.H.sub x).map Fin.val := by
  have := tab_sub O x; rwa [Array.getD_eq_getD_getElem?] at this

theorem descBM_atomic {b : BM} {x : Fin O.n} (hx : O.H.sub x = []) (hb : ∀ a, bget b a = false) :
    DescBM O b x := by
  intro a
  simp only [hb a, Bool.false_eq_true, false_iff, not_exists, not_and]
  intro a' _ h
  rw [SubPlus, Relation.TransGen.head'_iff] at h
  obtain ⟨c, hc, -⟩ := h
  rw [FinHigraph.SubRel, hx] at hc
  cases hc

theorem subPlus_iff_child (x a : Fin O.n) :
    O.H.SubPlus x a ↔ ∃ y ∈ O.H.sub x, a = y ∨ O.H.SubPlus y a := by
  rw [SubPlus, Relation.TransGen.head'_iff]
  simp only [Relation.reflTransGen_iff_eq_or_transGen]
  constructor
  · rintro ⟨y, hy, h | h⟩
    · exact ⟨y, hy, .inl h⟩
    · exact ⟨y, hy, .inr h⟩
  · rintro ⟨y, hy, h | h⟩
    · exact ⟨y, hy, .inl h⟩
    · exact ⟨y, hy, .inr h⟩

/-- The fold of `childBitsC` over a list of children. -/
theorem childBits_fold (D : Array BM) :
    ∀ (ys : List (Fin O.n)) (acc : BM), acc.size = O.n →
      ((foldP (childBitsC O.n (tabC O).val D) acc (ys.map Fin.val)).val.size = O.n ∧
       ∀ a, bget (foldP (childBitsC O.n (tabC O).val D) acc (ys.map Fin.val)).val a = true ↔
        bget acc a = true ∨ ∃ y ∈ ys, a = y.val ∨
          ((O.H.sub y).isEmpty = false ∧ a < O.n ∧ bget (D.getD y.val #[]) a = true))
  | [], acc, hs => by simp [foldP, hs]
  | y :: ys, acc, hs => by
    rw [List.map_cons, foldP_eq, foldlC, ← foldP_eq]
    have hstep : (childBitsC O.n (tabC O).val D acc y.val).val.size = O.n ∧ ∀ a,
        bget (childBitsC O.n (tabC O).val D acc y.val).val a = true ↔ bget acc a = true ∨ a = y.val ∨
          ((O.H.sub y).isEmpty = false ∧ a < O.n ∧ bget (D.getD y.val #[]) a = true) := by
      simp only [childBitsC, val_bind, wrP_val, rdP_val, opP_val, atomic_tab]
      cases he : (O.H.sub y).isEmpty
      · simp only [Bool.false_eq_true, ite_false, val_bind, rdP_val]
        have := orIntoC_get O.n (D[y.val]?.getD #[]) (acc.setIfInBounds y.val true) (by simp [hs])
        refine ⟨this.1, fun a => ?_⟩
        rw [this.2 a, bget_set, Array.getD_eq_getD_getElem?]
        simp only [Array.size_setIfInBounds, hs, true_and]
        constructor
        · rintro ((⟨rfl, -⟩ | h) | ⟨ha, h⟩)
          · exact .inr (.inl rfl)
          · exact .inl h
          · exact .inr (.inr ⟨ha, h⟩)
        · rintro (h | rfl | ⟨ha, h⟩)
          · exact .inl (.inr h)
          · exact .inl (.inl ⟨rfl, y.isLt⟩)
          · exact .inr ⟨ha, h⟩
      · simp only [ite_true, val_pure]
        refine ⟨by simp [hs], fun a => ?_⟩
        rw [bget_set]
        simp only [hs]
        constructor
        · rintro (⟨rfl, -⟩ | h)
          · exact .inr (.inl rfl)
          · exact .inl h
        · rintro (h | rfl | ⟨h, -⟩)
          · exact .inr h
          · exact .inl ⟨rfl, y.isLt⟩
          · cases h
    have ih := childBits_fold D ys _ hstep.1
    refine ⟨ih.1, fun a => ?_⟩
    rw [ih.2 a, hstep.2 a]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | h | h) | ⟨z, hz, h⟩)
      · exact .inl h
      · exact .inr ⟨y, .inl rfl, .inl h⟩
      · exact .inr ⟨y, .inl rfl, .inr h⟩
      · exact .inr ⟨z, .inr hz, h⟩
    · rintro (h | ⟨z, rfl | hz, h⟩)
      · exact .inl (.inl h)
      · rcases h with h | h
        · exact .inl (.inr (.inl h))
        · exact .inl (.inr (.inr h))
      · exact .inr ⟨z, hz, h⟩

/-- **The built bitmap is `σ⁺(x)`** when the children's bitmaps are theirs. -/
theorem buildDesc_ok (D : Array BM) (x : Fin O.n) (hD : ∀ y ∈ O.H.sub x, DescBM O (D.getD y.val #[]) y) :
    DescBM O (buildDescC O.n (tabC O).val D x.val).val x := by
  simp only [buildDescC, val_bind, rdP_val, opP_val, atomic_tab]
  cases hx : (O.H.sub x).isEmpty
  · simp only [Bool.false_eq_true, ite_false, val_bind, rdP_val, allocP_val, sub_tab]
    have := childBits_fold O D (O.H.sub x) (Array.replicate O.n false) (by simp)
    intro a
    rw [this.2 a, bget_replicate]
    simp only [Bool.false_eq_true, false_or, subPlus_iff_child O x]
    constructor
    · rintro ⟨y, hy, rfl | ⟨hna, ha, h⟩⟩
      · exact ⟨y, rfl, y, hy, .inl rfl⟩
      · obtain ⟨a', rfl, h'⟩ := (hD y hy a).mp h
        exact ⟨a', rfl, y, hy, .inr h'⟩
    · rintro ⟨a', rfl, y, hy, rfl | h⟩
      · exact ⟨a', hy, .inl rfl⟩
      · refine ⟨y, hy, .inr ⟨?_, a'.isLt, (hD y hy a'.val).mpr ⟨a', rfl, h⟩⟩⟩
        cases hy' : (O.H.sub y).isEmpty
        · rfl
        · exfalso
          rw [List.isEmpty_iff] at hy'
          rw [SubPlus, Relation.TransGen.head'_iff] at h
          obtain ⟨c, hc, -⟩ := h
          rw [FinHigraph.SubRel, hy'] at hc
          cases hc
  · simp only [ite_true, val_pure]
    exact descBM_atomic O (List.isEmpty_iff.mp hx) (fun a => by simp [bget])

/-- The level invariant: every blob below level `j`, and every blob of level `j` before index `i`,
has its bitmap. -/
def LevelInv (r : Array Nat) (j i : Nat) (D : Array BM) : Prop :=
  D.size = O.n ∧ ∀ x : Fin O.n, (r.getD x.val 0 < j ∨ (r.getD x.val 0 = j ∧ x.val < i)) →
    DescBM O (D.getD x.val #[]) x

theorem levelStep_inv (r : Array Nat) (hr : ∀ x : Fin O.n, ∀ y ∈ O.H.sub x, r.getD y.val 0 < r.getD x.val 0)
    (j i : Nat) (D : Array BM) (hi : i < O.n) (h : LevelInv O r j i D) :
    LevelInv O r j (i + 1) (levelStepC O.n (tabC O).val r j i D).val := by
  obtain ⟨hs, hD⟩ := h
  simp only [levelStepC, val_bind, rdP_val, opP_val]
  have hri : r[i]?.getD 0 = r.getD i 0 := by rw [Array.getD_eq_getD_getElem?]
  rw [hri]
  by_cases hj : r.getD i 0 = j
  · simp only [hj, beq_self_eq_true, ite_true, val_bind, setP_val]
    refine ⟨by simp [hs], fun x hx => ?_⟩
    by_cases hxi : x.val = i
    · have hb := buildDesc_ok O D x (fun y hy => hD y (.inl (by
        have := hr x y hy; rw [hxi, hj] at this; exact this)))
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      simp only [hxi, hs, hi, ite_true, Option.getD_some]
      rw [← hxi]; exact hb
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      simp only [show ¬ i = x.val from fun e => hxi e.symm, ite_false]
      rw [← Array.getD_eq_getD_getElem?]
      exact hD x (by rcases hx with h | ⟨h1, h2⟩; exact .inl h; exact .inr ⟨h1, by omega⟩)
  · have : (r.getD i 0 == j) = false := by simpa using hj
    simp only [this, Bool.false_eq_true, ite_false, val_pure]
    refine ⟨hs, fun x hx => hD x ?_⟩
    rcases hx with h | ⟨h1, h2⟩
    · exact .inl h
    · right; refine ⟨h1, ?_⟩
      by_contra hne
      have : x.val = i := by omega
      rw [← this] at hj; exact hj h1

theorem level_inv (r : Array Nat) (hr : ∀ x : Fin O.n, ∀ y ∈ O.H.sub x, r.getD y.val 0 < r.getD x.val 0)
    (j : Nat) (D : Array BM) (h : LevelInv O r j 0 D) :
    LevelInv O r (j + 1) 0 (levelC O.n (tabC O).val r j D).val := by
  have := loopP_inv (fun x D => levelStepC O.n (tabC O).val r j x D) (fun i D => i ≤ O.n → LevelInv O r j i D)
    (fun i D hP hi => levelStep_inv O r hr j i D (by omega) (hP (by omega))) O.n D (fun _ => h)
  obtain ⟨hs, hD⟩ := this le_rfl
  refine ⟨hs, fun x hx => hD x ?_⟩
  rcases hx with h | h
  · by_cases hlt : r.getD x.val 0 < j
    · exact .inl hlt
    · exact .inr ⟨by omega, x.isLt⟩
  · simp at h

theorem maxHC_ge (n : Nat) (r : Array Nat) : ∀ i, i < n → r.getD i 0 ≤ (maxHC n r).val := by
  have := loopP_inv (fun i m => rdP r i 0 >>= fun v => opP (max m v)) (fun i m => ∀ k, k < i → r.getD k 0 ≤ m)
    (by
      intro i m hP k hk
      simp only [val_bind, rdP_val, opP_val]
      by_cases hki : k = i
      · subst hki; rw [Array.getD_eq_getD_getElem?]; exact le_max_right _ _
      · exact le_trans (hP k (by omega)) (le_max_left _ _))
    n 0 (fun k hk => by omega)
  exact this

theorem maxHC_le (n : Nat) (r : Array Nat) (B : Nat) (hB : ∀ i, i < n → r.getD i 0 ≤ B) :
    (maxHC n r).val ≤ B := by
  have := loopP_inv (fun i m => rdP r i 0 >>= fun v => opP (max m v)) (fun i m => i ≤ n → m ≤ B)
    (by
      intro i m hP hi
      simp only [val_bind, rdP_val, opP_val]
      have := hB i (by omega); rw [Array.getD_eq_getD_getElem?] at this
      exact max_le (hP (by omega)) this)
    n 0 (fun _ => Nat.zero_le _)
  exact this le_rfl

/-- **The level bitmaps are `σ⁺`** for every blob, given heights that σ strictly decreases. -/
theorem descLevels_ok (r : Array Nat) (hr : ∀ x : Fin O.n, ∀ y ∈ O.H.sub x, r.getD y.val 0 < r.getD x.val 0)
    (x : Fin O.n) : DescBM O ((descLevelsC O.n (tabC O).val r).val.getD x.val #[]) x := by
  simp only [descLevelsC, val_bind, allocP_val]
  set m := (maxHC O.n r).val with hm
  have h0 : LevelInv O r 1 0 (Array.replicate O.n #[]) := by
    refine ⟨by simp, fun x hx => ?_⟩
    rcases hx with h | h
    · have hx0 : O.H.sub x = [] := by
        cases hs : O.H.sub x with
        | nil => rfl
        | cons y ys =>
          have := hr x y (by rw [hs]; exact List.mem_cons_self ..)
          omega
      exact descBM_atomic O hx0 (fun a => by simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, bget])
    · simp at h
  have := loopP_inv (fun j D => levelC O.n (tabC O).val r (j + 1) D) (fun j D => LevelInv O r (j + 1) 0 D)
    (fun j D hP => level_inv O r hr (j + 1) D hP) m _ h0
  obtain ⟨-, hD⟩ := this
  exact hD x (.inl (by have := maxHC_ge O.n r x.val x.isLt; omega))

/-! #### The count -/

/-- Non-atomic blobs of a table. -/
def naTOf (n : Nat) (t : Tab) : Nat := ((List.range n).map (fun x => if t.atomic[x]?.getD false then 0 else 1)).sum

/-- Containment pairs of a table whose child is non-atomic. -/
def innerTOf (n : Nat) (t : Tab) : Nat :=
  ((List.range n).map (fun x => ((t.sub[x]?.getD []).map (fun y => if t.atomic[y]?.getD false then 0 else 1)).sum)).sum

theorem foldP_work_le_sum {α β : Type} (f : β → α → Costed β) (g : α → Nat) (hg : ∀ b a, (f b a).work ≤ g a) :
    ∀ (b : β) (l : List α), (foldP f b l).work ≤ (l.map g).sum + l.length + 1
  | b, [] => by simp [foldP]
  | b, a :: l => by
    rw [foldP_eq, foldlC, ← foldP_eq]
    have := foldP_work_le_sum f g hg (f b a).val l
    have := hg b a
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem childBitsC_work_le (n : Nat) (t : Tab) (D : Array BM) (acc : BM) (y : Nat) :
    (childBitsC n t D acc y).work ≤ 3 + (if t.atomic[y]?.getD false then 0 else 4 * n + 2) := by
  simp only [childBitsC, work_bind, wrP_work, rdP_work, opP_work, val_bind, rdP_val, opP_val, wrP_val]
  cases t.atomic[y]?.getD false
  · simp only [Bool.false_eq_true, ite_false, work_bind, rdP_work]
    have := orIntoC_work_le n (rdP D y #[]).val (acc.setIfInBounds y true)
    omega
  · simp

/-- The count of one bitmap build. -/
def buildW (n : Nat) (t : Tab) (x : Nat) : Nat :=
  2 + (if t.atomic[x]?.getD false then 0 else
    n + 3 + ((t.sub[x]?.getD []).map (fun y => 4 + (if t.atomic[y]?.getD false then 0 else 4 * n + 2))).sum)

theorem buildDescC_work_le (n : Nat) (t : Tab) (D : Array BM) (x : Nat) :
    (buildDescC n t D x).work ≤ buildW n t x := by
  unfold buildDescC buildW
  simp only [work_bind, rdP_work, opP_work, val_bind, rdP_val, opP_val]
  cases t.atomic[x]?.getD false
  · simp only [Bool.false_eq_true, ite_false, work_bind, rdP_work, allocP_work, rdP_val, allocP_val]
    have := foldP_work_le_sum (childBitsC n t D) (fun y => 3 + (if t.atomic[y]?.getD false then 0 else 4 * n + 2))
      (fun b a => childBitsC_work_le n t D b a) (Array.replicate n false) (t.sub[x]?.getD [])
    have e : ((t.sub[x]?.getD []).map (fun y => 4 + (if t.atomic[y]?.getD false then 0 else 4 * n + 2))).sum =
        ((t.sub[x]?.getD []).map (fun y => 3 + (if t.atomic[y]?.getD false then 0 else 4 * n + 2))).sum +
          (t.sub[x]?.getD []).length := by
      rw [show (fun y => 4 + (if t.atomic[y]?.getD false then 0 else 4 * n + 2)) =
        (fun y => (3 + (if t.atomic[y]?.getD false then 0 else 4 * n + 2)) + 1) from by funext y; omega]
      rw [List.sum_map_add]; simp
    omega
  · simp

theorem levelStepC_work_le (n : Nat) (t : Tab) (r : Array Nat) (j x : Nat) (D : Array BM) :
    (levelStepC n t r j x D).work ≤ 2 + (if r.getD x 0 = j then buildW n t x + 1 else 0) := by
  simp only [levelStepC, work_bind, rdP_work, opP_work, val_bind, rdP_val, opP_val, ← Array.getD_eq_getD_getElem?]
  by_cases h : r.getD x 0 = j
  · simp only [h, beq_self_eq_true, ite_true, work_bind, setP_work]
    have := buildDescC_work_le n t D x
    omega
  · have h' : ¬ r[x]?.getD 0 = j := by rwa [Array.getD_eq_getD_getElem?] at h
    simp [h, h']

theorem levelC_work_le (n : Nat) (t : Tab) (r : Array Nat) (j : Nat) (D : Array BM) :
    (levelC n t r j D).work ≤
      ((List.range n).map (fun x => if r.getD x 0 = j then buildW n t x + 1 else 0)).sum + 3 * n + 1 := by
  have := loopP_work_le (fun x D => levelStepC n t r j x D)
    (fun x => 2 + (if r.getD x 0 = j then buildW n t x + 1 else 0))
    (fun x D => levelStepC_work_le n t r j x D) n D
  rw [List.sum_map_add] at this
  have e : ((List.range n).map (fun _ => 2)).sum = 2 * n := by simp; ring
  simp only [levelC]
  omega

/-- Each blob is built at one level at most. -/
theorem sum_levels (n : Nat) (r : Array Nat) (c : Nat → Nat) : ∀ m : Nat,
    ((List.range m).map (fun j => ((List.range n).map (fun x => if r.getD x 0 = j + 1 then c x else 0)).sum)).sum =
      ((List.range n).map (fun x => if 1 ≤ r.getD x 0 ∧ r.getD x 0 ≤ m then c x else 0)).sum
  | 0 => by
    simp only [List.range_zero, List.map_nil, List.sum_nil]
    symm
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    split_ifs <;> omega
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_levels n r c m]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro x _
    split_ifs <;> omega

theorem levelsC_work_le (n : Nat) (t : Tab) (r : Array Nat) (m : Nat) (D : Array BM) :
    (levelsC n t r m D).work ≤ m * (3 * n + 2) + 1 + ((List.range n).map (fun x => buildW n t x + 1)).sum := by
  have h1 := loopP_work_le (fun j D => levelC n t r (j + 1) D)
    (fun j => ((List.range n).map (fun x => if r.getD x 0 = j + 1 then buildW n t x + 1 else 0)).sum + 3 * n + 1)
    (fun j D => levelC_work_le n t r (j + 1) D) m D
  rw [List.sum_map_add, List.sum_map_add, sum_levels] at h1
  have e : ((List.range m).map (fun _ => 3 * n)).sum + ((List.range m).map (fun _ => 1)).sum = m * (3 * n + 1) := by
    simp; ring
  have h2 : ((List.range n).map (fun x => if 1 ≤ r.getD x 0 ∧ r.getD x 0 ≤ m then buildW n t x + 1 else 0)).sum ≤
      ((List.range n).map (fun x => buildW n t x + 1)).sum :=
    List.sum_le_sum (fun x _ => by split_ifs <;> omega)
  simp only [levelsC]
  have : m * (3 * n + 2) = m * (3 * n + 1) + m := by ring
  omega

theorem maxHC_work_le (n : Nat) (r : Array Nat) : (maxHC n r).work ≤ 3 * n + 1 := by
  have := loopP_work_le_const (fun i m => rdP r i 0 >>= fun v => opP (max m v)) 2 (fun i s => by simp) n 0
  simp only [maxHC]
  omega

theorem sum_buildW_le (n : Nat) (t : Tab) :
    ((List.range n).map (fun x => buildW n t x + 1)).sum ≤
      3 * n + (n + 3) * naTOf n t + 4 * subTOf n t + (4 * n + 2) * innerTOf n t := by
  unfold buildW naTOf innerTOf
  rw [subTOf_eq]
  have hx : ∀ x : Nat, 2 + (if t.atomic[x]?.getD false then 0 else
      n + 3 + ((t.sub[x]?.getD []).map (fun y => 4 + (if t.atomic[y]?.getD false then 0 else 4 * n + 2))).sum) + 1 ≤
      3 + ((n + 3) * (if t.atomic[x]?.getD false then 0 else 1) +
        (4 * (t.sub[x]?.getD []).length +
          (4 * n + 2) * ((t.sub[x]?.getD []).map (fun y => if t.atomic[y]?.getD false then 0 else 1)).sum)) := by
    intro x
    have e : ((t.sub[x]?.getD []).map (fun y => 4 + (if t.atomic[y]?.getD false then 0 else 4 * n + 2))).sum =
        4 * (t.sub[x]?.getD []).length +
          (4 * n + 2) * ((t.sub[x]?.getD []).map (fun y => if t.atomic[y]?.getD false then 0 else 1)).sum := by
      rw [List.sum_map_add, ← List.sum_map_mul_left]
      congr 1
      · simp; ring
      · congr 1; apply List.map_congr_left; intro y _; split <;> simp
    rw [e]
    split
    · simp
    · simp only [Nat.mul_one]; omega
  have h1 := List.sum_le_sum (l := List.range n) (fun x _ => hx x)
  have h2 : ((List.range n).map (fun x : Nat => 3 + ((n + 3) * (if t.atomic[x]?.getD false then 0 else 1) +
        (4 * (t.sub[x]?.getD []).length +
          (4 * n + 2) * ((t.sub[x]?.getD []).map (fun y => if t.atomic[y]?.getD false then 0 else 1)).sum)))).sum =
      3 * n + (n + 3) * ((List.range n).map (fun x => if t.atomic[x]?.getD false then 0 else 1)).sum +
        4 * ((List.range n).map (fun a => (t.sub[a]?.getD []).length)).sum +
        (4 * n + 2) * ((List.range n).map (fun x =>
          ((t.sub[x]?.getD []).map (fun y => if t.atomic[y]?.getD false then 0 else 1)).sum)).sum := by
    simp only [List.sum_map_add, List.sum_map_mul_left]
    simp only [List.map_const', List.sum_replicate, List.length_range]
    ring
  rw [h2] at h1
  exact h1

/-- **Derived count of the level bitmaps**: the levels (`m` rounds over the blobs, `m` the largest
height read) plus one build per non-atomic blob, whose children cost `O(1)` when atomic and
`O(n)` when not. -/
theorem descLevelsC_work_le (n : Nat) (t : Tab) (r : Array Nat) :
    (descLevelsC n t r).work ≤ 7 * n + 3 + (maxHC n r).val * (3 * n + 2) + (n + 3) * naTOf n t +
      4 * subTOf n t + (4 * n + 2) * innerTOf n t := by
  have h1 := maxHC_work_le n r
  have h2 := levelsC_work_le n t r (maxHC n r).val (Array.replicate n #[])
  have h3 := sum_buildW_le n t
  simp only [descLevelsC, work_bind, val_bind, allocP_work, allocP_val]
  omega


/-! ### Orthogonal disjointness by owners -/

/-- Has a list of (child, label) pairs two different labels?  The first label is compared with every
label: per cell a list step and a comparison. -/
def twoLabelsC (cx : List (Nat × Nat)) : Costed Bool :=
  match cx with
  | [] => ⟨false, 1⟩
  | p0 :: _ => anyC (fun q => opP (q.2 != p0.2)) cx

theorem twoLabelsC_val (cx : List (Nat × Nat)) :
    (twoLabelsC cx).val = true ↔ ∃ p ∈ cx, ∃ q ∈ cx, p.2 ≠ q.2 := by
  cases cx with
  | nil => simp [twoLabelsC]
  | cons p0 l =>
    simp only [twoLabelsC, anyC_val, opP_val, List.any_eq_true, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨q, hq, h⟩; exact ⟨q, hq, p0, List.mem_cons_self .., h⟩
    · rintro ⟨p, hp, q, hq, h⟩
      by_cases hp0 : p.2 = p0.2
      · exact ⟨q, hq, fun e => h (hp0.trans e.symm)⟩
      · exact ⟨p, hp, hp0⟩

theorem twoLabelsC_work_le (cx : List (Nat × Nat)) : (twoLabelsC cx).work ≤ 2 * cx.length + 1 := by
  cases cx with
  | nil => simp [twoLabelsC]
  | cons p0 l =>
    have := anyC_work_le (fun q => opP (q.2 != p0.2)) 1 (p0 :: l) (fun _ _ => by simp)
    simp only [twoLabelsC]
    omega

/-- One loop of claims: every index set in `Dy` gets `some c`. -/
def claimLoopC (n : Nat) (Dy : BM) (c : Nat) (own : Array (Option Nat)) : Costed (Array (Option Nat)) :=
  loopP (fun i o => rdP Dy i false >>= fun b => opP b >>= fun b' => if b' then setP o i (some c) else pure o) n own

/-- The claims of one child `p = (y, c)`: a read of `y`'s atomic flag and a branch; for a
non-atomic `y`, a read of its bitmap and one claim loop. -/
def claimC (n : Nat) (t : Tab) (D : Array BM) (own : Array (Option Nat)) (p : Nat × Nat) :
    Costed (Array (Option Nat)) :=
  rdP t.atomic p.1 false >>= fun ay => opP ay >>= fun ay' => if ay' then pure own else
    rdP D p.1 #[] >>= fun Dy => claimLoopC n Dy p.2 own

/-- The verification of one child `p = (y, c)`: for a non-atomic `y`, every index set in its bitmap
is owned by `c` (a read, the `Option` dispatch and a comparison per set index). -/
def verifyC (n : Nat) (t : Tab) (D : Array BM) (own : Array (Option Nat)) (p : Nat × Nat) : Costed Bool :=
  rdP t.atomic p.1 false >>= fun ay => opP ay >>= fun ay' => if ay' then pure true else
    rdP D p.1 #[] >>= fun Dy => natAllP (fun i => rdP Dy i false >>= fun b => opP b >>= fun b' =>
      if b' then rdP own i none >>= fun o => opP () >>= fun _ => opP (o == some p.2) else pure true) n

/-- **One blob, by owners**: when its children carry two labels, a fresh owner table (allocation
`n + 1`), the claims of every child, then their verification. -/
def ownCellC (n : Nat) (t : Tab) (ct : Array (List (Nat × Nat))) (D : Array BM) (x : Nat) : Costed Bool :=
  rdP ct x [] >>= fun cx => twoLabelsC cx >>= fun two => opP two >>= fun two' => if two' then
    allocP (Array.replicate n none) n >>= fun o0 => foldP (claimC n t D) o0 cx >>= fun own =>
      allP (verifyC n t D own) cx
  else pure true

/-- **Orthogonal disjointness by owners** over every blob. -/
def disjOwnC (n : Nat) (t : Tab) (ct : Array (List (Nat × Nat))) (D : Array BM) : Costed Bool :=
  natAllP (ownCellC n t ct D) n

/-! #### The value -/

theorem claimLoopC_get (n : Nat) (Dy : BM) (c : Nat) (own : Array (Option Nat)) (hs : own.size = n) :
    (claimLoopC n Dy c own).val.size = n ∧ ∀ a, (claimLoopC n Dy c own).val.getD a none =
      if a < n ∧ bget Dy a = true then some c else own.getD a none := by
  have := loopP_inv (fun i o => rdP Dy i false >>= fun b => opP b >>= fun b' =>
      if b' then setP o i (some c) else pure o)
    (fun i o => i ≤ n → o.size = n ∧ ∀ a, o.getD a none =
      if a < i ∧ bget Dy a = true then some c else own.getD a none)
    (by
      intro i o hP hi
      obtain ⟨h1, h2⟩ := hP (by omega)
      simp only [val_bind, rdP_val, opP_val]
      cases hb : Dy[i]?.getD false
      · refine ⟨h1, fun a => ?_⟩
        simp only [Bool.false_eq_true, ite_false, val_pure]
        rw [h2 a]
        have hc : (a < i ∧ bget Dy a = true) ↔ (a < i + 1 ∧ bget Dy a = true) := by
          constructor
          · rintro ⟨h, h'⟩; exact ⟨by omega, h'⟩
          · rintro ⟨h, h'⟩
            refine ⟨?_, h'⟩
            by_contra hne
            have : a = i := by omega
            subst this; simp [bget, hb] at h'
        simp only [hc]
      · refine ⟨by simp [h1], fun a => ?_⟩
        simp only [ite_true, setP_val]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
        by_cases hai : i = a
        · subst hai
          have : bget Dy i = true := by simp [bget, hb]
          simp [h1, show i < n by omega, this]
        · simp only [hai, ite_false]
          rw [← Array.getD_eq_getD_getElem?, h2 a]
          have hc : (a < i ∧ bget Dy a = true) ↔ (a < i + 1 ∧ bget Dy a = true) := by
            constructor
            · rintro ⟨h, h'⟩; exact ⟨by omega, h'⟩
            · rintro ⟨h, h'⟩; exact ⟨by omega, h'⟩
          simp only [hc])
    n own (fun _ => ⟨hs, fun a => by simp⟩)
  exact this le_rfl

/-- Claimants of an index among a list of children with labels. -/
def Claims (D : Array BM) (ps : List (Fin O.n × Nat)) (a : Nat) (q : Fin O.n × Nat) : Prop :=
  q ∈ ps ∧ (O.H.sub q.1).isEmpty = false ∧ bget (D.getD q.1.val #[]) a = true

theorem claims_fold (D : Array BM) :
    ∀ (ps : List (Fin O.n × Nat)) (own : Array (Option Nat)), own.size = O.n →
      (∀ a, a < O.n → own.getD a none = none) →
      let r := (foldP (claimC O.n (tabC O).val D) own (ps.map (fun q => (q.1.val, q.2)))).val
      r.size = O.n ∧ ∀ a, a < O.n → ((∀ c, r.getD a none = some c → ∃ q, Claims O D ps a q ∧ q.2 = c) ∧
        ((∃ q, Claims O D ps a q) → r.getD a none ≠ none)) := by
  intro ps
  induction ps using List.reverseRecOn with
  | nil =>
    intro own hs h0
    simp only [List.map_nil, foldP]
    refine ⟨hs, fun a ha => ⟨fun c hc => (by rw [h0 a ha] at hc; cases hc), fun ⟨q, hq⟩ => (by simp [Claims] at hq)⟩⟩
  | append_singleton ps q ih =>
    intro own hs h0
    obtain ⟨ih1, ih2⟩ := ih own hs h0
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [foldP_eq, foldlC_val] at *
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set r0 := List.foldl (fun s a => (claimC O.n (tabC O).val D s a).val) own (ps.map (fun q => (q.1.val, q.2)))
    simp only [claimC, val_bind, rdP_val, opP_val, atomic_tab]
    have hcl : ∀ a q', Claims O D (ps ++ [q]) a q' ↔ Claims O D ps a q' ∨
        (q' = q ∧ (O.H.sub q.1).isEmpty = false ∧ bget (D.getD q.1.val #[]) a = true) := by
      intro a q'
      simp only [Claims, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨h | rfl, h2, h3⟩; exact .inl ⟨h, h2, h3⟩; exact .inr ⟨rfl, h2, h3⟩
      · rintro (⟨h, h2, h3⟩ | ⟨rfl, h2, h3⟩); exact ⟨.inl h, h2, h3⟩; exact ⟨.inr rfl, h2, h3⟩
    cases he : (O.H.sub q.1).isEmpty
    · simp only [Bool.false_eq_true, ite_false, val_bind, rdP_val]
      have hl := claimLoopC_get O.n (D[q.1.val]?.getD #[]) q.2 r0 ih1
      refine ⟨hl.1, fun a ha => ⟨fun c hc => ?_, fun hq => ?_⟩⟩
      · rw [hl.2 a] at hc
        split_ifs at hc with hb
        · cases hc
          exact ⟨q, (hcl a q).mpr (.inr ⟨rfl, he, by rw [Array.getD_eq_getD_getElem?]; exact hb.2⟩), rfl⟩
        · obtain ⟨q', hq', rfl⟩ := (ih2 a ha).1 c hc
          exact ⟨q', (hcl a q').mpr (.inl hq'), rfl⟩
      · rw [hl.2 a]
        split_ifs with hb
        · simp
        · obtain ⟨q', hq'⟩ := hq
          rcases (hcl a q').mp hq' with h | ⟨rfl, -, h3⟩
          · exact (ih2 a ha).2 ⟨q', h⟩
          · exfalso; apply hb; rw [Array.getD_eq_getD_getElem?] at h3; exact ⟨ha, h3⟩
    · simp only [ite_true, val_pure]
      refine ⟨ih1, fun a ha => ⟨fun c hc => ?_, fun hq => ?_⟩⟩
      · obtain ⟨q', hq', rfl⟩ := (ih2 a ha).1 c hc
        exact ⟨q', (hcl a q').mpr (.inl hq'), rfl⟩
      · obtain ⟨q', hq'⟩ := hq
        rcases (hcl a q').mp hq' with h | ⟨rfl, h2, -⟩
        · exact (ih2 a ha).2 ⟨q', h⟩
        · rw [he] at h2; cases h2

theorem verifyC_val (n : Nat) (t : Tab) (D : Array BM) (own : Array (Option Nat)) (p : Nat × Nat) :
    (verifyC n t D own p).val = true ↔ (t.atomic[p.1]?.getD false = false →
      ∀ i, i < n → bget (D.getD p.1 #[]) i = true → own.getD i none = some p.2) := by
  simp only [verifyC, val_bind, rdP_val, opP_val]
  cases t.atomic[p.1]?.getD false
  · simp only [Bool.false_eq_true, ite_false, val_bind, rdP_val, natAllP_val, List.all_eq_true,
      List.mem_range, true_implies]
    apply forall_congr'; intro i; apply imp_congr_right; intro _
    rw [Array.getD_eq_getD_getElem?]
    unfold bget
    cases (D[p.1]?.getD #[])[i]?.getD false
    · simp
    · simp [Array.getD_eq_getD_getElem?]
  · simp

theorem compTab_fst (t : Tab) (x : Nat) :
    ((compTabC O t).val[x]?.getD []).map Prod.fst = (tabC O).val.sub[x]?.getD [] := by
  by_cases hx : x < O.n
  · rw [compTab_get O t ⟨x, hx⟩, sub_tab O ⟨x, hx⟩, List.map_map]; rfl
  · simp [compTabC, tabC, Array.getElem?_ofFn, hx]

/-- **One blob by owners is the orthogonal-disjointness clause at that blob**, given the bitmaps. -/
theorem ownCell_val (t : Tab) (D : Array BM) (hD : ∀ y : Fin O.n, DescBM O (D.getD y.val #[]) y) (x : Fin O.n) :
    (ownCellC O.n (tabC O).val (compTabC O t).val D x.val).val = true ↔
      ∀ y ∈ O.H.sub x, ∀ z ∈ O.H.sub x, O.H.comp x y ≠ O.H.comp x z →
        ∀ a : Fin O.n, O.H.SubPlus y a → ¬ O.H.SubPlus z a := by
  have hct := compTab_get O t x
  have hmap : (O.H.sub x).map (fun y => (y.val, O.H.comp x y)) =
      ((O.H.sub x).map (fun y => (y, O.H.comp x y))).map (fun q => (q.1.val, q.2)) := by
    rw [List.map_map]; rfl
  simp only [ownCellC, val_bind, rdP_val, opP_val, hct]
  have hna : ∀ (y : Fin O.n) (a : Fin O.n), O.H.SubPlus y a → (O.H.sub y).isEmpty = false := by
    intro y a h
    cases hy : (O.H.sub y).isEmpty
    · rfl
    · rw [List.isEmpty_iff] at hy
      rw [SubPlus, Relation.TransGen.head'_iff] at h
      obtain ⟨c, hc, -⟩ := h
      rw [FinHigraph.SubRel, hy] at hc; cases hc
  cases htwo : (twoLabelsC ((O.H.sub x).map (fun y => (y.val, O.H.comp x y)))).val
  · simp only [Bool.false_eq_true, ite_false, val_pure, true_iff]
    intro y hy z hz hne
    exfalso
    have : ¬ (twoLabelsC ((O.H.sub x).map (fun y => (y.val, O.H.comp x y)))).val = true := by simp [htwo]
    apply this
    rw [twoLabelsC_val]
    exact ⟨(y.val, O.H.comp x y), List.mem_map.mpr ⟨y, hy, rfl⟩, (z.val, O.H.comp x z),
      List.mem_map.mpr ⟨z, hz, rfl⟩, hne⟩
  · simp only [ite_true, val_bind, allocP_val, allP_val, List.all_eq_true]
    rw [hmap]
    have hf := claims_fold O D ((O.H.sub x).map (fun y => (y, O.H.comp x y))) (Array.replicate O.n none)
      (by simp) (fun a ha => by simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ha])
    simp only at hf
    set own := (foldP (claimC O.n (tabC O).val D) (Array.replicate O.n none)
      (((O.H.sub x).map (fun y => (y, O.H.comp x y))).map (fun q => (q.1.val, q.2)))).val
    constructor
    · intro hv y hy z hz hne a hya hza
      have vy := (verifyC_val O.n (tabC O).val D own (y.val, O.H.comp x y)).mp
        (hv _ (List.mem_map.mpr ⟨(y, O.H.comp x y), List.mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩))
        (by rw [atomic_tab]; exact hna y a hya) a.val a.isLt ((hD y a.val).mpr ⟨a, rfl, hya⟩)
      have vz := (verifyC_val O.n (tabC O).val D own (z.val, O.H.comp x z)).mp
        (hv _ (List.mem_map.mpr ⟨(z, O.H.comp x z), List.mem_map.mpr ⟨z, hz, rfl⟩, rfl⟩))
        (by rw [atomic_tab]; exact hna z a hza) a.val a.isLt ((hD z a.val).mpr ⟨a, rfl, hza⟩)
      rw [vy] at vz
      exact hne (Option.some.inj vz)
    · intro hc p hp
      obtain ⟨⟨y, c⟩, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨y', hy', hyc⟩ := List.mem_map.mp hq
      simp only [Prod.mk.injEq] at hyc
      obtain ⟨rfl, rfl⟩ := hyc
      rw [verifyC_val]
      intro hat i hi hb
      obtain ⟨a, rfl, hya⟩ := (hD y' i).mp hb
      have hcl : Claims O D ((O.H.sub x).map (fun y => (y, O.H.comp x y))) a.val (y', O.H.comp x y') :=
        ⟨hq, by rw [← atomic_tab]; exact hat, hb⟩
      have hsome := (hf.2 a.val a.isLt).2 ⟨_, hcl⟩
      obtain ⟨c, hcv⟩ := Option.ne_none_iff_exists'.mp hsome
      obtain ⟨⟨z, c'⟩, ⟨hzq, -, hzb⟩, rfl⟩ := (hf.2 a.val a.isLt).1 c hcv
      obtain ⟨z', hz', hzc⟩ := List.mem_map.mp hzq
      simp only [Prod.mk.injEq] at hzc
      obtain ⟨rfl, rfl⟩ := hzc
      obtain ⟨a', ha', hza⟩ := (hD z' a.val).mp hzb
      have : a' = a := Fin.ext ha'
      subst this
      rw [hcv]
      by_contra hne
      exact hc y' hy' z' hz' (fun e => hne (by rw [e])) a' hya hza

/-- **Orthogonal disjointness by owners equals the printed clause** under a passing acyclicity
check, given the bitmaps. -/
theorem disjOwn_eq (t : Tab) (D : Array BM) (hD : ∀ y : Fin O.n, DescBM O (D.getD y.val #[]) y)
    (hA : O.H.acyclicCheck = true) :
    (disjOwnC O.n (tabC O).val (compTabC O t).val D).val = O.H.disjointSource := by
  unfold disjOwnC FinHigraph.disjointSource
  rw [natAllP_val, range_all_fin]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, decide_eq_true_iff]
  simp only [List.mem_finRange, true_implies]
  apply forall_congr'; intro x
  rw [ownCell_val O t D hD x]
  apply forall_congr'; intro y; apply imp_congr_right; intro _
  apply forall_congr'; intro z; apply imp_congr_right; intro _
  apply imp_congr_right; intro _
  simp only [FinHigraph.desc, O.H.mem_desc_iff hA]


/-! #### The count -/

theorem claimLoopC_work_le (n : Nat) (Dy : BM) (c : Nat) (own : Array (Option Nat)) :
    (claimLoopC n Dy c own).work ≤ 4 * n + 1 := by
  unfold claimLoopC
  refine le_trans (loopP_work_le_const _ 3 ?_ n own) (by omega)
  intro i s
  simp only [work_bind, rdP_work, opP_work, val_bind, rdP_val, opP_val]
  cases Dy[i]?.getD false <;> simp

theorem claimC_work_le (n : Nat) (t : Tab) (D : Array BM) (own : Array (Option Nat)) (p : Nat × Nat) :
    (claimC n t D own p).work ≤ 2 + (if t.atomic[p.1]?.getD false then 0 else 4 * n + 2) := by
  simp only [claimC, work_bind, rdP_work, opP_work, val_bind, rdP_val, opP_val]
  cases t.atomic[p.1]?.getD false
  · simp only [Bool.false_eq_true, ite_false, work_bind, rdP_work]
    have := claimLoopC_work_le n (rdP D p.1 #[]).val p.2 own
    omega
  · simp

theorem verifyC_work_le (n : Nat) (t : Tab) (D : Array BM) (own : Array (Option Nat)) (p : Nat × Nat) :
    (verifyC n t D own p).work ≤ 2 + (if t.atomic[p.1]?.getD false then 0 else 6 * n + 2) := by
  simp only [verifyC, work_bind, rdP_work, opP_work, val_bind, rdP_val, opP_val]
  cases t.atomic[p.1]?.getD false
  · simp only [Bool.false_eq_true, ite_false, work_bind, rdP_work]
    have key : ∀ Dy : BM, (natAllP (fun i => rdP Dy i false >>= fun b => opP b >>= fun b' =>
        if b' then rdP own i none >>= fun o => opP () >>= fun _ => opP (o == some p.2) else pure true) n).work ≤
        6 * n + 1 := fun Dy => by
      have := natAllP_work_le (fun i => rdP Dy i false >>= fun b => opP b >>= fun b' =>
        if b' then rdP own i none >>= fun o => opP () >>= fun _ => opP (o == some p.2) else pure true) 5 n
        (fun i _ => by
          simp only [work_bind, rdP_work, opP_work, val_bind, rdP_val, opP_val]
          cases Dy[i]?.getD false <;> simp)
      omega
    have := key (rdP D p.1 #[]).val
    omega
  · simp

/-- The count of one blob of the owner check. -/
def ownW (n : Nat) (t : Tab) (cx : List (Nat × Nat)) : Nat :=
  2 * cx.length + 3 + (if cx = [] then 0 else
    n + 3 + (cx.map (fun p => 6 + (if t.atomic[p.1]?.getD false then 0 else 10 * n + 4))).sum)

theorem ownCellC_work_le (n : Nat) (t : Tab) (ct : Array (List (Nat × Nat))) (D : Array BM) (x : Nat) :
    (ownCellC n t ct D x).work ≤ ownW n t (ct[x]?.getD []) := by
  unfold ownCellC ownW
  simp only [work_bind, rdP_work, opP_work, val_bind, rdP_val, opP_val]
  set cx := ct[x]?.getD []
  have h1 := twoLabelsC_work_le cx
  cases htwo : (twoLabelsC cx).val
  · simp only [Bool.false_eq_true, ite_false, work_pure]
    split <;> omega
  · simp only [ite_true, work_bind, allocP_work, val_bind, allocP_val]
    have hne : cx ≠ [] := by
      intro he; rw [he] at htwo; simp [twoLabelsC] at htwo
    simp only [hne, ite_false]
    have h2 := foldP_work_le_sum (claimC n t D) (fun p => 2 + (if t.atomic[p.1]?.getD false then 0 else 4 * n + 2))
      (fun b a => claimC_work_le n t D b a) (Array.replicate n none) cx
    have h3 := allP_work_le_sum (verifyC n t D (foldP (claimC n t D) (Array.replicate n none) cx).val) cx
    have h4 : (cx.map (fun p => (verifyC n t D (foldP (claimC n t D) (Array.replicate n none) cx).val p).work)).sum ≤
        (cx.map (fun p => 2 + (if t.atomic[p.1]?.getD false then 0 else 6 * n + 2))).sum :=
      List.sum_le_sum (fun p _ => verifyC_work_le n t D _ p)
    have e : (cx.map (fun p => 6 + (if t.atomic[p.1]?.getD false then 0 else 10 * n + 4))).sum =
        (cx.map (fun p => 2 + (if t.atomic[p.1]?.getD false then 0 else 4 * n + 2))).sum +
        (cx.map (fun p => 2 + (if t.atomic[p.1]?.getD false then 0 else 6 * n + 2))).sum + 2 * cx.length := by
      rw [← List.sum_map_add]
      have : (cx.map (fun p => 2 + (if t.atomic[p.1]?.getD false then 0 else 4 * n + 2) +
          (2 + (if t.atomic[p.1]?.getD false then 0 else 6 * n + 2)))).sum + 2 * cx.length =
          (cx.map (fun p => (2 + (if t.atomic[p.1]?.getD false then 0 else 4 * n + 2) +
          (2 + (if t.atomic[p.1]?.getD false then 0 else 6 * n + 2))) + 2)).sum := by
        rw [List.sum_map_add]; simp; ring
      rw [this]
      congr 1; apply List.map_congr_left; intro p _; split <;> omega
    omega

theorem disjOwnC_work_le (n : Nat) (t : Tab) (ct : Array (List (Nat × Nat))) (D : Array BM) :
    (disjOwnC n t ct D).work ≤ ((List.range n).map (fun x => ownW n t (ct[x]?.getD []))).sum + n + 1 := by
  have h1 := natAllP_work_le_sum (ownCellC n t ct D) n
  have h2 := sum_range_mono n (fun i => (ownCellC n t ct D i).work) (fun x => ownW n t (ct[x]?.getD []))
    (fun x _ => ownCellC_work_le n t ct D x)
  simp only [disjOwnC]
  omega

/-- **Derived count of the owner check** on the tabulated organization. -/
theorem disjOwnC_work_le_tab (t : Tab) (D : Array BM) :
    (disjOwnC O.n (tabC O).val (compTabC O t).val D).work ≤
      4 * O.n + 1 + 8 * subTOf O.n (tabC O).val + (O.n + 3) * naTOf O.n (tabC O).val +
        (10 * O.n + 4) * innerTOf O.n (tabC O).val := by
  have h0 := disjOwnC_work_le O.n (tabC O).val (compTabC O t).val D
  have hown : ∀ x : Nat, x < O.n → ownW O.n (tabC O).val ((compTabC O t).val[x]?.getD []) =
      3 + (8 * ((tabC O).val.sub[x]?.getD []).length + ((O.n + 3) *
        (if (tabC O).val.atomic[x]?.getD false then 0 else 1) +
        (10 * O.n + 4) * (((tabC O).val.sub[x]?.getD []).map
          (fun y => if (tabC O).val.atomic[y]?.getD false then 0 else 1)).sum)) := by
    intro x hx
    have hf := compTab_fst O t x
    have hl := compTab_len O t x
    unfold ownW
    rw [hl]
    have hs : ((compTabC O t).val[x]?.getD []).map (fun p => 6 + (if (tabC O).val.atomic[p.1]?.getD false then 0
        else 10 * O.n + 4)) = ((tabC O).val.sub[x]?.getD []).map (fun y => 6 + (if (tabC O).val.atomic[y]?.getD false
        then 0 else 10 * O.n + 4)) := by
      rw [← hf, List.map_map]; rfl
    have hsum : (((tabC O).val.sub[x]?.getD []).map (fun y => 6 + (if (tabC O).val.atomic[y]?.getD false then 0
        else 10 * O.n + 4))).sum = 6 * ((tabC O).val.sub[x]?.getD []).length + (10 * O.n + 4) *
        (((tabC O).val.sub[x]?.getD []).map (fun y => if (tabC O).val.atomic[y]?.getD false then 0 else 1)).sum := by
      rw [List.sum_map_add, ← List.sum_map_mul_left]
      congr 1
      · simp; ring
      · congr 1; apply List.map_congr_left; intro y _; split <;> simp
    have hat := atomic_tab O ⟨x, hx⟩
    have hsb := sub_tab O ⟨x, hx⟩
    have hce : ((compTabC O t).val[x]?.getD [] = []) ↔ (O.H.sub ⟨x, hx⟩).isEmpty = true := by
      rw [List.isEmpty_iff, ← List.map_eq_nil_iff (f := Prod.fst), hf, hsb, List.map_eq_nil_iff]
    rw [hs, hsum, hat]
    by_cases he : (O.H.sub ⟨x, hx⟩).isEmpty = true
    · have : (compTabC O t).val[x]?.getD [] = [] := hce.mpr he
      rw [hsb, List.isEmpty_iff.mp he] at *
      simp [this, he]
    · have : (compTabC O t).val[x]?.getD [] ≠ [] := fun h => he (hce.mp h)
      have he' : (O.H.sub ⟨x, hx⟩).isEmpty = false := by simpa using he
      simp only [this, ite_false, he', Bool.false_eq_true]
      ring
  have h1 := sum_range_mono O.n (fun x => ownW O.n (tabC O).val ((compTabC O t).val[x]?.getD []))
    (fun x => 3 + (8 * ((tabC O).val.sub[x]?.getD []).length + ((O.n + 3) *
        (if (tabC O).val.atomic[x]?.getD false then 0 else 1) +
        (10 * O.n + 4) * (((tabC O).val.sub[x]?.getD []).map
          (fun y => if (tabC O).val.atomic[y]?.getD false then 0 else 1)).sum)))
    (fun x hx => le_of_eq (hown x hx))
  simp only [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate, List.length_range,
    Nat.nsmul_eq_mul] at h1
  unfold naTOf innerTOf
  rw [subTOf_eq]
  nlinarith [h0, h1]


/-! ### Atomic disjointness by sorting -/

/-- The pairs `(bearer, blob)` of the atomic blobs: per blob a loop step, a read of its atomic flag
and a branch; for an atomic blob a read of its member list and one list step per member. -/
def atomPairsC (n : Nat) (t : Tab) : Costed (List (Nat × Nat)) :=
  loopP (fun x acc => rdP t.atomic x false >>= fun ax => opP ax >>= fun ax' =>
    if ax' then rdP t.mu x [] >>= fun mx => foldP (fun a b => pure ((b, x) :: a)) acc mx
    else pure acc) n []

/-- Merge of two lists sorted by bearer: per output cell a comparison and a list step. -/
def mergeC : List (Nat × Nat) → List (Nat × Nat) → Costed (List (Nat × Nat))
  | [], ys => ⟨ys, 1⟩
  | x :: xs, [] => ⟨x :: xs, 1⟩
  | x :: xs, y :: ys =>
    if x.1 ≤ y.1 then
      let r := mergeC xs (y :: ys)
      ⟨x :: r.val, r.work + 2⟩
    else
      let r := mergeC (x :: xs) ys
      ⟨y :: r.val, r.work + 2⟩
termination_by xs ys => xs.length + ys.length

/-- Split into the cells at even and at odd positions: one list step per cell. -/
def splitAltC : List (Nat × Nat) → Costed (List (Nat × Nat) × List (Nat × Nat))
  | [] => ⟨([], []), 1⟩
  | [a] => ⟨([a], []), 1⟩
  | a :: b :: l =>
    let r := splitAltC l
    ⟨(a :: r.val.1, b :: r.val.2), r.work + 2⟩

theorem splitAltC_len : ∀ l : List (Nat × Nat),
    (splitAltC l).val.1.length = (l.length + 1) / 2 ∧ (splitAltC l).val.2.length = l.length / 2
  | [] => by simp [splitAltC]
  | [a] => by simp [splitAltC]
  | a :: b :: l => by
    have := splitAltC_len l
    simp only [splitAltC, List.length_cons]
    omega

/-- **Merge sort by bearer** in model P. -/
def msortC (l : List (Nat × Nat)) : Costed (List (Nat × Nat)) :=
  match h : l with
  | [] => ⟨[], 1⟩
  | [a] => ⟨[a], 1⟩
  | a :: b :: rest =>
    let sp := splitAltC (a :: b :: rest)
    let x := msortC sp.val.1
    let y := msortC sp.val.2
    let m := mergeC x.val y.val
    ⟨m.val, sp.work + x.work + y.work + m.work + 1⟩
termination_by l.length
decreasing_by
  all_goals
    have := splitAltC_len (a :: b :: rest)
    simp only [List.length_cons] at this ⊢
    omega

/-- Adjacent cells with one bearer and two blobs?  Per pair two comparisons, a connective and a list
step. -/
def adjC : List (Nat × Nat) → Costed Bool
  | [] => ⟨true, 1⟩
  | [_] => ⟨true, 1⟩
  | a :: b :: l =>
    if (a.1 == b.1 && a.2 != b.2) = true then ⟨false, 4⟩
    else
      let r := adjC (b :: l)
      ⟨r.val, r.work + 4⟩

/-- **Atomic disjointness by sorting**: the pairs of the atomic blobs, sorted by bearer, have no two
adjacent cells with one bearer and two blobs. -/
def atomSortC (n : Nat) (t : Tab) : Costed Bool :=
  atomPairsC n t >>= fun ps => msortC ps >>= fun ss => adjC ss

/-! #### The value -/

/-- The bearer order used by the sort. -/
def keyLe (a b : Nat × Nat) : Bool := decide (a.1 ≤ b.1)

theorem mergeC_val : ∀ (xs ys : List (Nat × Nat)), (mergeC xs ys).val = List.merge xs ys keyLe
  | [], ys => by simp [mergeC]
  | x :: xs, [] => by simp [mergeC]
  | x :: xs, y :: ys => by
    rw [List.cons_merge_cons]
    unfold mergeC
    by_cases h : x.1 ≤ y.1
    · simp only [h, ite_true, keyLe, decide_true]
      rw [mergeC_val xs (y :: ys)]
    · simp only [h, ite_false, keyLe, decide_false, Bool.false_eq_true]
      rw [mergeC_val (x :: xs) ys]
termination_by xs ys => xs.length + ys.length

theorem mergeC_work_le : ∀ (xs ys : List (Nat × Nat)), (mergeC xs ys).work ≤ 2 * (xs.length + ys.length) + 1
  | [], ys => by simp [mergeC]
  | x :: xs, [] => by simp [mergeC]
  | x :: xs, y :: ys => by
    unfold mergeC
    by_cases h : x.1 ≤ y.1
    · simp only [h, ite_true, List.length_cons]
      have := mergeC_work_le xs (y :: ys)
      simp only [List.length_cons] at this
      omega
    · simp only [h, ite_false, List.length_cons]
      have := mergeC_work_le (x :: xs) ys
      simp only [List.length_cons] at this
      omega
termination_by xs ys => xs.length + ys.length

theorem splitAltC_perm : ∀ l : List (Nat × Nat), ((splitAltC l).val.1 ++ (splitAltC l).val.2).Perm l
  | [] => by simp [splitAltC]
  | [a] => by simp [splitAltC]
  | a :: b :: l => by
    have := splitAltC_perm l
    simp only [splitAltC, List.cons_append]
    refine List.Perm.cons a ?_
    exact (List.perm_middle).trans (List.Perm.cons b this)

theorem splitAltC_work : ∀ l : List (Nat × Nat), (splitAltC l).work ≤ l.length + 1
  | [] => by simp [splitAltC]
  | [a] => by simp [splitAltC]
  | a :: b :: l => by
    have := splitAltC_work l
    simp only [splitAltC, List.length_cons]
    omega

theorem keyLe_trans : ∀ (a b c : Nat × Nat), keyLe a b = true → keyLe b c = true → keyLe a c = true := by
  intro a b c h1 h2; simp only [keyLe, decide_eq_true_eq] at *; omega

theorem keyLe_total : ∀ (a b : Nat × Nat), (keyLe a b || keyLe b a) = true := by
  intro a b; simp only [keyLe, Bool.or_eq_true, decide_eq_true_eq]; omega

theorem msortC_spec : ∀ (m : Nat) (l : List (Nat × Nat)), l.length ≤ m →
    (msortC l).val.Perm l ∧ (msortC l).val.Pairwise (fun a b => keyLe a b = true)
  | 0, l, hl => by
    match l, hl with
    | [], _ => simp [msortC]
  | m + 1, l, hl => by
    match l, hl with
    | [], _ => simp [msortC]
    | [a], _ => simp [msortC]
    | a :: b :: rest, hl =>
      rw [msortC]
      have hlen := splitAltC_len (a :: b :: rest)
      simp only [List.length_cons] at hlen hl
      have h1 := msortC_spec m (splitAltC (a :: b :: rest)).val.1 (by omega)
      have h2 := msortC_spec m (splitAltC (a :: b :: rest)).val.2 (by omega)
      simp only
      rw [mergeC_val]
      refine ⟨?_, List.pairwise_merge keyLe_trans keyLe_total _ _ h1.2 h2.2⟩
      exact (List.merge_perm_append keyLe).trans ((List.Perm.append h1.1 h2.1).trans
        (splitAltC_perm (a :: b :: rest)))

theorem msortC_work_pos : ∀ (k : Nat) (l : List (Nat × Nat)), l ≠ [] → l.length ≤ 2 ^ k →
    (msortC l).work + 3 ≤ (3 * k + 4) * l.length
  | k, [], h, _ => absurd rfl h
  | k, [a], _, _ => by simp [msortC]
  | 0, a :: b :: rest, _, hl => by simp at hl
  | k + 1, a :: b :: rest, _, hl => by
    rw [msortC]
    have hlen := splitAltC_len (a :: b :: rest)
    simp only [List.length_cons] at hlen hl
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    have ne1 : (splitAltC (a :: b :: rest)).val.1 ≠ [] := by
      intro h; have := hlen.1; rw [h] at this; simp at this; omega
    have ne2 : (splitAltC (a :: b :: rest)).val.2 ≠ [] := by
      intro h; have := hlen.2; rw [h] at this; simp at this; omega
    have h1 := msortC_work_pos k (splitAltC (a :: b :: rest)).val.1 ne1 (by omega)
    have h2 := msortC_work_pos k (splitAltC (a :: b :: rest)).val.2 ne2 (by omega)
    have hs := splitAltC_work (a :: b :: rest)
    have hm := mergeC_work_le (msortC (splitAltC (a :: b :: rest)).val.1).val
      (msortC (splitAltC (a :: b :: rest)).val.2).val
    have p1 := (msortC_spec ((splitAltC (a :: b :: rest)).val.1.length) _ le_rfl).1.length_eq
    have p2 := (msortC_spec ((splitAltC (a :: b :: rest)).val.2.length) _ le_rfl).1.length_eq
    simp only [List.length_cons] at hs ⊢
    rw [p1, p2, hlen.1, hlen.2] at hm
    rw [hlen.1] at h1
    rw [hlen.2] at h2
    have e : (rest.length + 1 + 1 + 1) / 2 + (rest.length + 1 + 1) / 2 = rest.length + 2 := by omega
    have e2 : (3 * k + 4) * ((rest.length + 1 + 1 + 1) / 2) + (3 * k + 4) * ((rest.length + 1 + 1) / 2) =
        (3 * k + 4) * (rest.length + 2) := by rw [← Nat.mul_add, e]
    have e3 : (3 * (k + 1) + 4) * (rest.length + 1 + 1) = (3 * k + 4) * (rest.length + 2) + 3 * (rest.length + 2) := by
      ring
    omega

/-- **The count of the sort**: `(3k + 4)·m + 1` for a list of length `m ≤ 2^k`. -/
theorem msortC_work_le (k : Nat) (l : List (Nat × Nat)) (hl : l.length ≤ 2 ^ k) :
    (msortC l).work ≤ (3 * k + 4) * l.length + 1 := by
  by_cases h : l = []
  · subst h; simp [msortC]
  · have := msortC_work_pos k l h hl; omega

/-- Any two cells with one bearer have one blob. -/
def Compat (l : List (Nat × Nat)) : Prop := ∀ p ∈ l, ∀ q ∈ l, p.1 = q.1 → p.2 = q.2

theorem adjC_val : ∀ l : List (Nat × Nat), l.Pairwise (fun a b => keyLe a b = true) →
    ((adjC l).val = true ↔ Compat l)
  | [], _ => by simp [adjC, Compat]
  | [a], _ => by
    simp only [adjC, Compat, List.mem_singleton, true_iff]
    rintro p rfl q rfl _; rfl
  | a :: b :: l, hs => by
    have hs' := hs.of_cons
    have ha : ∀ q ∈ b :: l, a.1 ≤ q.1 := fun q hq => by
      have := List.rel_of_pairwise_cons hs hq; simpa [keyLe] using this
    have hb : ∀ q ∈ l, b.1 ≤ q.1 := fun q hq => by
      have := List.rel_of_pairwise_cons hs' hq; simpa [keyLe] using this
    unfold adjC
    by_cases hbad : (a.1 == b.1 && a.2 != b.2) = true
    · simp only [hbad, ite_true, Bool.false_eq_true, false_iff]
      intro hc
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hbad
      exact hbad.2 (hc a (by simp) b (by simp) hbad.1)
    · simp only [hbad, Bool.false_eq_true, ite_false]
      rw [adjC_val (b :: l) hs']
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_and, not_not] at hbad
      constructor
      · intro hc p hp q hq hpq
        have key : ∀ q ∈ b :: l, a.1 = q.1 → a.2 = q.2 := by
          intro q hq haq
          have hab : a.1 = b.1 := by
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact haq
            · have := ha b (by simp); have := hb q hq'; omega
          rw [hbad hab]
          exact hc b (by simp) q hq (by rw [← hab, haq])
        rcases List.mem_cons.mp hp with rfl | hp'
        · rcases List.mem_cons.mp hq with rfl | hq'
          · rfl
          · exact key q hq' hpq
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact (key p hp' hpq.symm).symm
          · exact hc p hp' q hq' hpq
      · intro hc p hp q hq hpq
        exact hc p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq) hpq

theorem adjC_work_le : ∀ l : List (Nat × Nat), (adjC l).work ≤ 4 * l.length + 1
  | [] => by simp [adjC]
  | [a] => by simp [adjC]
  | a :: b :: l => by
    have := adjC_work_le (b :: l)
    unfold adjC
    split
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons] at this ⊢; omega

theorem atomPairs_mem (O : Org) (b x : Nat) :
    (b, x) ∈ (atomPairsC O.n (tabC O).val).val ↔ ∃ hx : x < O.n, (O.H.sub ⟨x, hx⟩) = [] ∧ b ∈ O.μ ⟨x, hx⟩ := by
  have := loopP_inv (fun x acc => rdP (tabC O).val.atomic x false >>= fun ax => opP ax >>= fun ax' =>
      if ax' then rdP (tabC O).val.mu x [] >>= fun mx => foldP (fun a b => pure ((b, x) :: a)) acc mx
      else pure acc)
    (fun i acc => i ≤ O.n → ∀ b x, (b, x) ∈ acc ↔ ∃ hx : x < i, ∃ hxn : x < O.n,
      (O.H.sub ⟨x, hxn⟩) = [] ∧ b ∈ O.μ ⟨x, hxn⟩)
    (by
      intro i acc hP hi b x
      have ih := hP (by omega)
      have hat := atomic_tab O ⟨i, by omega⟩
      have hmu : (tabC O).val.mu[i]?.getD [] = O.μ ⟨i, by omega⟩ := by
        have := tab_mu O ⟨i, by omega⟩; rwa [Array.getD_eq_getD_getElem?] at this
      simp only [val_bind, rdP_val, opP_val] at hat ⊢
      have hfold : ∀ (l : List Nat) (acc : List (Nat × Nat)),
          (b, x) ∈ (foldP (fun a b => pure ((b, i) :: a)) acc l).val ↔ (b, x) ∈ acc ∨ (x = i ∧ b ∈ l) := by
        intro l
        induction l with
        | nil => intro acc; simp [foldP]
        | cons c l ih' =>
          intro acc
          rw [foldP_eq, foldlC, ← foldP_eq, ih']
          simp only [val_pure, List.mem_cons, Prod.mk.injEq, List.mem_cons]
          constructor
          · rintro ((⟨rfl, rfl⟩ | h) | ⟨rfl, h⟩)
            · exact .inr ⟨rfl, .inl rfl⟩
            · exact .inl h
            · exact .inr ⟨rfl, .inr h⟩
          · rintro (h | ⟨rfl, rfl | h⟩)
            · exact .inl (.inr h)
            · exact .inl (.inl ⟨rfl, rfl⟩)
            · exact .inr ⟨rfl, h⟩
      rw [hat]
      cases hsi : (O.H.sub ⟨i, by omega⟩).isEmpty
      · simp only [Bool.false_eq_true, ite_false, val_pure, ih]
        constructor
        · rintro ⟨hx, hxn, h⟩; exact ⟨by omega, hxn, h⟩
        · rintro ⟨hx, hxn, h⟩
          refine ⟨?_, hxn, h⟩
          by_contra hne
          have : x = i := by omega
          subst this
          rw [List.isEmpty_iff.mpr h.1] at hsi; cases hsi
      · simp only [ite_true, val_bind, rdP_val, hmu, hfold, ih]
        constructor
        · rintro (⟨hx, hxn, h⟩ | ⟨rfl, hb⟩)
          · exact ⟨by omega, hxn, h⟩
          · exact ⟨by omega, by omega, List.isEmpty_iff.mp hsi, hb⟩
        · rintro ⟨hx, hxn, h⟩
          by_cases hxi : x = i
          · subst hxi; exact .inr ⟨rfl, h.2⟩
          · exact .inl ⟨by omega, hxn, h⟩)
    O.n [] (fun _ b x => by simp)
  unfold atomPairsC
  rw [this le_rfl b x]
  constructor
  · rintro ⟨_, hxn, h⟩; exact ⟨hxn, h⟩
  · rintro ⟨hxn, h⟩; exact ⟨hxn, hxn, h⟩

/-- **Atomic disjointness by sorting equals the atomic clause of `Org.wellFormed`.** -/
theorem atomSort_eq (O : Org) : (atomSortC O.n (tabC O).val).val = atomB O := by
  simp only [atomSortC, val_bind]
  have hsp := msortC_spec _ (atomPairsC O.n (tabC O).val).val le_rfl
  apply Bool.eq_iff_iff.mpr
  rw [adjC_val _ hsp.2]
  have hc : Compat (msortC (atomPairsC O.n (tabC O).val).val).val ↔ Compat (atomPairsC O.n (tabC O).val).val := by
    unfold Compat; simp only [hsp.1.mem_iff]
  rw [hc]
  unfold atomB
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, List.contains_iff_mem, decide_eq_true_eq]
  constructor
  · intro hc x y
    by_cases hxy : x = y
    · exact .inl (.inl (.inl hxy))
    by_cases hx : O.H.sub x = []
    · by_cases hy : O.H.sub y = []
      · right
        intro b hbx
        cases hcb : (O.μ y).contains b
        · rfl
        · exfalso
          have hby : b ∈ O.μ y := List.contains_iff_mem.mp hcb
          have := hc (b, x.val) ((atomPairs_mem O b x.val).mpr ⟨x.isLt, hx, hbx⟩) (b, y.val)
            ((atomPairs_mem O b y.val).mpr ⟨y.isLt, hy, hby⟩) rfl
          exact hxy (Fin.ext this)
      · exact .inl (.inr hy)
    · exact .inl (.inl (.inr hx))
  · intro h p hp q hq hpq
    obtain ⟨b, x⟩ := p
    obtain ⟨b', y⟩ := q
    simp only at hpq ⊢
    subst hpq
    obtain ⟨hxn, hx, hbx⟩ := (atomPairs_mem O b x).mp hp
    obtain ⟨hyn, hy, hby⟩ := (atomPairs_mem O b y).mp hq
    rcases h ⟨x, hxn⟩ ⟨y, hyn⟩ with ((h1 | h1) | h1) | h1
    · exact congrArg Fin.val h1
    · exact absurd hx h1
    · exact absurd hy h1
    · exfalso
      have h2 := h1 b hbx
      rw [List.contains_iff_mem.mpr hby] at h2
      cases h2


/-! #### The count -/

/-- Total length of the tabulated member lists. -/
def muTOf (n : Nat) (t : Tab) : Nat := ((List.range n).map (fun x => (t.mu[x]?.getD []).length)).sum

theorem foldP_cons_len (x : Nat) : ∀ (mx : List Nat) (acc : List (Nat × Nat)),
    (foldP (fun a b => (pure ((b, x) :: a) : Costed (List (Nat × Nat)))) acc mx).val.length = acc.length + mx.length ∧
    (foldP (fun a b => (pure ((b, x) :: a) : Costed (List (Nat × Nat)))) acc mx).work = mx.length + 1
  | [], acc => by simp [foldP]
  | b :: mx, acc => by
    rw [foldP_eq, foldlC, ← foldP_eq]
    have := foldP_cons_len x mx ((b, x) :: acc)
    simp only [val_pure, work_pure, List.length_cons] at this ⊢
    omega

theorem atomPairsC_len (n : Nat) (t : Tab) : (atomPairsC n t).val.length ≤ muTOf n t := by
  have := loopP_inv (fun x acc => rdP t.atomic x false >>= fun ax => opP ax >>= fun ax' =>
      if ax' then rdP t.mu x [] >>= fun mx => foldP (fun a b => pure ((b, x) :: a)) acc mx
      else pure acc)
    (fun i acc => acc.length ≤ ((List.range i).map (fun x => (t.mu[x]?.getD []).length)).sum)
    (by
      intro i acc hP
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [val_bind, rdP_val, opP_val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      cases t.atomic[i]?.getD false
      · simp only [Bool.false_eq_true, ite_false, val_pure]; omega
      · simp only [ite_true, val_bind, rdP_val]
        rw [(foldP_cons_len i _ acc).1]; omega)
    n [] (by simp)
  exact this

theorem atomPairsC_work_le (n : Nat) (t : Tab) : (atomPairsC n t).work ≤ 5 * n + 1 + muTOf n t := by
  have h := loopP_work_le (fun x acc => rdP t.atomic x false >>= fun ax => opP ax >>= fun ax' =>
      if ax' then rdP t.mu x [] >>= fun mx => foldP (fun a b => pure ((b, x) :: a)) acc mx
      else pure acc)
    (fun x => 4 + (t.mu[x]?.getD []).length)
    (by
      intro x acc
      simp only [work_bind, rdP_work, opP_work, val_bind, rdP_val, opP_val]
      cases t.atomic[x]?.getD false
      · simp only [Bool.false_eq_true, ite_false, work_pure]; omega
      · simp only [ite_true, work_bind, rdP_work, rdP_val]
        rw [(foldP_cons_len x _ acc).2]; omega)
    n []
  rw [List.sum_map_add] at h
  have e : ((List.range n).map (fun _ => 4)).sum = 4 * n := by simp; ring
  unfold atomPairsC muTOf
  omega

theorem log2_le_self (T : Nat) : Nat.log2 T ≤ T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · have h1 := Nat.log2_self_le (Nat.pos_iff_ne_zero.mp hT)
    have h2 := Nat.lt_two_pow_self (n := Nat.log2 T)
    omega

/-- **Derived count of atomic disjointness by sorting**: linear in the blobs, `T log T` in the
total member count `T`. -/
theorem atomSortC_work_le (n : Nat) (t : Tab) :
    (atomSortC n t).work ≤ 5 * n + 3 + (3 * Nat.log2 (muTOf n t) + 12) * muTOf n t := by
  set T := muTOf n t
  have h1 := atomPairsC_work_le n t
  have hl := atomPairsC_len n t
  have hk : (atomPairsC n t).val.length ≤ 2 ^ (Nat.log2 T + 1) :=
    le_trans hl (Nat.le_of_lt Nat.lt_log2_self)
  have h2 := msortC_work_le (Nat.log2 T + 1) _ hk
  have hp := (msortC_spec _ (atomPairsC n t).val le_rfl).1.length_eq
  have h3 := adjC_work_le (msortC (atomPairsC n t).val).val
  rw [hp] at h3
  simp only [atomSortC, work_bind, val_bind]
  have e1 : (3 * (Nat.log2 T + 1) + 4) * (atomPairsC n t).val.length ≤ (3 * (Nat.log2 T + 1) + 4) * T :=
    Nat.mul_le_mul_left _ hl
  have e2 : (3 * Nat.log2 T + 12) * T = (3 * (Nat.log2 T + 1) + 4) * T + 5 * T := by ring
  omega

/-! ### Index order: a one-pass certificate -/

/-- Does every containment pair go up in index (`up`: each child after its parent) or down (each
child before its parent)?  Per blob a loop step and a read of its children; per child a list step
and a comparison. -/
def orderedC (n : Nat) (t : Tab) (up : Bool) : Costed Bool :=
  natAllP (fun x => rdP t.sub x [] >>= fun ch =>
    allP (fun y => opP (if up then decide (x < y) else decide (y < x))) ch) n

/-- The step at which a blob is processed by the one-pass build. -/
def posOf (n : Nat) (up : Bool) (x : Nat) : Nat := if up then n - 1 - x else x

/-- One step of the one-pass build: the blob of this step (two word operations), its bitmap, and
its write. -/
def passStepC (n : Nat) (t : Tab) (up : Bool) (i : Nat) (D : Array BM) : Costed (Array BM) :=
  opP (n - 1) >>= fun m => opP (if up then m - i else i) >>= fun x =>
    buildDescC n t D x >>= fun b => setP D x b

/-- **Descendant bitmaps in one pass** for an organization in index order: children first (from the
last blob down when every child comes after its parent, from the first up otherwise). -/
def passC (n : Nat) (t : Tab) (up : Bool) : Costed (Array BM) :=
  allocP (Array.replicate n #[]) n >>= fun D0 => loopP (passStepC n t up) n D0

/-- No blob has children with two labels: per blob a loop step, a read of its labelled children,
the two-label test and a negation. -/
def unpartedC (n : Nat) (ct : Array (List (Nat × Nat))) : Costed Bool :=
  natAllP (fun x => rdP ct x [] >>= fun cx => twoLabelsC cx >>= fun two => opP (!two)) n

/-! #### The value -/

theorem orderedC_val (n : Nat) (t : Tab) (up : Bool) :
    (orderedC n t up).val = true ↔
      ∀ x, x < n → ∀ y ∈ t.sub[x]?.getD [], (if up then x < y else y < x) := by
  simp only [orderedC, natAllP_val, List.all_eq_true, List.mem_range, val_bind, rdP_val, allP_val, opP_val]
  apply forall_congr'; intro x; apply imp_congr_right; intro _
  apply forall_congr'; intro y; apply imp_congr_right; intro _
  cases up <;> simp

/-- The index order is a rank certificate. -/
theorem acyclic_of_ordered (up : Bool) (h : (orderedC O.n (tabC O).val up).val = true) :
    O.H.acyclicCheck = true := by
  rw [orderedC_val] at h
  apply O.H.check_of_acyclic
  apply O.H.acyclic_of_rank (r := fun x => if up then O.n - x.val else x.val)
  intro x y hy
  have := h x.val x.isLt y.val (by rw [sub_tab O x]; exact List.mem_map.mpr ⟨y, hy, rfl⟩)
  have := y.isLt
  cases up <;> simp only [ite_true, ite_false, Bool.false_eq_true] at this ⊢ <;> omega

theorem posOf_lt (n : Nat) (up : Bool) (x : Nat) (hx : x < n) : posOf n up x < n := by
  unfold posOf; split <;> omega

theorem posOf_eq_iff (n : Nat) (up : Bool) (x i : Nat) (hx : x < n) (hi : i < n) :
    posOf n up x = i ↔ (if up then n - 1 - i else i) = x := by
  unfold posOf; cases up
  · simp only [Bool.false_eq_true, ite_false]; omega
  · simp only [ite_true]; omega

theorem pos_child (up : Bool) (h : (orderedC O.n (tabC O).val up).val = true) (x : Fin O.n) (y : Fin O.n)
    (hy : y ∈ O.H.sub x) : posOf O.n up y.val < posOf O.n up x.val := by
  rw [orderedC_val] at h
  have := h x.val x.isLt y.val (by rw [sub_tab O x]; exact List.mem_map.mpr ⟨y, hy, rfl⟩)
  have := y.isLt
  unfold posOf
  cases up <;> simp only [ite_true, ite_false, Bool.false_eq_true] at this ⊢ <;> omega

/-- **The one-pass bitmaps are `σ⁺`** for an organization in index order. -/
theorem pass_ok (up : Bool) (h : (orderedC O.n (tabC O).val up).val = true) (x : Fin O.n) :
    DescBM O ((passC O.n (tabC O).val up).val.getD x.val #[]) x := by
  simp only [passC, val_bind, allocP_val]
  have := loopP_inv (passStepC O.n (tabC O).val up)
    (fun i D => i ≤ O.n → D.size = O.n ∧ ∀ x : Fin O.n, posOf O.n up x.val < i → DescBM O (D.getD x.val #[]) x)
    (by
      intro i D hP hi
      obtain ⟨hs, hD⟩ := hP (by omega)
      have hxi : (if up then O.n - 1 - i else i) < O.n := by split <;> omega
      set xi : Fin O.n := ⟨if up then O.n - 1 - i else i, hxi⟩
      have hpos : posOf O.n up xi.val = i := by
        simp only [xi, posOf]; split <;> omega
      have hb := buildDesc_ok O D xi (fun y hy => hD y (by have := pos_child O up h xi y hy; omega))
      simp only [passStepC, val_bind, opP_val, setP_val]
      refine ⟨by simp [hs], fun x hx => ?_⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      by_cases hxx : (if up then O.n - 1 - i else i) = x.val
      · have hx' : x = xi := Fin.ext hxx.symm
        rw [ite_eq_left_of_eq_true _ _ (eq_true hxx), hs, ite_eq_left_of_eq_true _ _ (eq_true hxi), Option.getD_some, hx']
        exact hb
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxx), ← Array.getD_eq_getD_getElem?]
        apply hD x
        by_contra hge
        have : posOf O.n up x.val = i := by omega
        exact hxx ((posOf_eq_iff O.n up x.val i x.isLt (by omega)).mp this))
    O.n (Array.replicate O.n #[]) (fun _ => ⟨by simp, fun x hx => by omega⟩)
  exact (this le_rfl).2 x (posOf_lt O.n up x.val x.isLt)

theorem unparted_val (t : Tab) :
    (unpartedC O.n (compTabC O t).val).val = true ↔
      ∀ x : Fin O.n, ∀ y ∈ O.H.sub x, ∀ z ∈ O.H.sub x, O.H.comp x y = O.H.comp x z := by
  simp only [unpartedC, natAllP_val, List.all_eq_true, List.mem_range, val_bind, rdP_val, opP_val,
    Bool.not_eq_true']
  constructor
  · intro h x y hy z hz
    have := h x.val x.isLt
    rw [compTab_get O t x] at this
    by_contra hne
    have h2 : (twoLabelsC ((O.H.sub x).map (fun y => (y.val, O.H.comp x y)))).val = true :=
      (twoLabelsC_val _).mpr ⟨(y.val, O.H.comp x y), List.mem_map.mpr ⟨y, hy, rfl⟩, (z.val, O.H.comp x z),
        List.mem_map.mpr ⟨z, hz, rfl⟩, hne⟩
    rw [h2] at this; cases this
  · intro h x hx
    rw [compTab_get O t ⟨x, hx⟩]
    cases h2 : (twoLabelsC ((O.H.sub ⟨x, hx⟩).map (fun y => (y.val, O.H.comp ⟨x, hx⟩ y)))).val
    · rfl
    · exfalso
      obtain ⟨p, hp, q, hq, hne⟩ := (twoLabelsC_val _).mp h2
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
      exact hne (h ⟨x, hx⟩ y hy z hz)

theorem disjointSource_of_unparted (t : Tab) (h : (unpartedC O.n (compTabC O t).val).val = true) :
    O.H.disjointSource = true := by
  rw [unparted_val] at h
  simp only [FinHigraph.disjointSource, decide_eq_true_eq]
  intro x y hy z hz hne
  exact absurd (h x y hy z hz) hne

/-! #### The count -/

theorem orderedC_work_le (n : Nat) (t : Tab) (up : Bool) :
    (orderedC n t up).work ≤ 3 * n + 1 + 2 * subTOf n t := by
  have h1 := natAllP_work_le_sum (fun x => rdP t.sub x [] >>= fun ch =>
    allP (fun y => opP (if up then decide (x < y) else decide (y < x))) ch) n
  have h2 := sum_range_mono n (fun x => (rdP t.sub x [] >>= fun ch =>
      allP (fun y => opP (if up then decide (x < y) else decide (y < x))) ch).work)
    (fun x => 2 * (t.sub[x]?.getD []).length + 2) (fun x _ => by
      simp only [work_bind, rdP_work, rdP_val]
      have := allP_work_le (fun y => opP (if up then decide (x < y) else decide (y < x))) 1
        (t.sub[x]?.getD []) (fun _ _ => by simp)
      omega)
  rw [sum_range_affine] at h2
  rw [subTOf_eq]
  simp only [orderedC]
  omega

theorem sum_range_reflect' : ∀ (n : Nat) (f : Nat → Nat),
    ((List.range n).map (fun i => f (n - 1 - i))).sum = ((List.range n).map f).sum
  | 0, f => rfl
  | n + 1, f => by
    have ih := sum_range_reflect' n f
    have l1 : ((List.range (n + 1)).map (fun i => f (n + 1 - 1 - i))).sum =
        f n + ((List.range n).map (fun i => f (n - 1 - i))).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      congr 1
      congr 1; apply List.map_congr_left; intro i _
      simp only [Function.comp_apply]; congr 1; omega
    have l2 : ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
      rw [List.range_succ, List.map_append, List.sum_append]; simp
    rw [l1, l2, ih]; omega

theorem passC_work_le (n : Nat) (t : Tab) (up : Bool) :
    (passC n t up).work ≤ 7 * n + 2 + (n + 3) * naTOf n t + 4 * subTOf n t + (4 * n + 2) * innerTOf n t := by
  simp only [passC, work_bind, allocP_work, val_bind, allocP_val]
  have h1 := loopP_work_le (passStepC n t up) (fun i => 3 + buildW n t (posOf n up i))
    (by
      intro i D
      simp only [passStepC, work_bind, opP_work, val_bind, opP_val, setP_work]
      have : (buildDescC n t D (if up then n - 1 - i else i)).work ≤ buildW n t (posOf n up i) :=
        buildDescC_work_le n t D (posOf n up i)
      omega)
    n (Array.replicate n #[])
  have h2 : ((List.range n).map (fun i => buildW n t (posOf n up i))).sum =
      ((List.range n).map (fun x => buildW n t x)).sum := by
    cases up
    · rfl
    · simp only [posOf, ite_true]; exact sum_range_reflect' n (buildW n t)
  have h3 := sum_buildW_le n t
  have hsplit : ((List.range n).map (fun i => 3 + buildW n t (posOf n up i))).sum =
      3 * n + ((List.range n).map (fun i => buildW n t (posOf n up i))).sum := by
    rw [List.sum_map_add]; simp; ring
  have e2 : ((List.range n).map (fun x => buildW n t x + 1)).sum = ((List.range n).map (fun x => buildW n t x)).sum + n := by
    rw [List.sum_map_add]; simp
  omega

theorem unpartedC_work_le (n : Nat) (ct : Array (List (Nat × Nat))) :
    (unpartedC n ct).work ≤ 4 * n + 1 + 2 * ctT n ct := by
  have h1 := natAllP_work_le_sum (fun x => rdP ct x [] >>= fun cx => twoLabelsC cx >>= fun two => opP (!two)) n
  have h2 := sum_range_mono n (fun x => (rdP ct x [] >>= fun cx => twoLabelsC cx >>= fun two => opP (!two)).work)
    (fun x => 2 * (ct[x]?.getD []).length + 3) (fun x _ => by
      simp only [work_bind, rdP_work, rdP_val, opP_work]
      have := twoLabelsC_work_le (ct[x]?.getD [])
      omega)
  rw [sum_range_affine] at h2
  simp only [unpartedC, ctT]
  omega


/-! ### The counted validity check -/

/-- **Acyclicity and orthogonal disjointness.**  An organization in index order is cycle-free and its
bitmaps take one pass; otherwise the height rounds decide acyclicity (`none`: a σ-cycle) and the
bitmaps are built by levels.  When no blob has children with two labels the clause holds without
bitmaps.  Each branch on a computed Boolean or `Option` is one word operation. -/
def acycDisjC (n : Nat) (t : Tab) (ct : Array (List (Nat × Nat))) (up dn un : Bool) : Costed Bool :=
  opP (up || dn) >>= fun ord =>
    if ord then
      opP un >>= fun u => if u then pure true else passC n t up >>= fun D => disjOwnC n t ct D
    else heightsUntilC n t >>= fun hs => opP () >>= fun _ => match hs with
      | none => pure false
      | some r => opP un >>= fun u => if u then pure true else
          descLevelsC n t r >>= fun D => disjOwnC n t ct D

/-- **The organization conjuncts of the validity check** (model P): index order or stable heights
decide acyclicity, bitmaps (one pass or by levels, only when some blob has children with two labels)
and owners decide orthogonal disjointness, sorting decides atomic disjointness.  They read the
organization alone. -/
def orgOKC (O : Org) (t : Tab) : Costed Bool :=
  let ct := compTabC O t
  let up := orderedC O.n t true
  let dn := orderedC O.n t false
  let un := unpartedC O.n ct.val
  let ad := acycDisjC O.n t ct.val up.val dn.val un.val
  let m := atomSortC O.n t
  -- one conjunction
  ⟨ad.val && m.val, ct.work + up.work + dn.work + un.work + ad.work + m.work + 1⟩

theorem acycDisj_val (O : Org) :
    (acycDisjC O.n (tabC O).val (compTabC O (tabC O).val).val (orderedC O.n (tabC O).val true).val
      (orderedC O.n (tabC O).val false).val (unpartedC O.n (compTabC O (tabC O).val).val).val).val =
      (O.H.acyclicCheck && O.H.disjointSource) := by
  set up := (orderedC O.n (tabC O).val true).val with hup
  set dn := (orderedC O.n (tabC O).val false).val with hdn
  set un := (unpartedC O.n (compTabC O (tabC O).val).val).val with hun
  unfold acycDisjC
  simp only [val_bind, opP_val]
  by_cases hord : (up || dn) = true
  · simp only [hord, ite_true, val_bind, opP_val]
    have hA : O.H.acyclicCheck = true := by
      rcases Bool.or_eq_true_iff.mp hord with h | h
      · rw [hup] at h; exact acyclic_of_ordered O true h
      · rw [hdn] at h; exact acyclic_of_ordered O false h
    rw [hA, Bool.true_and]
    cases hu : un
    · simp only [Bool.false_eq_true, ite_false, val_bind]
      have hpass : (orderedC O.n (tabC O).val up).val = true := by
        cases hu' : up
        · have : dn = true := by rw [hu'] at hord; simpa using hord
          rw [hdn] at this; exact this
        · rw [hup] at hu'; exact hu'
      exact disjOwn_eq O (tabC O).val _ (pass_ok O up hpass) hA
    · simp only [ite_true, val_pure]
      exact (disjointSource_of_unparted O (tabC O).val hu).symm
  · simp only [Bool.not_eq_true] at hord
    simp only [hord, Bool.false_eq_true, ite_false, val_bind, opP_val]
    have hsome := heightsUntil_isSome O
    have hrk := @heightsUntil_rankOK O
    cases hh : (heightsUntilC O.n (tabC O).val).val with
    | none =>
      rw [hh] at hsome
      simp only [Option.isSome_none] at hsome
      simp [← hsome]
    | some r =>
      rw [hh] at hsome
      simp only [Option.isSome_some] at hsome
      rw [← hsome, Bool.true_and]
      simp only [val_bind, opP_val]
      cases hu : un
      · simp only [Bool.false_eq_true, ite_false, val_bind]
        exact disjOwn_eq O (tabC O).val _ (descLevels_ok O r (hrk hh)) hsome.symm
      · simp only [ite_true, val_pure]
        exact (disjointSource_of_unparted O (tabC O).val hu).symm

/-- **The organization conjuncts are `Org.wellFormed`.** -/
theorem orgOKC_val (O : Org) : (orgOKC O (tabC O).val).val = O.wellFormed := by
  simp only [orgOKC, acycDisj_val, atomSort_eq, Org.wellFormed]
  rfl

/-! #### The count -/

/-- Is the organization in index order (every child after its parent, or every child before it)? -/
def ordOf (O : Org) : Bool := (orderedC O.n (tabC O).val true).val || (orderedC O.n (tabC O).val false).val

/-- Has no blob children with two labels? -/
def unOf (O : Org) : Bool := (unpartedC O.n (compTabC O (tabC O).val).val).val

theorem ordOf_iff (O : Org) : ordOf O = true ↔
    (∀ x : Fin O.n, ∀ y ∈ O.H.sub x, x.val < y.val) ∨ (∀ x : Fin O.n, ∀ y ∈ O.H.sub x, y.val < x.val) := by
  unfold ordOf
  rw [Bool.or_eq_true_iff, orderedC_val, orderedC_val]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have key : ∀ (P : Nat → Nat → Prop), (∀ x, x < O.n → ∀ y ∈ (tabC O).val.sub[x]?.getD [], P x y) ↔
      (∀ x : Fin O.n, ∀ y ∈ O.H.sub x, P x.val y.val) := by
    intro P
    constructor
    · intro h x y hy; exact h x.val x.isLt y.val (by rw [sub_tab O x]; exact List.mem_map.mpr ⟨y, hy, rfl⟩)
    · intro h x hx y hy
      rw [sub_tab O ⟨x, hx⟩] at hy
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
      exact h ⟨x, hx⟩ y' hy'
  rw [key (fun x y => x < y), key (fun x y => y < x)]

theorem unOf_iff (O : Org) : unOf O = true ↔
    ∀ x : Fin O.n, ∀ y ∈ O.H.sub x, ∀ z ∈ O.H.sub x, O.H.comp x y = O.H.comp x z :=
  unparted_val O (tabC O).val

theorem acycDisjC_work_le (O : Org) :
    (acycDisjC O.n (tabC O).val (compTabC O (tabC O).val).val (orderedC O.n (tabC O).val true).val
      (orderedC O.n (tabC O).val false).val (unpartedC O.n (compTabC O (tabC O).val).val).val).work ≤
      3 + (if ordOf O then 0 else O.n + 2 + (heightOf O + 1) * (7 * O.n + 3 + 4 * subTOf O.n (tabC O).val) +
        heightOf O * (3 * O.n + 2)) +
      (if unOf O then 0 else 11 * O.n + 4 + 12 * subTOf O.n (tabC O).val +
        2 * (O.n + 3) * naTOf O.n (tabC O).val + (14 * O.n + 6) * innerTOf O.n (tabC O).val) := by
  have hown := fun D => disjOwnC_work_le_tab O (tabC O).val D
  have hpass := fun up => passC_work_le O.n (tabC O).val up
  unfold acycDisjC ordOf unOf
  simp only [work_bind, opP_work, val_bind, opP_val]
  cases hord : ((orderedC O.n (tabC O).val true).val || (orderedC O.n (tabC O).val false).val)
  · simp only [Bool.false_eq_true, ite_false, work_bind, opP_work, val_bind, opP_val]
    have h1 := heightsUntilC_work_le O
    unfold roundW at h1
    have e : 3 * O.n + 1 + 4 * subTOf O.n (tabC O).val + (4 * O.n + 1) + 1 =
        7 * O.n + 3 + 4 * subTOf O.n (tabC O).val := by omega
    rw [e] at h1
    have hle := @heightsUntil_le O
    cases hh : (heightsUntilC O.n (tabC O).val).val with
    | none => simp only [work_pure]; split <;> omega
    | some r =>
      simp only [work_bind, opP_work, val_bind, opP_val]
      cases hu : (unpartedC O.n (compTabC O (tabC O).val).val).val
      · simp only [Bool.false_eq_true, ite_false, work_bind, val_bind]
        have hm : (maxHC O.n r).val ≤ heightOf O := maxHC_le O.n r _ (fun i hi => hle hh ⟨i, hi⟩)
        have h2 := descLevelsC_work_le O.n (tabC O).val r
        have h2' : (maxHC O.n r).val * (3 * O.n + 2) ≤ heightOf O * (3 * O.n + 2) := Nat.mul_le_mul_right _ hm
        have h3 := hown (descLevelsC O.n (tabC O).val r).val
        have e2 : 2 * (O.n + 3) * naTOf O.n (tabC O).val = (O.n + 3) * naTOf O.n (tabC O).val +
            (O.n + 3) * naTOf O.n (tabC O).val := by ring
        have e3 : (14 * O.n + 6) * innerTOf O.n (tabC O).val = (4 * O.n + 2) * innerTOf O.n (tabC O).val +
            (10 * O.n + 4) * innerTOf O.n (tabC O).val := by ring
        omega
      · simp only [ite_true, work_pure]; omega
  · simp only [ite_true, work_bind, opP_work, val_bind, opP_val]
    cases hu : (unpartedC O.n (compTabC O (tabC O).val).val).val
    · simp only [Bool.false_eq_true, ite_false, work_bind, val_bind]
      have h2 := hpass (orderedC O.n (tabC O).val true).val
      have h3 := hown (passC O.n (tabC O).val (orderedC O.n (tabC O).val true).val).val
      have e2 : 2 * (O.n + 3) * naTOf O.n (tabC O).val = (O.n + 3) * naTOf O.n (tabC O).val +
          (O.n + 3) * naTOf O.n (tabC O).val := by ring
      have e3 : (14 * O.n + 6) * innerTOf O.n (tabC O).val = (4 * O.n + 2) * innerTOf O.n (tabC O).val +
          (10 * O.n + 4) * innerTOf O.n (tabC O).val := by ring
      omega
    · simp only [ite_true, work_pure]; omega

theorem naTOf_le (n : Nat) (t : Tab) : naTOf n t ≤ n := by
  have := sum_range_le n 1 (fun x => if t.atomic[x]?.getD false then 0 else 1) (fun i _ => by split <;> omega)
  unfold naTOf; omega

theorem innerTOf_le (n : Nat) (t : Tab) : innerTOf n t ≤ subTOf n t := by
  rw [subTOf_eq]
  unfold innerTOf
  apply sum_range_mono
  intro x _
  have := List.sum_le_sum (l := t.sub[x]?.getD [])
    (f := fun y => if t.atomic[y]?.getD false then 0 else 1) (g := fun _ => 1) (fun y _ => by split <;> omega)
  simpa using this

theorem muTOf_le (n : Nat) (t : Tab) : muTOf n t ≤ n * muMOf n t := by
  unfold muTOf
  apply sum_range_le
  intro a ha
  have := le_maxC (fun a => (t.mu.getD a []).length) (List.range n) a (List.mem_range.mpr ha)
  rw [Array.getD_eq_getD_getElem?] at this
  exact this

end OrgCheck

end Combined.Public
