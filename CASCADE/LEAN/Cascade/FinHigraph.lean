import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Relation
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Use
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Lift
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Contrapose

/-!
# Cascade.FinHigraph — finite, executable presentations of higraphs

A higraph in the sense of Harel [Harel 1988, appendix] is a quadruple `H = (B, σ, π, E)`:
blobs `B`, immediate subblobs `σ`, a partition `π(x)` of each `σ(x)` into orthogonal
components, and edges `E ⊆ B × B`.  The source definitions are formalized, without any
encoding choice, in `Cascade.PriorArt.Harel`.  This module fixes Cascade's *finite,
executable presentation* of such a structure:

* blobs are `Fin n` (a finite set of blob *symbols*, not domain elements or bearers);
* `σ(x)` is the list `sub x`;
* `π(x)` is presented as the kernel of a component labelling `comp x : Fin n → ℕ`, restricted to
  `σ(x)` (`piRel`); every equivalence relation on a finite set is such a kernel
  (`Cascade.Correspondence.Harel.pi_presentation_complete`), so this presentation loses nothing;
* `E` is the list `edge`.

What is executable here, and what each check establishes:

* strict descendants `σ⁺` (`SubPlus`, the transitive closure of one `σ` step) and the reflexive
  `σ*` (`SubStar`);
* an acyclicity check `acyclicCheck` by a computed rank certificate.  It is **sound**
  (`acyclic_of_check`) and **complete** (`check_of_acyclic`): a presentation passes exactly when it
  is cycle-free (`acyclicCheck_iff`).  Completeness is a pigeonhole argument: in a cycle-free
  presentation every σ-walk has fewer than `n` steps (`walkLen_lt`), so the computed height with
  fuel `n` is the true height and strictly decreases along σ;
* under a passing check, the executable descendant list `desc` is exactly `σ⁺`
  (`mem_desc_iff`);
* two orthogonal-disjointness checks: `disjointSource` (different-component subblobs have
  disjoint *strict* descendants, Harel's printed clause) and the stronger `disjointStar` (disjoint
  *reflexive* descendants).  They are different conditions (`disjointSource_of_disjointStar`; the
  converse fails, `Cascade.FinHigraph.Separations.sigmaPlus_degenerate`);
* bounded blob-level reachability along `E` (`reachWithin`, exact by `reachWithin_iff`) with a
  proved cost bound (`reachCost_le`) and an adjacency-indexed variant, also exact
  (`mem_reachA_iff`), whose successor-list operations are bounded by the explored ball
  (`reachACost_le`).

Blob-level walks are walks between blobs only; they assert nothing about connections between
the members of the blobs.
-/

namespace Cascade

/-- A finite presentation of a higraph on the blob symbols `Fin n`. -/
structure FinHigraph (n : ℕ) where
  /-- immediate subblobs `σ(x)` -/
  sub : Fin n → List (Fin n)
  /-- component labelling: `π(x)` is the kernel of `comp x` on `σ(x)` -/
  comp : Fin n → Fin n → ℕ
  /-- the edges `E` -/
  edge : List (Fin n × Fin n)

variable {n : ℕ} (H : FinHigraph n)

namespace FinHigraph

/-- One σ step: `y` is an immediate subblob of `x`. -/
def SubRel (x y : Fin n) : Prop := y ∈ H.sub x

/-- Strict descendants `σ⁺`: the transitive closure of one σ step. -/
def SubPlus : Fin n → Fin n → Prop := Relation.TransGen H.SubRel

/-- Reflexive descendants `σ*`: `y` is `x` or a strict descendant of `x`. -/
def SubStar (x y : Fin n) : Prop := Relation.ReflTransGen H.SubRel x y

/-- Cycle-freeness: no blob is its own strict descendant. -/
def Acyclic : Prop := ∀ x, ¬ H.SubPlus x x

/-- π(x) as a relation on blobs: `y` and `z` are immediate subblobs of `x` in the same
orthogonal component. -/
def piRel (x y z : Fin n) : Prop := y ∈ H.sub x ∧ z ∈ H.sub x ∧ H.comp x y = H.comp x z

/-- Labels of the π-classes of `x`, one per orthogonal component, in order of first occurrence
in `σ(x)`. -/
def labels (x : Fin n) : List ℕ := ((H.sub x).map (H.comp x)).dedup

/-- Members of the orthogonal component of `x` with label `c`. -/
def component (x : Fin n) (c : ℕ) : List (Fin n) := (H.sub x).filter (fun y => H.comp x y == c)

/-- `x` is atomic: it has no subblobs. -/
def atomic (x : Fin n) : Bool := (H.sub x).isEmpty

/-- `x` is partitioned: it has at least two orthogonal components. -/
def partitioned (x : Fin n) : Bool := decide (2 ≤ (H.labels x).length)

theorem mem_component_iff (x : Fin n) (c : ℕ) (y : Fin n) :
    y ∈ H.component x c ↔ y ∈ H.sub x ∧ H.comp x y = c := by
  simp [component]

theorem mem_sub_of_mem_component {x y : Fin n} {c : ℕ} (h : y ∈ H.component x c) :
    y ∈ H.sub x := (List.mem_filter.mp h).1

theorem labels_nil_of_sub_nil {x : Fin n} (h : H.sub x = []) : H.labels x = [] := by
  simp [labels, h]

theorem partitioned_false_of_sub_nil {x : Fin n} (h : H.sub x = []) :
    H.partitioned x = false := by
  simp [partitioned, H.labels_nil_of_sub_nil h]

/-! ## Bounded descendant computation -/

/-- `descF k x`: subblobs reachable by 1 … k σ-steps. -/
def descF : ℕ → Fin n → List (Fin n)
  | 0, _ => []
  | k + 1, x => H.sub x ++ (H.sub x).flatMap (descF k)

theorem subPlus_of_mem_descF : ∀ (k : ℕ) {x y : Fin n}, y ∈ H.descF k x → H.SubPlus x y
  | 0, _, _, h => by simp [descF] at h
  | k + 1, x, y, h => by
    simp only [descF, List.mem_append, List.mem_flatMap] at h
    rcases h with h | ⟨z, hz, hy⟩
    · exact Relation.TransGen.single h
    · exact Relation.TransGen.head hz (subPlus_of_mem_descF k hy)

/-- A rank certificate: σ strictly decreases rank. -/
def RankOK (r : Fin n → ℕ) : Prop := ∀ x, ∀ y ∈ H.sub x, r y < r x

theorem rank_lt_of_subPlus {r : Fin n → ℕ} (hr : H.RankOK r) {x y : Fin n}
    (h : H.SubPlus x y) : r y < r x := by
  induction h with
  | single h => exact hr _ _ h
  | tail _ h ih => exact lt_trans (hr _ _ h) ih

theorem acyclic_of_rank {r : Fin n → ℕ} (hr : H.RankOK r) : H.Acyclic :=
  fun _ h => lt_irrefl _ (H.rank_lt_of_subPlus hr h)

/-- Completeness of `descF` given a rank certificate bounded by the fuel. -/
theorem mem_descF_of_subPlus {r : Fin n → ℕ} (hr : H.RankOK r) :
    ∀ (k : ℕ) {x y : Fin n}, H.SubPlus x y → r x ≤ k → y ∈ H.descF k x
  | 0, _, _, h, hk => by have := H.rank_lt_of_subPlus hr h; omega
  | k + 1, x, y, h, hk => by
    rw [SubPlus, Relation.TransGen.head'_iff] at h
    obtain ⟨b, hb, hby⟩ := h
    simp only [descF, List.mem_append, List.mem_flatMap]
    rcases Relation.ReflTransGen.cases_head hby with rfl | ⟨c, hbc, hcy⟩
    · exact Or.inl hb
    · right
      have hbx : r b < r x := hr _ _ hb
      refine ⟨b, hb, mem_descF_of_subPlus hr k ?_ (by omega)⟩
      exact Relation.TransGen.head' hbc hcy

/-- Computed height with fuel. -/
def rankF : ℕ → Fin n → ℕ
  | 0, _ => 0
  | k + 1, x => (H.sub x).foldr (fun y m => max m (rankF k y + 1)) 0

theorem rankF_le : ∀ (k : ℕ) (x : Fin n), H.rankF k x ≤ k
  | 0, _ => le_refl _
  | k + 1, x => by
    simp only [rankF]
    induction H.sub x with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldr_cons]
      have := rankF_le k y
      omega

/-- Executable acyclicity check: the computed height is a rank certificate. -/
def acyclicCheck : Bool :=
  decide (∀ x : Fin n, ∀ y ∈ H.sub x, H.rankF n y < H.rankF n x)

theorem rankOK_of_check (h : H.acyclicCheck = true) : H.RankOK (H.rankF n) := by
  simpa [acyclicCheck, RankOK] using h

/-- **Soundness of the acyclicity check.**  Its converse is `check_of_acyclic`. -/
theorem acyclic_of_check (h : H.acyclicCheck = true) : H.Acyclic :=
  H.acyclic_of_rank (H.rankOK_of_check h)

/-- A σ-walk of `m` steps starting at `x`, as a sequence of blobs. -/
def WalkLen (x : Fin n) (m : ℕ) : Prop :=
  ∃ f : ℕ → Fin n, f 0 = x ∧ ∀ i < m, f (i + 1) ∈ H.sub (f i)

theorem walkLen_zero (x : Fin n) : H.WalkLen x 0 := ⟨fun _ => x, rfl, by simp⟩

theorem walkLen_cons {x y : Fin n} {m : ℕ} (hy : y ∈ H.sub x) (h : H.WalkLen y m) :
    H.WalkLen x (m + 1) := by
  obtain ⟨f, hf0, hf⟩ := h
  refine ⟨fun i => if i = 0 then x else f (i - 1), by simp, ?_⟩
  intro i hi
  rcases i with _ | i
  · simpa [hf0] using hy
  · simpa using hf i (by omega)

theorem walkLen_tail {x : Fin n} {m : ℕ} (h : H.WalkLen x (m + 1)) :
    ∃ y ∈ H.sub x, H.WalkLen y m := by
  obtain ⟨f, hf0, hf⟩ := h
  refine ⟨f 1, by simpa [hf0] using hf 0 (by omega), fun i => f (i + 1), rfl, ?_⟩
  intro i hi; exact hf (i + 1) (by omega)

private theorem foldr_max_ge (g : Fin n → ℕ) :
    ∀ (l : List (Fin n)) (y : Fin n), y ∈ l → g y + 1 ≤ l.foldr (fun y m => max m (g y + 1)) 0
  | [], _, h => by simp at h
  | z :: l, y, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_right _ _
    · exact le_trans (foldr_max_ge g l y h) (le_max_left _ _)

private theorem foldr_max_witness (g : Fin n → ℕ) :
    ∀ (l : List (Fin n)), l.foldr (fun y m => max m (g y + 1)) 0 = 0 ∨
      ∃ y ∈ l, l.foldr (fun y m => max m (g y + 1)) 0 = g y + 1
  | [] => Or.inl rfl
  | z :: l => by
    simp only [List.foldr_cons]
    rcases foldr_max_witness g l with h | ⟨y, hy, h⟩
    · right; exact ⟨z, List.mem_cons_self .., by rw [h]; simp⟩
    · right
      rcases le_total (l.foldr (fun y m => max m (g y + 1)) 0) (g z + 1) with hle | hle
      · exact ⟨z, List.mem_cons_self .., max_eq_right hle⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, by rw [max_eq_left hle, h]⟩

/-- The computed height is realized by a walk. -/
theorem walkLen_of_rankF : ∀ (k : ℕ) (x : Fin n), H.WalkLen x (H.rankF k x)
  | 0, x => by simpa [rankF] using H.walkLen_zero x
  | k + 1, x => by
    simp only [rankF]
    rcases foldr_max_witness (fun y => H.rankF k y) (H.sub x) with h | ⟨y, hy, h⟩
    · rw [h]; exact H.walkLen_zero x
    · rw [h]; exact H.walkLen_cons hy (walkLen_of_rankF k y)

/-- Every walk of at most `k` steps is counted by the computed height with fuel `k`. -/
theorem le_rankF_of_walkLen : ∀ (k : ℕ) (x : Fin n) (m : ℕ), H.WalkLen x m → m ≤ k → m ≤ H.rankF k x
  | _, _, 0, _, _ => Nat.zero_le _
  | 0, _, _ + 1, _, hk => by omega
  | k + 1, x, m + 1, h, hk => by
    obtain ⟨y, hy, hw⟩ := H.walkLen_tail h
    simp only [rankF]
    exact le_trans (Nat.succ_le_succ (le_rankF_of_walkLen k y m hw (by omega)))
      (foldr_max_ge (fun y => H.rankF k y) (H.sub x) y hy)

theorem transGen_of_walk {f : ℕ → Fin n} {m : ℕ} (hf : ∀ i < m, f (i + 1) ∈ H.sub (f i)) :
    ∀ (i d : ℕ), i + d + 1 ≤ m → H.SubPlus (f i) (f (i + d + 1))
  | i, 0, h => Relation.TransGen.single (hf i (by omega))
  | i, d + 1, h => Relation.TransGen.tail (transGen_of_walk hf i d (by omega))
      (by
        have := hf (i + d + 1) (by omega)
        show f (i + (d + 1) + 1) ∈ H.sub (f (i + d + 1))
        simpa [Nat.add_assoc] using this)

/-- In a cycle-free presentation every walk has fewer than `n` steps (pigeonhole). -/
theorem walkLen_lt (hA : H.Acyclic) {x : Fin n} {m : ℕ} (h : H.WalkLen x m) : m < n := by
  by_contra hm
  obtain ⟨f, -, hf⟩ := h
  have hni : ¬ Function.Injective (fun i : Fin (m + 1) => f i) := fun hinj => by
    have := Fin.le_of_injective _ hinj; omega
  obtain ⟨i, j, he, hij⟩ : ∃ i j : Fin (m + 1), f i = f j ∧ i ≠ j := by
    by_contra hno
    exact hni fun i j hij => by_contra fun hne => hno ⟨i, j, hij, hne⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · have := H.transGen_of_walk hf i (j - i - 1) (by omega)
    rw [show (i : ℕ) + (j - i - 1) + 1 = j by omega] at this
    exact hA _ (he ▸ this)
  · have := H.transGen_of_walk hf j (i - j - 1) (by omega)
    rw [show (j : ℕ) + (i - j - 1) + 1 = i by omega] at this
    exact hA _ (he.symm ▸ this)

/-- **Completeness of the acyclicity check**: every cycle-free presentation passes it. -/
theorem check_of_acyclic (hA : H.Acyclic) : H.acyclicCheck = true := by
  simp only [acyclicCheck, decide_eq_true_eq]
  intro x y hy
  have hw := H.walkLen_cons hy (H.walkLen_of_rankF n y)
  have hlt := H.walkLen_lt hA hw
  exact Nat.lt_of_succ_le (H.le_rankF_of_walkLen n x _ hw (by omega))

theorem acyclicCheck_iff : H.acyclicCheck = true ↔ H.Acyclic :=
  ⟨H.acyclic_of_check, H.check_of_acyclic⟩

/-- Under a passing check, `descF n` computes exactly the strict descendants `σ⁺`. -/
theorem mem_desc_iff (h : H.acyclicCheck = true) (x y : Fin n) :
    y ∈ H.descF n x ↔ H.SubPlus x y :=
  ⟨H.subPlus_of_mem_descF n, fun hs =>
    H.mem_descF_of_subPlus (H.rankOK_of_check h) n hs (H.rankF_le n x)⟩

/-! ## The acyclicity check, computed once bottom-up

`acyclicCheck` recomputes `rankF n` at both ends of every σ-edge.  `heightsFast` computes heights once,
from the atomic blobs up (each blob is finished when all its subblobs are); a blob on a σ-cycle is
never finished.  The heights are a certificate, never trusted: `acyclicFast` checks that σ
decreases them, and only if that fails runs `acyclicCheck` itself.  It is the same Boolean
(`acyclicFast_eq`), and compiled code uses it in place of `acyclicCheck`. -/

/-- Heights from the atomic blobs up (unverified; blobs never finished keep `0`). -/
def heightsFast : Array ℕ := Id.run do
  let subN : ℕ → List ℕ := fun x => if h : x < n then (H.sub ⟨x, h⟩).map Fin.val else []
  let mut parents : Array (List ℕ) := Array.replicate n []
  let mut pending : Array ℕ := Array.replicate n 0
  let mut queue : Array ℕ := #[]
  for x in List.range n do
    let ys := subN x
    pending := pending.set! x ys.length
    if ys.isEmpty then queue := queue.push x
    for y in ys do
      parents := parents.modify y (x :: ·)
  let mut h : Array ℕ := Array.replicate n 0
  let mut i := 0
  let mut fuel := n + 1
  while fuel > 0 && i < queue.size do
    fuel := fuel - 1
    let x := queue[i]!
    i := i + 1
    for p in parents[x]! do
      h := h.set! p (max h[p]! (h[x]! + 1))
      pending := pending.modify p (· - 1)
      if pending[p]! == 0 then queue := queue.push p
  return h

/-- **The acyclicity check, fast**: the bottom-up heights decrease along σ, or else `acyclicCheck`. -/
def acyclicFast : Bool :=
  let hs := H.heightsFast
  (List.finRange n).all (fun x => (H.sub x).all (fun y => decide (hs.getD y.val 0 < hs.getD x.val 0))) ||
    H.acyclicCheck

theorem acyclicFast_eq : H.acyclicFast = H.acyclicCheck := by
  unfold acyclicFast
  cases hc : H.acyclicCheck
  · simp only [Bool.or_false]
    by_contra hne
    have hcert : ((List.finRange n).all (fun x => (H.sub x).all (fun y =>
        decide (H.heightsFast.getD y.val 0 < H.heightsFast.getD x.val 0)))) = true := by
      simpa using hne
    have hr : H.RankOK (fun x => H.heightsFast.getD x.val 0) := by
      intro x y hy
      simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hcert
      exact hcert x y hy
    have := H.check_of_acyclic (H.acyclic_of_rank hr)
    rw [hc] at this; cases this
  · simp

@[csimp] theorem acyclicCheck_eq_fast : @acyclicCheck = @acyclicFast := by
  funext n H; exact (acyclicFast_eq H).symm

/-- `σ⁺(x)` as an executable list (exact under `acyclicCheck`, by `mem_desc_iff`). -/
def desc (x : Fin n) : List (Fin n) := H.descF n x

/-- Decides `SubPlus x y`; exact under the acyclicity check (`descendantBlob_iff`). -/
def descendantBlob (x y : Fin n) : Bool := decide (y ∈ H.desc x)

theorem descendantBlob_iff (h : H.acyclicCheck = true) (x y : Fin n) :
    H.descendantBlob x y = true ↔ H.SubPlus x y := by
  rw [descendantBlob, decide_eq_true_iff, desc, H.mem_desc_iff h]

theorem subStar_iff_mem_desc (hc : H.acyclicCheck = true) (x a : Fin n) :
    H.SubStar x a ↔ a ∈ x :: H.desc x := by
  rw [SubStar, Relation.reflTransGen_iff_eq_or_transGen, List.mem_cons, desc,
    H.mem_desc_iff hc]
  rfl

/-! ## Orthogonal-disjointness conditions -/

/-- **Printed clause** (strict descendants): immediate subblobs in different orthogonal
components have disjoint `σ⁺`. -/
def disjointSource : Bool :=
  decide (∀ x : Fin n, ∀ y ∈ H.sub x, ∀ z ∈ H.sub x, H.comp x y ≠ H.comp x z →
    ∀ a ∈ H.desc y, a ∉ H.desc z)

/-- All immediate subblobs of `x` carry one component label. -/
def sameComp (x : Fin n) : Bool :=
  match H.sub x with
  | [] => true
  | y0 :: _ => (H.sub x).all (fun y => H.comp x y == H.comp x y0)

theorem comp_eq_of_sameComp {x : Fin n} (h : H.sameComp x = true) {y z : Fin n} (hy : y ∈ H.sub x)
    (hz : z ∈ H.sub x) : H.comp x y = H.comp x z := by
  unfold sameComp at h
  split at h
  · rename_i he; rw [he] at hy; cases hy
  · rename_i y0 l he
    simp only [List.all_eq_true, beq_iff_eq] at h
    rw [h y hy, h z hz]

/-- **The printed σ⁺ clause, fast**: a blob whose subblobs share one label imposes nothing. -/
def disjointSourceFast : Bool :=
  (List.finRange n).all (fun x => H.sameComp x ||
    decide (∀ y ∈ H.sub x, ∀ z ∈ H.sub x, H.comp x y ≠ H.comp x z → ∀ a ∈ H.desc y, a ∉ H.desc z))

theorem disjointSourceFast_eq : H.disjointSourceFast = H.disjointSource := by
  unfold disjointSourceFast disjointSource
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  constructor
  · intro h x y hy z hz hne
    have hx := h x (List.mem_finRange x)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with hs | hx
    · exact absurd (H.comp_eq_of_sameComp hs hy hz) hne
    · exact hx y hy z hz hne
  · intro h x _
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact .inr (h x)

@[csimp] theorem disjointSource_eq_fast : @disjointSource = @disjointSourceFast := by
  funext n H; exact (disjointSourceFast_eq H).symm

/-- **Reflexive clause** (stronger): immediate subblobs in different orthogonal components have
disjoint `σ* = {y} ∪ σ⁺(y)`. -/
def disjointStar : Bool :=
  decide (∀ x : Fin n, ∀ y ∈ H.sub x, ∀ z ∈ H.sub x, H.comp x y ≠ H.comp x z →
    ∀ a ∈ y :: H.desc y, a ∉ z :: H.desc z)

/-- The reflexive clause implies the printed strict clause.  The converse fails
(`Cascade.FinHigraph.Separations.sigmaPlus_degenerate`). -/
theorem disjointSource_of_disjointStar (h : H.disjointStar = true) :
    H.disjointSource = true := by
  simp only [disjointStar, disjointSource, decide_eq_true_eq] at h ⊢
  intro x y hy z hz hc a ha hza
  exact h x y hy z hz hc a (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hza)

/-- The π-indiscrete collapse (one component everywhere).  Comparing a presentation with its
collapse isolates what the orthogonal structure contributes. -/
def collapse : FinHigraph n := { H with comp := fun _ _ => 0 }

/-! ## Blob-level bounded reachability on `E` -/

/-- Walk of exactly `ℓ` edges along `E` (blob level; no member-level meaning). -/
inductive Walk : ℕ → Fin n → Fin n → Prop
  | nil (x : Fin n) : Walk 0 x x
  | snoc {ℓ : ℕ} {x y z : Fin n} : Walk ℓ x y → (y, z) ∈ H.edge → Walk (ℓ + 1) x z

/-- Frontier iteration with deduplication. -/
def reachF : ℕ → Fin n → List (Fin n)
  | 0, x => [x]
  | k + 1, x =>
    let R := reachF k x
    (R ++ (H.edge.filter (fun e => decide (e.1 ∈ R))).map Prod.snd).dedup

theorem mem_reachF_iff : ∀ (k : ℕ) (x y : Fin n),
    y ∈ H.reachF k x ↔ ∃ ℓ ≤ k, H.Walk ℓ x y
  | 0, x, y => by
    simp only [reachF, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, le_refl _, Walk.nil _⟩
    · rintro ⟨ℓ, hℓ, hw⟩
      have : ℓ = 0 := by omega
      subst this
      cases hw; rfl
  | k + 1, x, y => by
    simp only [reachF, List.mem_dedup, List.mem_append, List.mem_map, List.mem_filter,
      decide_eq_true_eq, mem_reachF_iff k]
    constructor
    · rintro (⟨ℓ, hℓ, hw⟩ | ⟨⟨z, y'⟩, ⟨he, ℓ, hℓ, hw⟩, rfl⟩)
      · exact ⟨ℓ, by omega, hw⟩
      · exact ⟨ℓ + 1, by omega, Walk.snoc hw he⟩
    · rintro ⟨ℓ, hℓ, hw⟩
      cases hw with
      | nil => exact Or.inl ⟨0, by omega, Walk.nil _⟩
      | @snoc ℓ' _ z _ hw' he =>
        exact Or.inr ⟨(z, y), ⟨he, ℓ', by omega, hw'⟩, rfl⟩

/-- Bounded blob reachability: is there an `E`-walk of length at most `k` from `x` to `y`? -/
def reachWithin (k : ℕ) (x y : Fin n) : Bool := decide (y ∈ H.reachF k x)

/-- **Exactness of bounded reachability.** -/
theorem reachWithin_iff (k : ℕ) (x y : Fin n) :
    H.reachWithin k x y = true ↔ ∃ ℓ ≤ k, H.Walk ℓ x y := by
  simp [reachWithin, H.mem_reachF_iff]

theorem length_reachF_le (k : ℕ) (x : Fin n) : (H.reachF k x).length ≤ n := by
  have hnd : (H.reachF k x).Nodup := by
    cases k with
    | zero => simp [reachF]
    | succ k => exact List.nodup_dedup _
  simpa using hnd.length_le_card

/-- Operation count of the frontier iteration: per round, one membership test in the current
frontier (length at most `n`) per edge. -/
def reachCost : ℕ → Fin n → ℕ
  | 0, _ => 0
  | k + 1, x => reachCost k x + H.edge.length * (H.reachF k x).length

/-- **Cost bound**: `reachCost k x ≤ k · |E| · n` membership tests, independent of hierarchy
depth and of any family of interpretations. -/
theorem reachCost_le : ∀ (k : ℕ) (x : Fin n), H.reachCost k x ≤ k * H.edge.length * n
  | 0, _ => by simp [reachCost]
  | k + 1, x => by
    simp only [reachCost]
    have h1 := reachCost_le k x
    have h2 := Nat.mul_le_mul_left H.edge.length (H.length_reachF_le k x)
    nlinarith

/-! ## Adjacency-indexed variant (cost local to the explored ball) -/

/-- An adjacency function *presenting* `E`: `z ∈ adj y ↔ (y, z) ∈ E`. -/
def Presents (adj : Fin n → List (Fin n)) : Prop := ∀ y z, z ∈ adj y ↔ (y, z) ∈ H.edge

/-- Frontier iteration over an adjacency function. -/
def reachA (adj : Fin n → List (Fin n)) : ℕ → Fin n → List (Fin n)
  | 0, x => [x]
  | k + 1, x => let R := reachA adj k x; (R ++ R.flatMap adj).dedup

theorem mem_reachA_iff {adj : Fin n → List (Fin n)} (hadj : H.Presents adj) :
    ∀ (k : ℕ) (x y : Fin n), y ∈ reachA adj k x ↔ ∃ ℓ ≤ k, H.Walk ℓ x y
  | 0, x, y => by
    simp only [reachA, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, le_refl _, Walk.nil _⟩
    · rintro ⟨ℓ, hℓ, hw⟩
      have : ℓ = 0 := by omega
      subst this
      cases hw; rfl
  | k + 1, x, y => by
    simp only [reachA, List.mem_dedup, List.mem_append, List.mem_flatMap,
      mem_reachA_iff hadj k]
    constructor
    · rintro (⟨ℓ, hℓ, hw⟩ | ⟨z, ⟨ℓ, hℓ, hw⟩, he⟩)
      · exact ⟨ℓ, by omega, hw⟩
      · exact ⟨ℓ + 1, by omega, Walk.snoc hw ((hadj _ _).mp he)⟩
    · rintro ⟨ℓ, hℓ, hw⟩
      cases hw with
      | nil => exact Or.inl ⟨0, by omega, Walk.nil _⟩
      | @snoc ℓ' _ z _ hw' he => exact Or.inr ⟨z, ⟨ℓ', by omega, hw'⟩, (hadj _ _).mpr he⟩

/-- Successor-list operations of the adjacency variant: the sum over rounds of the out-degrees
inside the explored ball — bounded by the ball, not by `|E|`. -/
def reachACost (adj : Fin n → List (Fin n)) : ℕ → Fin n → ℕ
  | 0, _ => 0
  | k + 1, x => reachACost adj k x + ((reachA adj k x).map (fun y => (adj y).length)).sum

/-- **Locality of the adjacency variant**: its successor-list operations are at most `k` times the
total out-degree of the explored ball `reachA adj k x` — a bound by the ball alone, independent of
`|E|` and `n`. -/
theorem reachACost_le (adj : Fin n → List (Fin n)) (k : ℕ) (x : Fin n) :
    reachACost adj k x ≤ k * ((reachA adj k x).map (fun y => (adj y).length)).sum := by
  have hnd : ∀ j, (reachA adj j x).Nodup := fun j => by
    cases j with
    | zero => exact List.nodup_singleton _
    | succ j => exact List.nodup_dedup _
  have hmono : ∀ j, ((reachA adj j x).map (fun y => (adj y).length)).sum ≤
      ((reachA adj (j + 1) x).map (fun y => (adj y).length)).sum := fun j => by
    rw [← List.sum_toFinset _ (hnd j), ← List.sum_toFinset _ (hnd (j + 1))]
    refine Finset.sum_le_sum_of_subset (fun y hy => List.mem_toFinset.2 ?_)
    simp only [reachA, List.mem_dedup, List.mem_append]; exact Or.inl (List.mem_toFinset.1 hy)
  induction k with
  | zero => simp [reachACost]
  | succ k ih =>
    simp only [reachACost]
    have h2 := hmono k
    have h3 := Nat.mul_le_mul_left k h2
    rw [Nat.succ_mul]; omega

end FinHigraph

/-- Build a presentation from lists indexed by blob number (convenient for examples). -/
def FinHigraph.mk' (n : ℕ) (subs : List (List (Fin n))) (comps : List (List ℕ))
    (edges : List (Fin n × Fin n)) : FinHigraph n where
  sub x := subs.getD x.val []
  comp x y := (comps.getD x.val []).getD y.val 0
  edge := edges

end Cascade
