import Organization.Perspectives

/-!
# Organization.CellGen — an executable generator of cell organizations, and product meaning

## The generator

A finite relational classification (`Spec`): perspectives `0 … np-1`; classes `0 … K-1`, class `k`
belonging to perspective `ks[k]`; bearers `bs`; membership `cls k b`.  The **signature** of a bearer
is its membership vector over the classes (`sigOf`); the realized signatures are the distinct
signatures of the listed bearers (`sigs`).  `Spec.org` is an interpreted organization `Cascade.Org`:

* blob `0` the root, blob `1 + p` perspective `p`, blob `1 + np + k` class `k`, blob
  `1 + np + K + j` the cell of the `j`-th realized signature;
* `σ(root)` = the perspectives, `σ(persp p)` = its classes, `σ(class k)` = the cells whose
  signature contains `k`, cells are atoms; one orthogonal component everywhere, no edges;
* `μ(cell j)` = the listed bearers with that signature; `μ` is empty elsewhere.

## Results (for every input)

* `org_wellFormed`: the generated organization passes `Cascade.Org.wellFormed`
  (acyclicity by an explicit rank certificate, the printed σ⁺ clause, atomic disjointness).
* `const_cls_iff`: a bearer is a constituent of class `k` (`ConstituentOf`, equal to
  `Cascade.Org.mem_constSet`'s executable set) **iff the classification puts it there**;
  `const_persp_iff` likewise for perspectives; `member_iff_const`: the label-ordered meaning
  (`OrdMeans`) of every blob coincides with constituency (no blob is partitioned,
  `not_partitioned`).
* `below_both_iff`: **no fabricated combination** — a generated cell lies below two classes iff
  some listed bearer is in both.
* `const_iff_cellOrg`: **correspondence with the general `CellOrg`**: for the classification
  `Spec.toCls`, constituency of class `k` in the generated organization equals Harel's
  set-of-entries meaning of the class blob in `Perspectives.CellOrg` (`cell_const_iff`); and
  `below_both_iff_cellOrg` for combinations.  This is a correspondence of meanings and of
  realized combinations, **not** a proved isomorphism of the two presentations (blob-for-blob);
  see the limits below.
* `org3_is_generated`: the hand-built instance `Perspectives.Org3` **is** the generator's
  output on its classification, blob for blob (same numbering, same subblob lists, same model).

## Product meaning (Harel's partitioned blobs), against cells

`Spec.prodOrg` makes the root **partitioned**, one orthogonal component per perspective.

* `prod_shared_not_disjointSource`: if a listed bearer is classified in two different
  perspectives, the product organization fails Harel's printed σ⁺ clause (so
  `wellFormed`), for every input.  Overlapping perspectives *are not* orthogonal components.
* On the instances `Px`, `spec0`, `specW` (each bearer classified by one perspective; not proved for
  every such classification), the product organization is well formed and its root
  means **tuples**, one entry per perspective
  (`Px.root_meaning`), while no bearer is a member of the root although every bearer is a
  constituent of it (`Px.const_not_member`); an empty perspective annihilates the root's meaning
  without changing constituency (`Px.annihilated`); and nested orthogonality gives nested tuples
  (`Nx.nested_meaning`).
* `cells_vs_product`: on `Org3`'s classification the cell organization is well formed and its
  root's members are its constituents, while the product organization is not well formed.

## Listed bearers: cell for cell

* `listed_cells_correspond`: over the **listed** bearers (`toClsL`) and with every class tagged by
  an existing perspective (`WellTagged`), the generated cells correspond one to one with the cells
  of `CellOrg` (`cellSig_bijective`), with the same subblob relation below every class
  (`cell_sub_iff`) and the same bearers (`cell_model_iff`); classes sit below perspectives by
  their tags (`cls_sub_persp_iff`).
* Over *all* natural numbers as bearers the correspondence is not cell for cell: `CellOrg` then
  realizes the empty signature through unlisted bearers (`cellOrg_empty_cell`), a cell the generator
  need not have (`spec3_cells_nonempty`).
* `WellTagged` is needed: a class tagged with no perspective separates generated cells that
  `CellOrg` merges (`UntaggedClass.cellSig_not_injective`).

## Limits

* The correspondence is stated for cells, classes and perspectives separately (by blob kind), not
  as a single isomorphism of `Cascade.Correspondence.Harel.toSource` with `CellOrg` as higraphs.
* Only the root is partitioned in `prodOrg`; partitioned classes with cells below them are
  exercised only on the hand-built instance `Nx`.
-/

namespace Organization.CellGen
open Cascade Cascade.FinHigraph

/-- A finite relational classification. -/
structure Spec where
  np : Nat
  ks : List Nat
  bs : List Nat
  cls : Nat → Nat → Bool

/-- Keep the numbers below `m`, as elements of `Fin m`. -/
def toFin (m : Nat) (l : List Nat) : List (Fin m) :=
  l.filterMap (fun v => if h : v < m then some ⟨v, h⟩ else none)

theorem getD_eq' {α : Type} {l : List α} {i : Nat} (h : i < l.length) (d : α) : l.getD i d = l[i] :=
  (List.getElem_eq_getD d).symm

theorem len_le_one : ∀ {l : List Nat}, l.Nodup → (∀ x ∈ l, x = 0) → l.length ≤ 1
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: t, hn, h => by
    exfalso
    have hab := (List.nodup_cons.1 hn).1
    apply hab
    rw [h a (by simp), ← h b (by simp)]; simp

theorem le_foldr_max : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.foldr max 0
  | [], _, hx => by simp at hx
  | a :: t, x, hx => by
    simp only [List.mem_cons] at hx; simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max hx) (le_max_right _ _)

theorem mem_toFin {m : Nat} {l : List Nat} {y : Fin m} : y ∈ toFin m l ↔ y.val ∈ l := by
  simp only [toFin, List.mem_filterMap]
  constructor
  · rintro ⟨v, hv, he⟩
    split at he
    · cases he; exact hv
    · cases he
  · intro h; exact ⟨y.val, h, by simp⟩

namespace Spec
variable (S : Spec)

def K : Nat := S.ks.length
/-- The signature of a bearer: its membership vector over the classes. -/
def sigOf (b : Nat) : List Bool := (List.range S.K).map (fun k => S.cls k b)
/-- The realized signatures, without repetition. -/
def sigs : List (List Bool) := (S.bs.map S.sigOf).dedup
def nS : Nat := S.sigs.length
def n : Nat := 1 + S.np + S.K + S.nS

def perspB (_S : Spec) (p : Nat) : Nat := 1 + p
def clsB (k : Nat) : Nat := 1 + S.np + k
def cellB (j : Nat) : Nat := 1 + S.np + S.K + j

/-- Immediate subblobs, on blob numbers. -/
def subN (x : Nat) : List Nat :=
  if x = 0 then (List.range S.np).map S.perspB
  else if x ≤ S.np then ((List.range S.K).filter (fun k => S.ks.getD k 0 == x - 1)).map S.clsB
  else if x ≤ S.np + S.K then
    ((List.range S.nS).filter (fun j => (S.sigs.getD j []).getD (x - 1 - S.np) false)).map S.cellB
  else []

/-- The model, on blob numbers: bearers with the cell's signature. -/
def μN (x : Nat) : List Nat :=
  if S.np + S.K < x then S.bs.filter (fun b => S.sigOf b == S.sigs.getD (x - 1 - S.np - S.K) [])
  else []

/-- **The generated higraph presentation.** -/
def H : FinHigraph S.n := ⟨fun x => toFin S.n (S.subN x.val), fun _ _ => 0, []⟩

/-- **The generated interpreted organization.** -/
def org : Cascade.Org := ⟨S.n, S.H, fun x => S.μN x.val⟩

theorem mem_sub {x y : Fin S.n} : y ∈ S.H.sub x ↔ y.val ∈ S.subN x.val := mem_toFin

/-! ### Rank certificate and well-formedness -/

def rankN (v : Nat) : Nat := if v = 0 then 3 else if v ≤ S.np then 2 else if v ≤ S.np + S.K then 1 else 0

theorem rankN_zero : S.rankN 0 = 3 := by simp [rankN]
theorem rankN_persp {p : Nat} (hp : p < S.np) : S.rankN (S.perspB p) = 2 := by
  unfold rankN perspB; rw [if_neg (by omega), if_pos (by omega)]
theorem rankN_cls {k : Nat} (hk : k < S.K) : S.rankN (S.clsB k) = 1 := by
  unfold rankN clsB; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem rankN_cell (j : Nat) : S.rankN (S.cellB j) = 0 := by
  unfold rankN cellB; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem rank_sub (x y : Nat) (hy : y ∈ S.subN x) : S.rankN y < S.rankN x := by
  unfold subN at hy
  split_ifs at hy with h0 h1 h2
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    simp only [List.mem_range] at hp
    rw [S.rankN_persp hp, h0, S.rankN_zero]; omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    simp only [List.mem_filter, List.mem_range] at hk
    have hK : k < S.K := hk.1
    have hx : S.rankN x = 2 := by unfold rankN; rw [if_neg h0, if_pos h1]
    rw [S.rankN_cls hK, hx]; omega
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    have hx : S.rankN x = 1 := by unfold rankN; rw [if_neg h0, if_neg h1, if_pos h2]
    rw [S.rankN_cell, hx]; omega
  · simp at hy

theorem rankOK : S.H.RankOK (fun x => S.rankN x.val) :=
  fun x y hy => S.rank_sub x.val y.val (S.mem_sub.1 hy)

theorem acyclic : S.H.acyclicCheck = true := S.H.check_of_acyclic (S.H.acyclic_of_rank S.rankOK)

theorem disjointSource : S.H.disjointSource = true := by
  unfold FinHigraph.disjointSource
  rw [decide_eq_true_iff]
  intro x y _ z _ h; exact absurd rfl h

theorem sigs_nodup : S.sigs.Nodup := List.nodup_dedup _

/-- Two cells sharing a bearer are the same cell. -/
theorem μN_disjoint {x y : Nat} (hx : x < S.n) (hy : y < S.n) {b : Nat} (hbx : b ∈ S.μN x)
    (hby : b ∈ S.μN y) : x = y := by
  unfold μN at hbx hby
  split_ifs at hbx hby with h1 h2
  · simp only [List.mem_filter, beq_iff_eq] at hbx hby
    have e : S.sigs.getD (x - 1 - S.np - S.K) [] = S.sigs.getD (y - 1 - S.np - S.K) [] :=
      hbx.2.symm.trans hby.2
    have hxl : x - 1 - S.np - S.K < S.sigs.length := by unfold n nS at *; omega
    have hyl : y - 1 - S.np - S.K < S.sigs.length := by unfold n nS at *; omega
    rw [getD_eq'  hxl, getD_eq'  hyl] at e
    have := (List.Nodup.getElem_inj S.sigs_nodup).mp e
    omega
  all_goals simp at hbx hby

theorem atomicPairs : S.org.atomicPairs = true := by
  unfold Cascade.Org.atomicPairs
  simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, List.contains_eq_any_beq, List.any_eq_false,
    beq_iff_eq]
  intro x y
  by_cases hxy : x = y
  · exact .inl (.inl (.inl hxy))
  · right
    intro b hbx b' hby hbb
    subst hbb
    exact hxy (Fin.ext (S.μN_disjoint x.2 y.2 hbx hby))

/-- **The generated organization is well formed (`Cascade.Org.wellFormed`), for every input.** -/
theorem org_wellFormed : S.org.wellFormed = true := by
  rw [Cascade.Org.wellFormed_eq_pairs]
  simp only [Bool.and_eq_true]
  exact ⟨⟨S.acyclic, S.disjointSource⟩, S.atomicPairs⟩

/-- No generated blob is partitioned (one component label everywhere). -/
theorem not_partitioned (x : Fin S.n) : S.H.partitioned x = false := by
  unfold FinHigraph.partitioned FinHigraph.labels
  have hl : (((S.H.sub x).map (S.H.comp x)).dedup).length ≤ 1 := by
    apply len_le_one (List.nodup_dedup _)
    intro c hc
    simp only [List.mem_dedup, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc; rfl
  simp only [decide_eq_false_iff_not]; omega

/-! ### Blob numbers -/

theorem cellB_lt {j : Nat} (hj : j < S.nS) : S.cellB j < S.n := by unfold cellB n; omega
theorem clsB_lt {k : Nat} (hk : k < S.K) : S.clsB k < S.n := by unfold clsB n; omega
theorem perspB_lt {p : Nat} (hp : p < S.np) : S.perspB p < S.n := by unfold perspB n; omega

theorem subN_cell (j : Nat) : S.subN (S.cellB j) = [] := by
  unfold subN cellB; split_ifs <;> first | omega | rfl

theorem subN_cls {k : Nat} (hk : k < S.K) :
    S.subN (S.clsB k) =
      ((List.range S.nS).filter (fun j => (S.sigs.getD j []).getD k false)).map S.cellB := by
  unfold subN clsB
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 2; funext j; congr 1; omega

theorem subN_persp {p : Nat} (hp : p < S.np) :
    S.subN (S.perspB p) = ((List.range S.K).filter (fun k => S.ks.getD k 0 == p)).map S.clsB := by
  unfold subN perspB
  rw [if_neg (by omega), if_pos (by omega)]
  congr 2; funext k; congr 2; omega

theorem μN_cls {k : Nat} (hk : k < S.K) : S.μN (S.clsB k) = [] := by
  unfold μN clsB; rw [if_neg (by omega)]

theorem μN_persp {p : Nat} (hp : p < S.np) : S.μN (S.perspB p) = [] := by
  unfold μN perspB; rw [if_neg (by omega)]

theorem μN_cell (j : Nat) :
    S.μN (S.cellB j) = S.bs.filter (fun b => S.sigOf b == S.sigs.getD j []) := by
  unfold μN cellB; rw [if_pos (by omega)]; congr 2; funext b; congr 2; omega

theorem sigOf_getD {b k : Nat} (hk : k < S.K) : (S.sigOf b).getD k false = S.cls k b := by
  unfold sigOf; rw [getD_eq'  (by simpa using hk)]; simp

theorem mem_sigs_iff {s : List Bool} : s ∈ S.sigs ↔ ∃ b ∈ S.bs, S.sigOf b = s := by
  simp [sigs, List.mem_dedup]

/-- Every realized signature has a cell index. -/
theorem sig_index {b : Nat} (hb : b ∈ S.bs) : ∃ j < S.nS, S.sigs.getD j [] = S.sigOf b := by
  have hm : S.sigOf b ∈ S.sigs := S.mem_sigs_iff.2 ⟨b, hb, rfl⟩
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 hm
  exact ⟨j, hj, by rw [getD_eq'  hj, he]⟩

/-! ### Constituency -/

/-- The blob of class `k`. -/
def clsF {k : Nat} (hk : k < S.K) : Fin S.n := ⟨S.clsB k, S.clsB_lt hk⟩
def perspF {p : Nat} (hp : p < S.np) : Fin S.n := ⟨S.perspB p, S.perspB_lt hp⟩
def cellF {j : Nat} (hj : j < S.nS) : Fin S.n := ⟨S.cellB j, S.cellB_lt hj⟩

/-- Reflexive descent from a class reaches only the class or cells containing it. -/
theorem subStar_cls {k : Nat} (hk : k < S.K) {a : Fin S.n} (h : S.H.SubStar (S.clsF hk) a) :
    a = S.clsF hk ∨ ∃ j, ∃ hj : j < S.nS, (S.sigs.getD j []).getD k false = true ∧ a = S.cellF hj := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hst ih =>
    rcases ih with rfl | ⟨j, hj, _, rfl⟩
    · have hm := S.mem_sub.1 hst
      simp only [clsF] at hm
      rw [S.subN_cls hk] at hm
      obtain ⟨j, hj, he⟩ := List.mem_map.1 hm
      simp only [List.mem_filter, List.mem_range] at hj
      exact Or.inr ⟨j, hj.1, hj.2, Fin.ext he.symm⟩
    · have hm := S.mem_sub.1 hst
      simp only [cellF] at hm
      rw [S.subN_cell] at hm; simp at hm

theorem sub_cell_nil {j : Nat} (hj : j < S.nS) : S.H.sub (S.cellF hj) = [] := by
  show toFin S.n (S.subN (S.cellB j)) = []
  rw [S.subN_cell]; rfl

/-- **The constituency theorem of the generator**: a bearer is a constituent of class `k` iff it is
listed and the classification puts it in `k`. -/
theorem const_cls_iff {k : Nat} (hk : k < S.K) (b : Nat) :
    ConstituentOf S.org.H S.org.μ (S.clsF hk) b ↔ b ∈ S.bs ∧ S.cls k b = true := by
  constructor
  · rintro ⟨a, ha, hat, hb⟩
    rcases S.subStar_cls hk ha with rfl | ⟨j, hj, hjk, rfl⟩
    · have : S.μN (S.clsB k) = [] := S.μN_cls hk
      simp only [org, clsF] at hb; rw [this] at hb; simp at hb
    · simp only [org, cellF] at hb
      rw [S.μN_cell, List.mem_filter, beq_iff_eq] at hb
      refine ⟨hb.1, ?_⟩
      rw [← S.sigOf_getD hk, hb.2]; exact hjk
  · rintro ⟨hb, hc⟩
    obtain ⟨j, hj, he⟩ := S.sig_index hb
    refine ⟨S.cellF hj, ?_, S.sub_cell_nil hj, ?_⟩
    · apply Relation.ReflTransGen.single
      show S.cellF hj ∈ S.H.sub (S.clsF hk)
      rw [S.mem_sub]; simp only [clsF, cellF]; rw [S.subN_cls hk]
      refine List.mem_map.2 ⟨j, ?_, rfl⟩
      simp only [List.mem_filter, List.mem_range]
      exact ⟨hj, by rw [he, S.sigOf_getD hk]; exact hc⟩
    · simp only [org, cellF]; rw [S.μN_cell, List.mem_filter, beq_iff_eq]; exact ⟨hb, he.symm⟩

/-- **Constituency of a perspective**: a listed bearer in some class of that perspective. -/
theorem const_persp_iff {p : Nat} (hp : p < S.np) (b : Nat) :
    ConstituentOf S.org.H S.org.μ (S.perspF hp) b ↔
      b ∈ S.bs ∧ ∃ k, ∃ hk : k < S.K, S.ks.getD k 0 = p ∧ S.cls k b = true := by
  constructor
  · rintro ⟨a, ha, hat, hb⟩
    rcases Relation.ReflTransGen.cases_head ha with rfl | ⟨c, hc, hca⟩
    · have : S.μN (S.perspB p) = [] := S.μN_persp hp
      simp only [org, perspF] at hb; rw [this] at hb; simp at hb
    · have hm := S.mem_sub.1 hc
      simp only [perspF] at hm; rw [S.subN_persp hp] at hm
      obtain ⟨k, hk, he⟩ := List.mem_map.1 hm
      simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hk
      have hcF : c = S.clsF hk.1 := Fin.ext he.symm
      subst hcF
      have := (S.const_cls_iff hk.1 b).1 ⟨a, hca, hat, hb⟩
      exact ⟨this.1, k, hk.1, by simpa using hk.2, this.2⟩
  · rintro ⟨hb, k, hk, hkp, hc⟩
    obtain ⟨a, ha, hat, hba⟩ := (S.const_cls_iff hk b).2 ⟨hb, hc⟩
    refine ⟨a, Relation.ReflTransGen.head ?_ ha, hat, hba⟩
    show S.clsF hk ∈ S.H.sub (S.perspF hp)
    rw [S.mem_sub]; simp only [clsF, perspF]; rw [S.subN_persp hp]
    exact List.mem_map.2 ⟨k, by simp only [List.mem_filter, List.mem_range, beq_iff_eq]; exact ⟨hk, hkp⟩, rfl⟩

/-- **Members are constituents**: the label-ordered meaning of every generated blob contains
exactly its constituents. -/
theorem member_iff_const (x : Fin S.n) (b : Nat) :
    OrdMeans S.org.H S.org.μ x (.atom b) ↔ ConstituentOf S.org.H S.org.μ x b :=
  means_atom_iff_constituent_of_unpartitioned S.org.H S.org.μ (fun y _ => S.not_partitioned y)

/-- The executable constituent set computes the classification. -/
theorem mem_constSet_cls {k : Nat} (hk : k < S.K) (b : Nat) :
    b ∈ S.org.constSet (S.clsF hk) ↔ b ∈ S.bs ∧ S.cls k b = true := by
  exact (Cascade.Org.mem_constSet S.org S.acyclic _ b).trans (S.const_cls_iff hk b)

/-- **No fabricated combination.** -/
theorem below_both_iff {k k' : Nat} (hk : k < S.K) (hk' : k' < S.K) :
    (∃ j, ∃ hj : j < S.nS, S.cellF hj ∈ S.H.sub (S.clsF hk) ∧ S.cellF hj ∈ S.H.sub (S.clsF hk')) ↔
      ∃ b ∈ S.bs, S.cls k b = true ∧ S.cls k' b = true := by
  have key : ∀ {k} (hk : k < S.K) {j} (hj : j < S.nS),
      S.cellF hj ∈ S.H.sub (S.clsF hk) ↔ (S.sigs.getD j []).getD k false = true := by
    intro k hk j hj
    rw [S.mem_sub]; simp only [clsF, cellF]; rw [S.subN_cls hk]
    constructor
    · intro h
      obtain ⟨j', hj', he⟩ := List.mem_map.1 h
      simp only [List.mem_filter, List.mem_range] at hj'
      have : j' = j := by unfold cellB at he; omega
      subst this; exact hj'.2
    · intro h
      exact List.mem_map.2 ⟨j, by simp only [List.mem_filter, List.mem_range]; exact ⟨hj, h⟩, rfl⟩
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    rw [key hk hj] at h1; rw [key hk' hj] at h2
    have hm : S.sigs.getD j [] ∈ S.sigs := by
      rw [getD_eq'  hj]; exact List.getElem_mem _
    obtain ⟨b, hb, he⟩ := S.mem_sigs_iff.1 hm
    refine ⟨b, hb, ?_, ?_⟩
    · rw [← S.sigOf_getD hk, he]; exact h1
    · rw [← S.sigOf_getD hk', he]; exact h2
  · rintro ⟨b, hb, h1, h2⟩
    obtain ⟨j, hj, he⟩ := S.sig_index hb
    refine ⟨j, hj, (key hk hj).2 ?_, (key hk' hj).2 ?_⟩
    · rw [he, S.sigOf_getD hk]; exact h1
    · rw [he, S.sigOf_getD hk']; exact h2

/-! ### Correspondence with the general cell organization -/

/-- The classification of a specification as a relational classification for `CellOrg`:
perspectives `Fin np`, the classes of `p` are the class indices tagged `p`, bearers are numbers,
and a bearer is in a class when it is listed and classified there. -/
def toCls : (p : Fin S.np) → Nat → {k : Fin S.K // S.ks.getD k 0 = p} → Prop :=
  fun _ b c => b ∈ S.bs ∧ S.cls c.1 b = true

/-- **The generated constituency is the cell organization's meaning**: for every class, a bearer is
a constituent of the generated class blob iff it is in the meaning (Harel's set-of-entries
meaning) of the class blob of `Perspectives.CellOrg` for the same classification. -/
theorem const_iff_cellOrg (p : Fin S.np) (c : {k : Fin S.K // S.ks.getD k 0 = p}) (b : Nat) :
    ConstituentOf S.org.H S.org.μ (S.clsF c.1.2) b ↔
      Cascade.PriorArt.Harel.SetMeans (Perspectives.CellOrg S.toCls)
        (Perspectives.cellModel S.toCls) (.cls p c) (.atom b) := by
  rw [Perspectives.cell_const_iff, S.const_cls_iff]; rfl

/-- The realized combinations agree: a generated cell lies below two classes iff a cell of
`CellOrg` lies below the corresponding class blobs. -/
theorem below_both_iff_cellOrg {p p' : Fin S.np} (c : {k : Fin S.K // S.ks.getD k 0 = p})
    (c' : {k : Fin S.K // S.ks.getD k 0 = p'}) :
    (∃ j, ∃ hj : j < S.nS, S.cellF hj ∈ S.H.sub (S.clsF c.1.2) ∧ S.cellF hj ∈ S.H.sub (S.clsF c'.1.2)) ↔
      ∃ s : Perspectives.RSig S.toCls,
        Perspectives.Blob.cell s ∈ (Perspectives.CellOrg S.toCls).σ (.cls p c) ∧
        Perspectives.Blob.cell s ∈ (Perspectives.CellOrg S.toCls).σ (.cls p' c') := by
  rw [S.below_both_iff, Perspectives.cell_below_both_iff]
  constructor
  · rintro ⟨b, hb, h1, h2⟩; exact ⟨b, ⟨hb, h1⟩, ⟨hb, h2⟩⟩
  · rintro ⟨b, ⟨hb, h1⟩, ⟨-, h2⟩⟩; exact ⟨b, hb, h1, h2⟩



/-- Disjoint atomic meanings, in the form `Cascade.Correspondence.Harel.toModel` asks for. -/
theorem hdisj : ∀ x y : Fin S.n, S.H.sub x = [] → S.H.sub y = [] → x ≠ y →
    ∀ d ∈ S.μN x.val, d ∉ S.μN y.val :=
  fun x y _ _ hxy d hdx hdy => hxy (Fin.ext (S.μN_disjoint x.2 y.2 hdx hdy))

/-- **The two Harel higraphs agree in Harel's own semantics**: in the higraph *source* of the
generated organization (`Cascade.Correspondence.Harel.toSource`, with its list model), the
set-of-entries meaning of each class blob is the meaning of the corresponding class blob of
`CellOrg`. -/
theorem source_setMeans_iff_cellOrg (p : Fin S.np) (c : {k : Fin S.K // S.ks.getD k 0 = p}) (b : Nat) :
    Cascade.PriorArt.Harel.SetMeans (Cascade.Correspondence.Harel.toSource S.H)
        (Cascade.Correspondence.Harel.toModel S.H (fun x => S.μN x.val) S.hdisj) (S.clsF c.1.2) (.atom b) ↔
      Cascade.PriorArt.Harel.SetMeans (Perspectives.CellOrg S.toCls)
        (Perspectives.cellModel S.toCls) (.cls p c) (.atom b) := by
  rw [← Cascade.Correspondence.Harel.ordMeans_atom_iff_setMeans_of_unpartitioned S.H _ S.hdisj
    (fun y _ => S.not_partitioned y)]
  exact (S.member_iff_const _ b).trans (S.const_iff_cellOrg p c b)

/-- **Why the correspondence is not a blob-for-blob isomorphism over `ℕ`**: with every natural number
as a bearer, `CellOrg` also realizes the *empty* signature (through bearers that are not listed),
so it has a cell the generator need not have. -/
theorem cellOrg_empty_cell : ∃ s : Perspectives.RSig S.toCls, ∀ p, s.1 p = ∅ := by
  refine ⟨⟨Perspectives.sig S.toCls (S.bs.foldr max 0 + 1), _, rfl⟩, fun p => ?_⟩
  ext c
  simp only [Perspectives.sig, toCls, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h
  have : ∀ x ∈ S.bs, x ≤ S.bs.foldr max 0 := fun x hx => le_foldr_max hx
  have := this _ h; omega

/-! ### Listed bearers: the correspondence is cell for cell

`cellOrg_empty_cell` compares the generator with `CellOrg` over *all* natural numbers as bearers.
Over the **listed** bearers (`toClsL`), and when every class belongs to an existing perspective
(`WellTagged`), the generated cells and the cells of `CellOrg` correspond one to one
(`cellSig_bijective`), with the same subblob relation below every class (`cell_sub_iff`) and the
same bearers (`cell_model_iff`); classes sit below perspectives by their tags on both sides
(`cls_sub_persp_iff`).  Without `WellTagged` the correspondence is not injective: a class whose
tag names no perspective separates generated cells that `CellOrg` merges (`UntaggedClass`). -/

/-- Every class belongs to a perspective that exists. -/
def WellTagged : Prop := ∀ k < S.K, S.ks.getD k 0 < S.np

/-- The classification restricted to the **listed** bearers. -/
def toClsL : (p : Fin S.np) → {b // b ∈ S.bs} → {k : Fin S.K // S.ks.getD k 0 = p} → Prop :=
  fun _ b c => S.cls c.1 b.1 = true

theorem sigOf_eq_iff (b b' : Nat) :
    S.sigOf b = S.sigOf b' ↔ ∀ k < S.K, S.cls k b = S.cls k b' := by
  unfold sigOf; rw [List.map_inj_left]; simp

/-- Over well-tagged classes, two listed bearers have the same `CellOrg` signature iff they have
the same generated signature. -/
theorem sig_eq_iff (hT : S.WellTagged) (b b' : {b // b ∈ S.bs}) :
    Perspectives.sig S.toClsL b = Perspectives.sig S.toClsL b' ↔ S.sigOf b.1 = S.sigOf b'.1 := by
  rw [S.sigOf_eq_iff]
  constructor
  · intro h k hk
    have hp := hT k hk
    have := Set.ext_iff.1 (congrFun h ⟨S.ks.getD k 0, hp⟩) ⟨⟨k, hk⟩, rfl⟩
    simp only [Perspectives.sig, toClsL, Set.mem_setOf_eq] at this
    exact Bool.eq_iff_iff.2 this
  · intro h; funext p; ext c
    simp only [Perspectives.sig, toClsL, Set.mem_setOf_eq]
    rw [h c.1.1 c.1.2]

theorem getD_mem_sigs {j : Nat} (hj : j < S.nS) : S.sigs.getD j [] ∈ S.sigs := by
  rw [getD_eq' hj]; exact List.getElem_mem _

/-- A listed bearer carrying the `j`-th realized signature. -/
noncomputable def cellBearer (j : Fin S.nS) : {b // b ∈ S.bs} :=
  ⟨Classical.choose (S.mem_sigs_iff.1 (S.getD_mem_sigs j.2)),
   (Classical.choose_spec (S.mem_sigs_iff.1 (S.getD_mem_sigs j.2))).1⟩

theorem sigOf_cellBearer (j : Fin S.nS) : S.sigOf (S.cellBearer j).1 = S.sigs.getD j [] :=
  (Classical.choose_spec (S.mem_sigs_iff.1 (S.getD_mem_sigs j.2))).2

/-- The cell of `CellOrg` (over the listed bearers) matching the `j`-th generated cell. -/
noncomputable def cellSig (j : Fin S.nS) : Perspectives.RSig S.toClsL :=
  ⟨Perspectives.sig S.toClsL (S.cellBearer j), S.cellBearer j, rfl⟩

theorem cellSig_injective (hT : S.WellTagged) : Function.Injective S.cellSig := by
  intro j j' h
  have h1 : Perspectives.sig S.toClsL (S.cellBearer j) =
      Perspectives.sig S.toClsL (S.cellBearer j') := congrArg Subtype.val h
  rw [S.sig_eq_iff hT, S.sigOf_cellBearer, S.sigOf_cellBearer, getD_eq' j.2, getD_eq' j'.2] at h1
  exact Fin.ext ((List.Nodup.getElem_inj S.sigs_nodup).mp h1)

/-- Every cell of `CellOrg` over the listed bearers is a generated cell (no hypothesis needed). -/
theorem cellSig_surjective : Function.Surjective S.cellSig := by
  rintro ⟨s, b, rfl⟩
  obtain ⟨j, hj, he⟩ := S.sig_index b.2
  refine ⟨⟨j, hj⟩, Subtype.ext ?_⟩
  show Perspectives.sig S.toClsL (S.cellBearer ⟨j, hj⟩) = Perspectives.sig S.toClsL b
  have hs := S.sigOf_cellBearer ⟨j, hj⟩
  rw [he] at hs
  funext p; ext c
  simp only [Perspectives.sig, toClsL, Set.mem_setOf_eq]
  rw [(S.sigOf_eq_iff _ _).1 hs c.1.1 c.1.2]

theorem cellSig_bijective (hT : S.WellTagged) : Function.Bijective S.cellSig :=
  ⟨S.cellSig_injective hT, S.cellSig_surjective⟩

/-- **Below a class, the generated cell and its `CellOrg` cell agree.** -/
theorem cell_sub_iff (j : Fin S.nS) (p : Fin S.np) (c : {k : Fin S.K // S.ks.getD k 0 = p}) :
    S.cellF j.2 ∈ S.H.sub (S.clsF c.1.2) ↔
      Perspectives.Blob.cell (S.cellSig j) ∈ (Perspectives.CellOrg S.toClsL).σ (.cls p c) := by
  have key : S.cellF j.2 ∈ S.H.sub (S.clsF c.1.2) ↔ (S.sigs.getD j []).getD c.1.1 false = true := by
    rw [S.mem_sub]; simp only [clsF, cellF]; rw [S.subN_cls c.1.2]
    constructor
    · intro h
      obtain ⟨j', hj', he⟩ := List.mem_map.1 h
      simp only [List.mem_filter, List.mem_range] at hj'
      have : j' = j := by unfold cellB at he; omega
      subst this; exact hj'.2
    · intro h
      exact List.mem_map.2 ⟨j, by simp only [List.mem_filter, List.mem_range]; exact ⟨j.2, h⟩, rfl⟩
  rw [key]
  constructor
  · intro h
    refine ⟨S.cellSig j, ?_, rfl⟩
    show S.cls c.1 (S.cellBearer j).1 = true
    rw [← S.sigOf_getD c.1.2, S.sigOf_cellBearer]; exact h
  · rintro ⟨s, hs, he⟩
    cases he
    have hs' : S.cls c.1 (S.cellBearer j).1 = true := hs
    rw [← S.sigOf_getD c.1.2, S.sigOf_cellBearer] at hs'; exact hs'

/-- **A generated cell and its `CellOrg` cell carry the same listed bearers.** -/
theorem cell_model_iff (hT : S.WellTagged) (j : Fin S.nS) (b : {b // b ∈ S.bs}) :
    b.1 ∈ S.org.μ (S.cellF j.2) ↔ b ∈ Perspectives.cellμ S.toClsL (.cell (S.cellSig j)) := by
  show b.1 ∈ S.μN (S.cellB j) ↔ Perspectives.sig S.toClsL b = Perspectives.sig S.toClsL (S.cellBearer j)
  rw [S.μN_cell, List.mem_filter, beq_iff_eq, S.sig_eq_iff hT, S.sigOf_cellBearer]
  exact ⟨fun h => h.2, fun h => ⟨b.2, h⟩⟩

/-- Classes sit below perspectives by their tags, as in `CellOrg` (`.cls p c` with `c` tagged `p`). -/
theorem cls_sub_persp_iff {p k : Nat} (hp : p < S.np) (hk : k < S.K) :
    S.clsF hk ∈ S.H.sub (S.perspF hp) ↔ S.ks.getD k 0 = p := by
  rw [S.mem_sub]; simp only [clsF, perspF]; rw [S.subN_persp hp]
  constructor
  · intro h
    obtain ⟨k', hk', he⟩ := List.mem_map.1 h
    simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hk'
    have : k' = k := by unfold clsB at he; omega
    subst this; exact hk'.2
  · intro h
    exact List.mem_map.2 ⟨k, by simp only [List.mem_filter, List.mem_range, beq_iff_eq]; exact ⟨hk, h⟩, rfl⟩

/-- **Over the listed bearers, the generated organization is the cell organization, cell for
cell**: a bijection of cells that preserves the subblob relation below every class and the bearers
of every cell. -/
theorem listed_cells_correspond (hT : S.WellTagged) :
    Function.Bijective S.cellSig ∧
      (∀ (j : Fin S.nS) (p : Fin S.np) (c : {k : Fin S.K // S.ks.getD k 0 = p}),
        S.cellF j.2 ∈ S.H.sub (S.clsF c.1.2) ↔
          Perspectives.Blob.cell (S.cellSig j) ∈ (Perspectives.CellOrg S.toClsL).σ (.cls p c)) ∧
      (∀ (j : Fin S.nS) (b : {b // b ∈ S.bs}),
        b.1 ∈ S.org.μ (S.cellF j.2) ↔ b ∈ Perspectives.cellμ S.toClsL (.cell (S.cellSig j))) :=
  ⟨S.cellSig_bijective hT, S.cell_sub_iff, S.cell_model_iff hT⟩

/-! ### Product meaning: the root partitioned by perspective -/

/-- The product presentation: the same subblobs, the root's subblobs labelled by perspective. -/
def prodH : FinHigraph S.n :=
  ⟨fun x => toFin S.n (S.subN x.val), fun x y => if x.val = 0 then y.val else 0, []⟩

def prodOrg : Cascade.Org := ⟨S.n, S.prodH, fun x => S.μN x.val⟩

theorem prod_acyclic : S.prodH.acyclicCheck = true :=
  S.prodH.check_of_acyclic (S.prodH.acyclic_of_rank (fun x y hy => S.rank_sub x.val y.val (mem_toFin.1 hy)))

/-- **Overlapping perspectives are not orthogonal components**: if a listed bearer is classified
in classes of two different perspectives, the product organization fails Harel's printed σ⁺
clause (and so `wellFormed`). -/
theorem prod_shared_not_disjointSource {b k k' : Nat} (hb : b ∈ S.bs) (hk : k < S.K) (hk' : k' < S.K)
    (hp : S.ks.getD k 0 < S.np) (hp' : S.ks.getD k' 0 < S.np) (hne : S.ks.getD k 0 ≠ S.ks.getD k' 0)
    (h1 : S.cls k b = true) (h2 : S.cls k' b = true) : S.prodH.disjointSource = false := by
  rw [Bool.eq_false_iff]
  intro hds
  unfold FinHigraph.disjointSource at hds
  rw [decide_eq_true_iff] at hds
  obtain ⟨j, hj, he⟩ := S.sig_index hb
  let root : Fin S.n := ⟨0, by unfold n; omega⟩
  let y : Fin S.n := S.perspF hp
  let z : Fin S.n := S.perspF hp'
  have hsub : ∀ {u v : Fin S.n}, v ∈ S.prodH.sub u ↔ v.val ∈ S.subN u.val := mem_toFin
  have hy : y ∈ S.prodH.sub root := by
    rw [hsub]; simp only [root, y, perspF, subN, if_pos]; exact List.mem_map.2 ⟨_, by simpa using hp, rfl⟩
  have hz : z ∈ S.prodH.sub root := by
    rw [hsub]; simp only [root, z, perspF, subN, if_pos]; exact List.mem_map.2 ⟨_, by simpa using hp', rfl⟩
  have hc : S.prodH.comp root y ≠ S.prodH.comp root z := by
    simp only [prodH, root, y, z, perspF, perspB, if_pos]; omega
  -- the bearer's cell lies strictly below both perspectives
  have below : ∀ {kk : Nat} (hkk : kk < S.K) (hpp : S.ks.getD kk 0 < S.np), S.cls kk b = true →
      S.cellF hj ∈ S.prodH.descF S.n (S.perspF hpp) := by
    intro kk hkk hpp hcl
    rw [S.prodH.mem_desc_iff S.prod_acyclic]
    refine Relation.TransGen.tail (Relation.TransGen.single (b := S.clsF hkk) ?_) ?_
    · show S.clsF hkk ∈ S.prodH.sub (S.perspF hpp)
      rw [hsub]; simp only [clsF, perspF]; rw [S.subN_persp hpp]
      exact List.mem_map.2 ⟨kk, by simp [hkk], rfl⟩
    · show S.cellF hj ∈ S.prodH.sub (S.clsF hkk)
      rw [hsub]; simp only [clsF, cellF]; rw [S.subN_cls hkk]
      exact List.mem_map.2 ⟨j, by simp only [List.mem_filter, List.mem_range]; exact ⟨hj, by rw [he, S.sigOf_getD hkk]; exact hcl⟩, rfl⟩
  exact hds root y hy z hz hc (S.cellF hj) (below hk hp h1) (below hk' hp' h2)

end Spec

/-! ### A class tagged with no perspective -/

namespace UntaggedClass

/-- One perspective; class `1` is tagged with perspective `1`, which does not exist.  Bearer `1`
is in class `1`, bearer `0` in nothing. -/
def S : Spec where
  np := 1
  ks := [0, 1]
  bs := [0, 1]
  cls k b := k == 1 && b == 1

theorem not_wellTagged : ¬ S.WellTagged := fun h => absurd (h 1 (by decide)) (by decide)

/-- The generator has two cells (the bearers' signatures differ in class `1`)… -/
theorem two_generated_cells : S.nS = 2 := by decide

/-- …while `CellOrg` over the listed bearers has one: class `1` belongs to no perspective, so it
does not separate the bearers. -/
theorem one_cellOrg_cell (s t : Perspectives.RSig S.toClsL) : s = t := by
  obtain ⟨s, b, rfl⟩ := s
  obtain ⟨t, b', rfl⟩ := t
  apply Subtype.ext
  show Perspectives.sig S.toClsL b = Perspectives.sig S.toClsL b'
  funext p; ext c
  obtain ⟨⟨k, hk⟩, hkp⟩ := c
  have hk2 : k < 2 := by simpa [S, Spec.K] using hk
  have hp : p.val = 0 := by
    have := p.isLt
    simp only [S] at this; omega
  have hk0 : k = 0 := by
    have : S.ks.getD k 0 = p.val := hkp
    rw [hp] at this
    interval_cases k
    · rfl
    · simp [S] at this
  subst hk0
  simp only [Perspectives.sig, Spec.toClsL, S]
  constructor <;> rintro ⟨h, -⟩ <;> exact absurd h (by simp)

/-- So the cell correspondence is not injective without `WellTagged`. -/
theorem cellSig_not_injective : ¬ Function.Injective S.cellSig := by
  intro h
  have := h (one_cellOrg_cell (S.cellSig ⟨0, by decide⟩) (S.cellSig ⟨1, by decide⟩))
  exact absurd (congrArg Fin.val this) (by decide)

end UntaggedClass

/-! ### `Org3` is the generator's output -/

/-- `Org3`'s classification: perspectives assembly `0`, electrical `1`, fuel `2`; classes
`A1 A2 E1 E2 F1 F2` (indices `0 … 5`); bearers `100 … 103`. -/
def spec3 : Spec where
  np := 3
  ks := [0, 0, 1, 1, 2, 2]
  bs := [100, 101, 102, 103]
  cls k b := match b, k with
    | 100, 0 => true | 100, 2 => true | 100, 4 => true
    | 101, 0 => true | 101, 2 => true | 101, 3 => true | 101, 4 => true
    | 102, 1 => true | 102, 3 => true | 102, 5 => true
    | 103, 1 => true | 103, 2 => true
    | _, _ => false

theorem spec3_n : spec3.n = 14 := by decide

/-- Every cell of the generated `Org3` has a non-empty signature, so `CellOrg`'s empty-signature
cell (`Spec.cellOrg_empty_cell`) has no counterpart in it. -/
theorem spec3_cells_nonempty : ∀ j < spec3.nS, (spec3.sigs.getD j []).any id = true := by decide

/-- **The hand-built `Org3` is the generator's output, blob for blob**: same number of blobs, the
same subblob lists (as numbers, in order), the same model, one component label everywhere and no
edges. -/
theorem org3_is_generated :
    spec3.n = Perspectives.Org3.n ∧
      (∀ x : Fin 14, (spec3.subN x.val) = (Perspectives.Org3.H.sub x).map Fin.val) ∧
      (∀ x : Fin 14, spec3.μN x.val = Perspectives.Org3.μ x) ∧
      (∀ x y : Fin 14, Perspectives.Org3.H.comp x y = 0) ∧ Perspectives.Org3.H.edge = [] := by
  refine ⟨spec3_n, ?_, ?_, fun _ _ => rfl, rfl⟩ <;> decide

/-- **Cells versus product on `Org3`'s classification**: the cell organization is well formed and
its root's members are exactly its constituents; the product organization (root partitioned by
perspective) is not well formed, because bearers are classified by several perspectives. -/
theorem cells_vs_product :
    spec3.org.wellFormed = true ∧ spec3.prodH.disjointSource = false ∧
      spec3.prodOrg.wellFormed = false := by
  have h := spec3.prod_shared_not_disjointSource (b := 100) (k := 0) (k' := 2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
  refine ⟨spec3.org_wellFormed, h, ?_⟩
  simp only [Cascade.Org.wellFormed, Bool.and_eq_false_iff]
  exact Or.inl (Or.inr h)

/-! ### Product meaning exercised (`Px`): each bearer classified by one perspective -/

namespace Px
/-- Two perspectives, one class each; bearer `100` in perspective `0`, bearer `200` in perspective
`1`. -/
def spec : Spec where
  np := 2
  ks := [0, 1]
  bs := [100, 200]
  cls k b := (k == 0 && b == 100) || (k == 1 && b == 200)

/-- The product organization is well formed. -/
theorem prod_wellFormed : spec.prodOrg.wellFormed = true := by decide

theorem n_eq : spec.n = 7 := by decide

/-- The root is partitioned. -/
theorem root_partitioned : spec.prodH.partitioned ⟨0, by decide⟩ = true := by decide

/-- **The root means tuples**: one entry per perspective, in label order. -/
theorem root_meaning (v : Value Nat) :
    OrdMeans spec.prodOrg.H spec.prodOrg.μ ⟨0, by decide⟩ v ↔
      v = .tup [.atom 100, .atom 200] := by
  have hc : spec.prodOrg.H.acyclicCheck = true := spec.prod_acyclic
  rw [← mem_ordMeaning _ _ hc]
  have : ordMeaning spec.prodOrg.H spec.prodOrg.μ ⟨0, by decide⟩ = [.tup [.atom 100, .atom 200]] := by
    decide
  rw [this]; simp

/-- **Constituent, not member**: every bearer is a constituent of the root, none is a member. -/
theorem const_not_member (b : Nat) (hb : b = 100 ∨ b = 200) :
    ConstituentOf spec.prodOrg.H spec.prodOrg.μ ⟨0, by decide⟩ b ∧
      ¬ OrdMeans spec.prodOrg.H spec.prodOrg.μ ⟨0, by decide⟩ (.atom b) := by
  refine ⟨?_, not_means_atom_of_partitioned _ _ root_partitioned b⟩
  rw [← Cascade.Org.mem_constSet spec.prodOrg spec.prod_acyclic]
  rcases hb with rfl | rfl <;> decide

/-- **Annihilation**: a third perspective with no classified bearer empties the root's meaning,
while the root's constituents are unchanged. -/
def spec0 : Spec := { spec with np := 3, ks := [0, 1, 2] }

theorem annihilated :
    spec0.prodOrg.wellFormed = true ∧
      ordMeaning spec0.prodOrg.H spec0.prodOrg.μ ⟨0, by decide⟩ = [] ∧
      spec0.prodOrg.constSet ⟨0, by decide⟩ = [100, 200] := by decide


/-- **The cross-perspective premise of `prod_shared_not_disjointSource` is needed**: a bearer in two
classes of the *same* perspective (`100` in classes `0`, `1` of perspective `0`) leaves the product
organization well formed; and its root still means tuples, the overlapping bearer appearing as a
value of the first component (the executable interpreter lists that tuple once per class through
which it is reached, hence `dedup`). -/
def specW : Spec where
  np := 2
  ks := [0, 0, 1]
  bs := [100, 200]
  cls k b := ((k == 0 || k == 1) && b == 100) || (k == 2 && b == 200)

theorem overlap_within_perspective :
    specW.prodOrg.wellFormed = true ∧
      (ordMeaning specW.prodOrg.H specW.prodOrg.μ ⟨0, by decide⟩).dedup = [.tup [.atom 100, .atom 200]] := by
  decide

end Px

/-! ### Nested orthogonality (`Nx`), hand-built: a partitioned blob inside a partitioned blob -/

namespace Nx
/-- `0` root, partitioned into `1` and `2`; `1` partitioned into atoms `3` and `4`; `2` an atom.
Model: `3 ↦ [10]`, `4 ↦ [11]`, `2 ↦ [12]`. -/
def H : FinHigraph 5 :=
  ⟨fun x => match x.val with | 0 => [1, 2] | 1 => [3, 4] | _ => [],
   fun x y => if x.val = 0 then (if y.val = 1 then 0 else 1) else if x.val = 1 then (if y.val = 3 then 0 else 1) else 0,
   []⟩
def O : Cascade.Org := ⟨5, H, fun x => match x.val with | 2 => [12] | 3 => [10] | 4 => [11] | _ => []⟩

theorem wellFormed : O.wellFormed = true := by decide

/-- **Nested orthogonality gives nested tuples.** -/
theorem nested_meaning (v : Value Nat) :
    OrdMeans O.H O.μ ⟨0, by decide⟩ v ↔ v = .tup [.tup [.atom 10, .atom 11], .atom 12] := by
  rw [← mem_ordMeaning _ _ (Cascade.Org.acyclic_of_wellFormed O wellFormed)]
  have : ordMeaning O.H O.μ ⟨0, by decide⟩ = [.tup [.tup [.atom 10, .atom 11], .atom 12]] := by decide
  rw [this]; simp

/-- Component participation (the `inComponent` atom) at both levels. -/
theorem in_components :
    O.compMember ⟨0, by decide⟩ 0 10 = true ∧ O.compMember ⟨0, by decide⟩ 1 12 = true ∧
      O.compMember ⟨1, by decide⟩ 1 11 = true ∧ O.compMember ⟨1, by decide⟩ 1 10 = false := by decide

end Nx

end Organization.CellGen
