import Organization.ProductMeaning

/-!
# A002 — nested product presentations generated from a nested classification

A *nested classification* (`NSpec`) is a finite tree of nodes `0 … m-1` (root `0`; the parent of
`j ≠ 0` is `par j < j`), each node an *aspect node* (orthogonal: its children are components), a
*class node* (unpartitioned: its children are subclasses) or a *leaf* (carrying a membership test
on listed bearers).  Its generated presentation `NSpec.H` has one blob per tree node and one atomic
*bearer cell* per listed bearer (blob `m + k` holds `bs[k]`), placed below every leaf whose test
accepts it.  Only aspect nodes get distinct component labels (`comp x y = y`).

Theorems (all for every `NSpec`):
* `wellFormed_iff`: well formed iff the listing has no duplicates and at every aspect node no
  listed bearer lies below two different components (`NoShare`, generalizing `Spec.OnePersp`).
* `leaf_meaning`, `cls_meaning`, `asp_meaning`, `asp_meaning_small`: the label-ordered meaning
  (`Cascade.FinHigraph.OrdMeans`) at every tree node.
* `asp_empty_iff`, `cls_empty_iff`, `leaf_empty_iff`: annihilation with converse at every aspect
  node with at least two components; a class node is empty iff all its children are.
-/

namespace A002.Nested
open Cascade Cascade.FinHigraph Organization.CellGen

inductive Kind | leaf | cls | asp
  deriving DecidableEq, Repr

/-- A finite nested classification. -/
structure NSpec where
  /-- number of tree nodes; node `0` is the root -/
  m : ℕ
  kind : ℕ → Kind
  /-- supplied parent; the effective parent is `par` -/
  parent : ℕ → ℕ
  /-- membership test at leaves -/
  test : ℕ → ℕ → Bool
  /-- listed bearers -/
  bs : List ℕ

namespace NSpec
variable (S : NSpec)

/-- Effective parent: the supplied one if it is smaller, else the root. -/
def par (j : ℕ) : ℕ := if S.parent j < j then S.parent j else 0

theorem par_lt {j : ℕ} (hj : j ≠ 0) : S.par j < j := by
  unfold par; split_ifs with h
  · exact h
  · omega

/-- Tree children of node `i`. -/
def tkids (i : ℕ) : List ℕ := (List.range S.m).filter (fun j => j != 0 && S.par j == i)

theorem mem_tkids {i j : ℕ} : j ∈ S.tkids i ↔ j < S.m ∧ j ≠ 0 ∧ S.par j = i := by
  simp [tkids]

theorem tkids_nodup (i : ℕ) : (S.tkids i).Nodup := List.nodup_range.filter _

theorem lt_of_mem_tkids {i j : ℕ} (h : j ∈ S.tkids i) : i < j := by
  obtain ⟨-, h0, rfl⟩ := S.mem_tkids.1 h; exact S.par_lt h0

/-- Number of blobs: tree nodes and one cell per listed bearer. -/
def N : ℕ := S.m + S.bs.length

/-- Cells accepted by the test of node `i`. -/
def cells (i : ℕ) : List ℕ :=
  ((List.range S.bs.length).filter (fun k => S.test i (S.bs.getD k 0))).map (S.m + ·)

theorem mem_cells {i c : ℕ} :
    c ∈ S.cells i ↔ ∃ k < S.bs.length, S.test i (S.bs.getD k 0) = true ∧ c = S.m + k := by
  simp only [cells, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨k, h1, h2, rfl⟩
  · rintro ⟨k, h1, h2, rfl⟩; exact ⟨k, ⟨h1, h2⟩, rfl⟩

/-- Immediate subblobs, as numbers. -/
def subN (x : ℕ) : List ℕ :=
  if x < S.m then (if S.kind x = .leaf then S.cells x else S.tkids x) else []

/-- The generated presentation. -/
def H : FinHigraph S.N where
  sub x := toFin S.N (S.subN x.val)
  comp x y := if x.val < S.m ∧ S.kind x.val = .asp then y.val else 0
  edge := []

def μN (x : ℕ) : List ℕ := if S.m ≤ x then [S.bs.getD (x - S.m) 0] else []

def μF (x : Fin S.N) : List ℕ := S.μN x.val

/-- The generated interpreted organization. -/
def org : Org := ⟨S.N, S.H, S.μF⟩

/-! ### Basic structure -/

theorem mem_sub {x y : Fin S.N} : y ∈ S.H.sub x ↔ y.val ∈ S.subN x.val := mem_toFin

theorem lt_m_of_mem_subN {x j : ℕ} (h : j ∈ S.subN x) : x < S.m := by
  unfold subN at h; split_ifs at h with h1
  · exact h1
  · exact h1
  · simp at h

theorem subN_gt {x j : ℕ} (h : j ∈ S.subN x) : x < j ∧ j < S.N := by
  have hx := S.lt_m_of_mem_subN h
  unfold subN at h; rw [if_pos hx] at h
  split_ifs at h with hl
  · obtain ⟨k, hk, -, rfl⟩ := S.mem_cells.1 h; unfold N; omega
  · have := S.lt_of_mem_tkids h; have := (S.mem_tkids.1 h).1; unfold N; omega

theorem subN_of_ge {x : ℕ} (hx : S.m ≤ x) : S.subN x = [] := by
  unfold subN; rw [if_neg (by omega)]

theorem subN_leaf {x : ℕ} (hx : x < S.m) (hk : S.kind x = .leaf) : S.subN x = S.cells x := by
  unfold subN; rw [if_pos hx, if_pos hk]

theorem subN_nonleaf {x : ℕ} (hx : x < S.m) (hk : S.kind x ≠ .leaf) : S.subN x = S.tkids x := by
  unfold subN; rw [if_pos hx, if_neg hk]

theorem rankOK : S.H.RankOK (fun x => S.N - x.val) := by
  intro x y hy
  have := S.subN_gt (S.mem_sub.1 hy)
  have := y.2
  show S.N - y.val < S.N - x.val
  omega

theorem acyclic : S.H.acyclicCheck = true := S.H.acyclicCheck_iff.2 (S.H.acyclic_of_rank S.rankOK)

theorem subStar_le {u a : Fin S.N} (h : S.H.SubStar u a) : u.val ≤ a.val := by
  induction h with
  | refl => exact le_refl _
  | tail _ hs ih => exact le_trans ih (le_of_lt (S.subN_gt (S.mem_sub.1 hs)).1)

/-- A tree node has at most one parent blob. -/
theorem parent_unique {p q a : Fin S.N} (ha : a.val < S.m) (hp : a ∈ S.H.sub p)
    (hq : a ∈ S.H.sub q) : p = q := by
  have key : ∀ {p : Fin S.N}, a ∈ S.H.sub p → S.par a.val = p.val := by
    intro p hp
    have h := S.mem_sub.1 hp
    have hpm := S.lt_m_of_mem_subN h
    by_cases hk : S.kind p.val = .leaf
    · rw [S.subN_leaf hpm hk] at h
      obtain ⟨k, -, -, e⟩ := S.mem_cells.1 h; omega
    · rw [S.subN_nonleaf hpm hk] at h
      exact (S.mem_tkids.1 h).2.2
  exact Fin.ext ((key hp).symm.trans (key hq))

/-- Ancestors of a tree node form a chain. -/
theorem chain : ∀ (k : ℕ) (a : Fin S.N), a.val < k → a.val < S.m → ∀ u v : Fin S.N,
    S.H.SubStar u a → S.H.SubStar v a → S.H.SubStar u v ∨ S.H.SubStar v u
  | 0, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, a, hk, ham, u, v, hu, hv => by
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hu with rfl | ⟨p, hup, hpa⟩
    · exact Or.inr hv
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hv with rfl | ⟨p', hvp, hpa'⟩
    · exact Or.inl hu
    have e : p = p' := S.parent_unique ham hpa hpa'
    subst e
    have hlt := (S.subN_gt (S.mem_sub.1 hpa)).1
    exact chain k p (by omega) (by omega) u v hup hvp

/-- Two different children of one node share no reflexive descendant that is a tree node. -/
theorem no_shared_tree {x y z : Fin S.N} (hy : y ∈ S.H.sub x) (hz : z ∈ S.H.sub x) (hyz : y ≠ z)
    {a : Fin S.N} (ha : a.val < S.m) (h1 : S.H.SubStar y a) (h2 : S.H.SubStar z a) : False := by
  have side : ∀ {y z : Fin S.N}, y ∈ S.H.sub x → z ∈ S.H.sub x → y ≠ z → S.H.SubStar z a →
      S.H.SubStar y z → False := by
    intro y z hy hz hyz h2 h
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with rfl | ⟨p, hyp, hpz⟩
    · exact hyz rfl
    have hzm : z.val < S.m := lt_of_le_of_lt (S.subStar_le h2) ha
    have e : p = x := S.parent_unique hzm hpz hz
    subst e
    have := S.subStar_le hyp
    have := (S.subN_gt (S.mem_sub.1 hy)).1
    omega
  rcases S.chain (a.val + 1) a (by omega) ha y z h1 h2 with h | h
  · exact side hy hz hyz h2 h
  · exact side hz hy (Ne.symm hyz) h1 h

/-! ### Tree descent and the bearers below a node (spec level) -/

/-- One step of tree descent (to a tree child; leaves have none). -/
def TStep (i j : ℕ) : Prop := j ∈ S.subN i ∧ j < S.m

/-- Reflexive tree descent. -/
def TStar : ℕ → ℕ → Prop := Relation.ReflTransGen S.TStep

/-- Listed bearer `b` lies below node `y`: some leaf in the subtree of `y` accepts it. -/
def Below (y b : ℕ) : Prop :=
  b ∈ S.bs ∧ ∃ l, S.TStar y l ∧ l < S.m ∧ S.kind l = .leaf ∧ S.test l b = true

/-- **No sharing between components**: at every aspect node, no listed bearer lies below two
different children (components). -/
def NoShare : Prop :=
  ∀ x < S.m, S.kind x = .asp → ∀ y ∈ S.tkids x, ∀ z ∈ S.tkids x, y ≠ z →
    ∀ b, S.Below y b → S.Below z b → False

theorem subStar_iff_tstar {u a : Fin S.N} (ha : a.val < S.m) :
    S.H.SubStar u a ↔ S.TStar u.val a.val := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head u u' hs hrest ih =>
      refine Relation.ReflTransGen.head ⟨S.mem_sub.1 hs, ?_⟩ ih
      exact lt_of_le_of_lt (S.subStar_le hrest) ha
  · intro h
    suffices key : ∀ i j, S.TStar i j → ∀ u a : Fin S.N, u.val = i → a.val = j → S.H.SubStar u a from
      key _ _ h u a rfl rfl
    intro i j hij
    induction hij with
    | refl =>
      intro u a hu ha
      have e : u = a := Fin.ext (hu.trans ha.symm)
      subst e; exact Relation.ReflTransGen.refl
    | @tail k j _ hkj ih =>
      intro u a hu ha
      have hkm := S.lt_m_of_mem_subN hkj.1
      have hkN : k < S.N := by unfold N; omega
      refine Relation.ReflTransGen.tail (ih u ⟨k, hkN⟩ hu rfl) ?_
      show a ∈ S.H.sub ⟨k, hkN⟩
      rw [S.mem_sub, ha]; exact hkj.1

/-- Cells below a blob are exactly the bearers below it (as indices). -/
theorem subPlus_cell_iff (y : Fin S.N) {k : ℕ} (hk : k < S.bs.length) :
    S.H.SubPlus y ⟨S.m + k, by unfold N; omega⟩ ↔
      ∃ l, S.TStar y.val l ∧ l < S.m ∧ S.kind l = .leaf ∧ S.test l (S.bs.getD k 0) = true := by
  constructor
  · intro h
    obtain ⟨p, hyp, hpc⟩ := Relation.TransGen.tail'_iff.1 h
    have hc := S.mem_sub.1 hpc
    have hpm := S.lt_m_of_mem_subN hc
    by_cases hl : S.kind p.val = .leaf
    · rw [S.subN_leaf hpm hl] at hc
      obtain ⟨k', hk', ht, e⟩ := S.mem_cells.1 hc
      have : k' = k := by simp at e; omega
      subst this
      exact ⟨p.val, (S.subStar_iff_tstar hpm).1 hyp, hpm, hl, ht⟩
    · rw [S.subN_nonleaf hpm hl] at hc
      have := (S.mem_tkids.1 hc).1; simp at this
  · rintro ⟨l, hyl, hlm, hl, ht⟩
    have hlN : l < S.N := by unfold N; omega
    refine Relation.TransGen.tail'_iff.2 ⟨⟨l, hlN⟩, (S.subStar_iff_tstar hlm).2 hyl, ?_⟩
    show _ ∈ S.H.sub ⟨l, hlN⟩
    rw [S.mem_sub, S.subN_leaf hlm hl]
    exact S.mem_cells.2 ⟨k, hk, ht, rfl⟩

theorem getD_mem_bs {k : ℕ} (hk : k < S.bs.length) : S.bs.getD k 0 ∈ S.bs := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

theorem exists_index {b : ℕ} (hb : b ∈ S.bs) : ∃ k < S.bs.length, S.bs.getD k 0 = b := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 hb
  exact ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk]; exact e⟩

/-! ### Well-formedness -/

theorem comp_eq (x y : Fin S.N) :
    S.H.comp x y = if x.val < S.m ∧ S.kind x.val = .asp then y.val else 0 := rfl

theorem disjointSource_iff : S.H.disjointSource = true ↔ S.NoShare := by
  unfold FinHigraph.disjointSource
  rw [decide_eq_true_iff]
  constructor
  · intro h x hx hk y hy z hz hyz b ⟨hb, hby⟩ ⟨_, hbz⟩
    have hxN : x < S.N := by unfold N; omega
    have hym := (S.mem_tkids.1 hy).1
    have hzm := (S.mem_tkids.1 hz).1
    have hyN : y < S.N := by unfold N; omega
    have hzN : z < S.N := by unfold N; omega
    have hsub : ∀ w (hw : w < S.N), w ∈ S.tkids x → (⟨w, hw⟩ : Fin S.N) ∈ S.H.sub ⟨x, hxN⟩ := by
      intro w hw hwk
      rw [S.mem_sub, S.subN_nonleaf hx (by rw [hk]; decide)]; exact hwk
    obtain ⟨k, hk', rfl⟩ := S.exists_index hb
    have c1 := (S.subPlus_cell_iff ⟨y, hyN⟩ hk').2 hby
    have c2 := (S.subPlus_cell_iff ⟨z, hzN⟩ hk').2 hbz
    refine h ⟨x, hxN⟩ ⟨y, hyN⟩ (hsub y hyN hy) ⟨z, hzN⟩ (hsub z hzN hz) ?_ _
      ((S.H.mem_desc_iff S.acyclic _ _).2 c1) ((S.H.mem_desc_iff S.acyclic _ _).2 c2)
    rw [comp_eq, comp_eq]; simp only [hx, hk, and_self, ↓reduceIte]; exact hyz
  · intro hN x y hy z hz hc a ha ha'
    replace ha := (S.H.mem_desc_iff S.acyclic _ _).1 ha
    replace ha' := (S.H.mem_desc_iff S.acyclic _ _).1 ha'
    rw [comp_eq, comp_eq] at hc
    by_cases hxa : x.val < S.m ∧ S.kind x.val = .asp
    swap
    · simp only [hxa, ↓reduceIte] at hc; exact hc rfl
    simp only [hxa, ↓reduceIte] at hc
    obtain ⟨hx, hk⟩ := hxa
    have hyz : y ≠ z := fun e => hc (by rw [e])
    by_cases ham : a.val < S.m
    · exact S.no_shared_tree hy hz hyz ham (Relation.TransGen.to_reflTransGen ha)
        (Relation.TransGen.to_reflTransGen ha')
    · have hka : a.val - S.m < S.bs.length := by have := a.2; unfold N at this; omega
      have ea : a = ⟨S.m + (a.val - S.m), by unfold N; omega⟩ := Fin.ext (by simp; omega)
      rw [ea] at ha ha'
      obtain hby := (S.subPlus_cell_iff y hka).1 ha
      obtain hbz := (S.subPlus_cell_iff z hka).1 ha'
      have hnl : S.kind x.val ≠ .leaf := by rw [hk]; decide
      have hy' := S.mem_sub.1 hy; rw [S.subN_nonleaf hx hnl] at hy'
      have hz' := S.mem_sub.1 hz; rw [S.subN_nonleaf hx hnl] at hz'
      exact hN x.val hx hk y.val hy' z.val hz' hc _ ⟨S.getD_mem_bs hka, hby⟩
        ⟨S.getD_mem_bs hka, hbz⟩

theorem atomicPairs_prop : S.org.atomicPairs = true ↔
    ∀ x y : Fin S.N, x ≠ y → S.H.sub x = [] → S.H.sub y = [] → ∀ b ∈ S.μF x, b ∉ S.μF y := by
  simp only [Org.atomicPairs, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.contains_eq_any_beq,
    List.any_eq_false, ne_eq]
  constructor
  · intro h x y hxy hx hy b hbx hby
    rcases h x y with ((h1 | h1) | h1) | h1
    · exact hxy h1
    · exact h1 hx
    · exact h1 hy
    · exact h1 b hbx b hby rfl
  · intro h x y
    by_cases hxy : x = y
    · exact .inl (.inl (.inl hxy))
    by_cases hx : S.H.sub x = []
    · by_cases hy : S.H.sub y = []
      · right
        intro b hb c hc e; subst e
        exact h x y hxy hx hy b hb hc
      · exact .inl (.inr hy)
    · exact .inl (.inl (.inr hx))

theorem atomicPairs_iff : S.org.atomicPairs = true ↔ S.bs.Nodup := by
  rw [atomicPairs_prop]
  have hmu : ∀ x : Fin S.N, ∀ b, b ∈ S.μF x ↔ S.m ≤ x.val ∧ b = S.bs.getD (x.val - S.m) 0 := by
    intro x b; unfold μF μN; split_ifs with h <;> simp [h]
  have hcell : ∀ x : Fin S.N, S.m ≤ x.val → S.H.sub x = [] := by
    intro x hx; show toFin S.N (S.subN x.val) = []; rw [S.subN_of_ge hx]; rfl
  rw [List.nodup_iff_injective_get]
  constructor
  · intro h i j hij
    by_contra hne
    have hiN : S.m + i.val < S.N := by unfold N; omega
    have hjN : S.m + j.val < S.N := by unfold N; omega
    refine h ⟨_, hiN⟩ ⟨_, hjN⟩ (fun e => hne (Fin.ext (by simpa using e)))
      (hcell _ (by simp)) (hcell _ (by simp)) (S.bs.get i) ((hmu _ _).2 ⟨by simp, ?_⟩)
      ((hmu _ _).2 ⟨by simp, ?_⟩)
    · simp [List.getD_eq_getElem _ _ i.2]
    · rw [hij]; simp [List.getD_eq_getElem _ _ j.2]
  · intro h x y hxy hx hy b hbx hby
    obtain ⟨hxm, rfl⟩ := (hmu _ _).1 hbx
    obtain ⟨hym, e⟩ := (hmu _ _).1 hby
    have hxl : x.val - S.m < S.bs.length := by have := x.2; unfold N at this; omega
    have hyl : y.val - S.m < S.bs.length := by have := y.2; unfold N at this; omega
    rw [List.getD_eq_getElem _ _ hxl, List.getD_eq_getElem _ _ hyl] at e
    have := h (a₁ := ⟨_, hxl⟩) (a₂ := ⟨_, hyl⟩) e
    apply hxy; apply Fin.ext; simp at this; omega

/-- **Well-formedness of the nested product presentation, exactly.** -/
theorem wellFormed_iff : S.org.wellFormed = true ↔ S.bs.Nodup ∧ S.NoShare := by
  rw [Org.wellFormed_eq_pairs]
  have hc : S.org.H.acyclicCheck = true := S.acyclic
  rw [hc, Bool.true_and, Bool.and_eq_true, S.atomicPairs_iff]
  show S.H.disjointSource = true ∧ _ ↔ _
  rw [S.disjointSource_iff, and_comm]

/-! ### Meaning at every node -/

theorem tree_μ {x : Fin S.N} (hx : x.val < S.m) : S.μF x = [] := by
  unfold μF μN; rw [if_neg (by omega)]

theorem partitioned_false {x : Fin S.N} (h : ¬ (x.val < S.m ∧ S.kind x.val = .asp)) :
    S.H.partitioned x = false := by
  have hl : ((S.H.sub x).map (S.H.comp x)).dedup.length ≤ 1 := by
    apply len_le_one (List.nodup_dedup _)
    intro c hc
    simp only [List.mem_dedup, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    rw [comp_eq, if_neg h]
  unfold FinHigraph.partitioned FinHigraph.labels
  rw [decide_eq_false_iff_not]; omega

/-- A tree node that is not partitioned means the union of its subblobs' meanings (its own `μ`
is empty). -/
theorem union_meaning {x : Fin S.N} (hx : x.val < S.m) (hp : S.H.partitioned x = false)
    (v : Value ℕ) : OrdMeans S.H S.μF x v ↔ ∃ y ∈ S.H.sub x, OrdMeans S.H S.μF y v := by
  constructor
  · intro h
    rcases ordMeans_cases S.H S.μF h with ⟨_, d, hd, _⟩ | ⟨_, _, y, hy, hm⟩ | ⟨hpt, _⟩
    · rw [S.tree_μ hx] at hd; simp at hd
    · exact ⟨y, hy, hm⟩
    · rw [hp] at hpt; cases hpt
  · rintro ⟨y, hy, hm⟩
    exact OrdMeans.union (List.ne_nil_of_mem hy) hp hy hm

/-- A bearer cell means its bearer. -/
theorem cell_meaning {x : Fin S.N} (hx : S.m ≤ x.val) (v : Value ℕ) :
    OrdMeans S.H S.μF x v ↔ v = .atom (S.bs.getD (x.val - S.m) 0) := by
  have hs : S.H.sub x = [] := by
    show toFin S.N (S.subN x.val) = []; rw [S.subN_of_ge hx]; rfl
  rw [ordMeans_atomic_iff S.H S.μF hs]
  simp [μF, μN, hx]

/-- **Leaf**: a leaf means the listed bearers its test accepts. -/
theorem leaf_meaning {x : Fin S.N} (hx : x.val < S.m) (hk : S.kind x.val = .leaf) (v : Value ℕ) :
    OrdMeans S.H S.μF x v ↔ ∃ b, v = .atom b ∧ b ∈ S.bs ∧ S.test x.val b = true := by
  rw [S.union_meaning hx (S.partitioned_false (fun h => by rw [hk] at h; exact absurd h.2 (by decide))) v]
  constructor
  · rintro ⟨y, hy, hm⟩
    have hy' := S.mem_sub.1 hy
    rw [S.subN_leaf hx hk] at hy'
    obtain ⟨k, hkl, ht, e⟩ := S.mem_cells.1 hy'
    rw [S.cell_meaning (by omega), e, Nat.add_sub_cancel_left] at hm
    exact ⟨_, hm, S.getD_mem_bs hkl, ht⟩
  · rintro ⟨b, rfl, hb, ht⟩
    obtain ⟨k, hkl, rfl⟩ := S.exists_index hb
    refine ⟨⟨S.m + k, by unfold N; omega⟩, ?_, ?_⟩
    · rw [S.mem_sub, S.subN_leaf hx hk]; exact S.mem_cells.2 ⟨k, hkl, ht, rfl⟩
    · rw [S.cell_meaning (by simp)]; simp

theorem union_kids {x : Fin S.N} (hx : x.val < S.m) (hk : S.kind x.val ≠ .leaf)
    (hp : S.H.partitioned x = false) (v : Value ℕ) :
    OrdMeans S.H S.μF x v ↔ ∃ y : Fin S.N, y.val ∈ S.tkids x.val ∧ OrdMeans S.H S.μF y v := by
  rw [S.union_meaning hx hp]
  simp only [S.mem_sub, S.subN_nonleaf hx hk]

/-- **Class node**: the union of its children's meanings. -/
theorem cls_meaning {x : Fin S.N} (hx : x.val < S.m) (hk : S.kind x.val = .cls) (v : Value ℕ) :
    OrdMeans S.H S.μF x v ↔ ∃ y : Fin S.N, y.val ∈ S.tkids x.val ∧ OrdMeans S.H S.μF y v :=
  S.union_kids hx (by rw [hk]; decide)
    (S.partitioned_false (fun h => by rw [hk] at h; exact absurd h.2 (by decide))) v

theorem labels_asp {x : Fin S.N} (hx : x.val < S.m) (hk : S.kind x.val = .asp) :
    S.H.labels x = S.tkids x.val := by
  unfold FinHigraph.labels
  have hnl : S.kind x.val ≠ .leaf := by rw [hk]; decide
  have : (S.H.sub x).map (S.H.comp x) = (S.H.sub x).map Fin.val := by
    apply List.map_congr_left; intro y _; rw [comp_eq, if_pos ⟨hx, hk⟩]
  rw [this]
  show ((toFin S.N (S.subN x.val)).map Fin.val).dedup = _
  rw [toFin_map_val (fun v hv => (S.subN_gt hv).2), S.subN_nonleaf hx hnl]
  exact (S.tkids_nodup _).dedup

theorem partitioned_asp_iff {x : Fin S.N} (hx : x.val < S.m) (hk : S.kind x.val = .asp) :
    S.H.partitioned x = true ↔ 2 ≤ (S.tkids x.val).length := by
  unfold FinHigraph.partitioned; rw [S.labels_asp hx hk]; simp

theorem mem_component_asp {x : Fin S.N} (hx : x.val < S.m) (hk : S.kind x.val = .asp) (c : ℕ)
    (y : Fin S.N) : y ∈ S.H.component x c ↔ y.val ∈ S.tkids x.val ∧ y.val = c := by
  have hnl : S.kind x.val ≠ .leaf := by rw [hk]; decide
  rw [FinHigraph.mem_component_iff, S.mem_sub, S.subN_nonleaf hx hnl, comp_eq, if_pos ⟨hx, hk⟩]

/-- **Aspect node** with at least two components: the label-ordered tuples with one entry per
component (child), in child order, each entry drawn from that child's meaning. -/
theorem asp_meaning {x : Fin S.N} (hx : x.val < S.m) (hk : S.kind x.val = .asp)
    (h2 : 2 ≤ (S.tkids x.val).length) (v : Value ℕ) :
    OrdMeans S.H S.μF x v ↔ ∃ vs, v = .tup vs ∧
      List.Forall₂ (fun j w => ∃ y : Fin S.N, y.val = j ∧ OrdMeans S.H S.μF y w)
        (S.tkids x.val) vs := by
  rw [ordMeans_partitioned_iff S.H S.μF ((S.partitioned_asp_iff hx hk).2 h2), S.labels_asp hx hk]
  have hc : ∀ c ∈ S.tkids x.val, ∀ w, (∃ y ∈ S.H.component x c, OrdMeans S.H S.μF y w) ↔
      ∃ y : Fin S.N, y.val = c ∧ OrdMeans S.H S.μF y w := by
    intro c hc w
    simp only [S.mem_component_asp hx hk]
    constructor
    · rintro ⟨y, ⟨-, e⟩, hm⟩; exact ⟨y, e, hm⟩
    · rintro ⟨y, e, hm⟩; exact ⟨y, ⟨by rw [e]; exact hc, e⟩, hm⟩
  simp only [forall₂_congr_mem hc]

/-- **Aspect node with fewer than two components** is not partitioned in Harel's sense: it means
the union of its children (one child: that child's meaning, not 1-tuples; none: empty). -/
theorem asp_meaning_small {x : Fin S.N} (hx : x.val < S.m) (hk : S.kind x.val = .asp)
    (h1 : (S.tkids x.val).length ≤ 1) (v : Value ℕ) :
    OrdMeans S.H S.μF x v ↔ ∃ y : Fin S.N, y.val ∈ S.tkids x.val ∧ OrdMeans S.H S.μF y v := by
  have hp : S.H.partitioned x = false := by
    cases h : S.H.partitioned x
    · rfl
    · have := (S.partitioned_asp_iff hx hk).1 h; omega
  exact S.union_kids hx (by rw [hk]; decide) hp v

/-! ### Annihilation with converse, at every node -/

theorem exists_forall₂ {β : Type} {P : ℕ → β → Prop} :
    ∀ l : List ℕ, (∀ c ∈ l, ∃ w, P c w) → ∃ vs, List.Forall₂ P l vs
  | [], _ => ⟨[], .nil⟩
  | c :: l, h => by
    obtain ⟨w, hw⟩ := h c List.mem_cons_self
    obtain ⟨vs, hvs⟩ := exists_forall₂ l (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    exact ⟨w :: vs, .cons hw hvs⟩

theorem forall₂_left_mem {β : Type} {P : ℕ → β → Prop} :
    ∀ {l : List ℕ} {vs : List β}, List.Forall₂ P l vs → ∀ c ∈ l, ∃ w, P c w
  | [], _, _, c, hc => by simp at hc
  | _ :: _, _, .cons h1 h2, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨_, h1⟩
    · exact forall₂_left_mem h2 c hc

/-- **Annihilation with converse at every aspect node**: an aspect node with at least two
components has empty meaning iff some component has empty meaning. -/
theorem asp_empty_iff {x : Fin S.N} (hx : x.val < S.m) (hk : S.kind x.val = .asp)
    (h2 : 2 ≤ (S.tkids x.val).length) :
    (∀ v, ¬ OrdMeans S.H S.μF x v) ↔
      ∃ y : Fin S.N, y.val ∈ S.tkids x.val ∧ ∀ w, ¬ OrdMeans S.H S.μF y w := by
  constructor
  · intro h
    by_contra hne
    have hall : ∀ c ∈ S.tkids x.val, ∃ w, ∃ y : Fin S.N, y.val = c ∧ OrdMeans S.H S.μF y w := by
      intro c hc
      have hcN : c < S.N := by have := (S.mem_tkids.1 hc).1; unfold N; omega
      by_contra hw
      exact hne ⟨⟨c, hcN⟩, hc, fun w hm => hw ⟨w, _, rfl, hm⟩⟩
    obtain ⟨vs, hvs⟩ := exists_forall₂ _ hall
    exact h _ ((S.asp_meaning hx hk h2 _).2 ⟨vs, rfl, hvs⟩)
  · rintro ⟨y, hy, hno⟩ v hv
    obtain ⟨vs, -, hvs⟩ := (S.asp_meaning hx hk h2 v).1 hv
    obtain ⟨w, y', e, hm⟩ := forall₂_left_mem hvs _ hy
    have : y' = y := Fin.ext e
    subst this
    exact hno w hm

/-- **A class node is empty iff every child is** (no annihilation through class nodes). -/
theorem cls_empty_iff {x : Fin S.N} (hx : x.val < S.m) (hk : S.kind x.val = .cls) :
    (∀ v, ¬ OrdMeans S.H S.μF x v) ↔
      ∀ y : Fin S.N, y.val ∈ S.tkids x.val → ∀ w, ¬ OrdMeans S.H S.μF y w := by
  simp only [S.cls_meaning hx hk]
  constructor
  · intro h y hy w hw; exact h w ⟨y, hy, hw⟩
  · rintro h v ⟨y, hy, hw⟩; exact h y hy v hw

/-- A leaf is empty iff its test accepts no listed bearer. -/
theorem leaf_empty_iff {x : Fin S.N} (hx : x.val < S.m) (hk : S.kind x.val = .leaf) :
    (∀ v, ¬ OrdMeans S.H S.μF x v) ↔ ∀ b ∈ S.bs, S.test x.val b = false := by
  simp only [S.leaf_meaning hx hk]
  constructor
  · intro h b hb
    cases ht : S.test x.val b
    · rfl
    · exact absurd ⟨b, rfl, hb, ht⟩ (h (.atom b))
  · rintro h v ⟨b, rfl, hb, ht⟩; rw [h b hb] at ht; cases ht

/-- **Emptiness propagates upward through aspect nodes**: one empty component empties every
aspect ancestor reached through aspect nodes with at least two components. -/
theorem asp_empty_of_child {x y : Fin S.N} (hx : x.val < S.m) (hk : S.kind x.val = .asp)
    (h2 : 2 ≤ (S.tkids x.val).length) (hy : y.val ∈ S.tkids x.val)
    (hempty : ∀ w, ¬ OrdMeans S.H S.μF y w) : ∀ v, ¬ OrdMeans S.H S.μF x v :=
  (S.asp_empty_iff hx hk h2).2 ⟨y, hy, hempty⟩

/-- **...but not through class nodes**: one inhabited child keeps a class node inhabited. -/
theorem cls_nonempty_of_child {x y : Fin S.N} (hx : x.val < S.m) (hk : S.kind x.val = .cls)
    (hy : y.val ∈ S.tkids x.val) {w : Value ℕ} (hw : OrdMeans S.H S.μF y w) :
    OrdMeans S.H S.μF x w :=
  (S.cls_meaning hx hk w).2 ⟨y, hy, hw⟩

/-- Constituency of a node: the listed bearers below it (blind to aspect/class kinds). -/
theorem constituent_iff (y : Fin S.N) (hy : y.val < S.m) (b : ℕ) :
    ConstituentOf S.H S.μF y b ↔ S.Below y.val b := by
  constructor
  · rintro ⟨a, hya, hat, hb⟩
    by_cases ham : a.val < S.m
    · rw [S.tree_μ ham] at hb; simp at hb
    · have hka : a.val - S.m < S.bs.length := by have := a.2; unfold N at this; omega
      have hb' : b = S.bs.getD (a.val - S.m) 0 := by
        simpa [μF, μN, show S.m ≤ a.val by omega] using hb
      have hne : y ≠ a := fun e => by rw [← e] at ham; exact ham hy
      rcases (Relation.reflTransGen_iff_eq_or_transGen).1 hya with e | hp
      · exact absurd e.symm hne
      have ea : a = ⟨S.m + (a.val - S.m), by unfold N; omega⟩ := Fin.ext (by simp; omega)
      rw [ea] at hp
      exact ⟨hb' ▸ S.getD_mem_bs hka, by rw [hb']; exact (S.subPlus_cell_iff y hka).1 hp⟩
  · rintro ⟨hb, hby⟩
    obtain ⟨k, hk, rfl⟩ := S.exists_index hb
    have hp := (S.subPlus_cell_iff y hk).2 hby
    refine ⟨_, Relation.TransGen.to_reflTransGen hp, ?_, ?_⟩
    · show toFin S.N (S.subN (S.m + k)) = []; rw [S.subN_of_ge (by omega)]; rfl
    · simp [μF, μN]

end NSpec
end A002.Nested
