import CascadeMemory.Organization.ProductMeaning.OptionalComponents
import Mathlib.Data.Fin.VecNotation

/-!
# Nestings with shared nodes, over signature cells

A nested classification whose nodes may have several parents, presented with one atomic cell for each signature realized
by a listed bearer.  `leaf_meaning`, `union_meaning`, `asp_meaning` and `asp_nonempty_iff` give the meaning of every
node.  The organization is well formed iff no two children of an aspect node have a common bearer or a common strict
descendant (`wellFormed_iff`), whatever the repetitions in the listing.  A class shared by two aspect nodes is
admissible below a class node, and not when the two are components of one product (`sharedClass_wellFormed`).

A tree (`NestedClassification.NSpec`) with its bearer cells replaced by signature cells keeps every node's meaning
(`NSpec.signed_meaning_iff`) and constituents (`NSpec.signed_constituent_iff`), and is well formed iff `NoShare`,
without `Nodup` (`NSpec.signed_wellFormed_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.ProductMeaning.SharedNesting
open Cascade.FinHigraph NestedClassification _root_.Organization.CellGen

/-- An acyclic nested classification: every node lists its children, all of larger number.  A node may be the child of
several nodes.  Children listed at a leaf are ignored. -/
structure Nesting (m : ℕ) where
  kind : Fin m → Kind
  ch : Fin m → List (Fin m)
  nodup : ∀ i, (ch i).Nodup
  lt : ∀ i, ∀ j ∈ ch i, i < j
  /-- membership test at leaves -/
  test : Fin m → ℕ → Bool
  /-- listed bearers -/
  bs : List ℕ

namespace Nesting
variable {m : ℕ} (S : Nesting m)

/-- The signature of a bearer: the leaves that accept it. -/
def sig (b : ℕ) : List (Fin m) := (List.finRange m).filter fun l => S.kind l = .leaf ∧ S.test l b = true

/-- The signatures of the listed bearers, without repetition. -/
def sigs : List (List (Fin m)) := (S.bs.map S.sig).dedup

/-- The presentation: the nodes, then one cell per realized signature, below exactly the leaves in it.  The children
of an aspect node are its components. -/
def H : FinHigraph (m + S.sigs.length) where
  sub := Fin.addCases
    (fun i => if S.kind i = .leaf then
        ((List.finRange S.sigs.length).filter fun k => i ∈ S.sigs.get k).map (Fin.natAdd m)
      else (S.ch i).map (Fin.castAdd _))
    fun _ => []
  comp x y := Fin.addCases (fun i => if S.kind i = .asp then y.val else 0) (fun _ => 0) x
  edge := []

/-- A cell holds the listed bearers of its signature. -/
def μ : Fin (m + S.sigs.length) → List ℕ :=
  Fin.addCases (fun _ => []) fun k => S.bs.filter fun b => S.sig b = S.sigs.get k

def org : Org := ⟨_, S.H, S.μ⟩

abbrev node (i : Fin m) : Fin (m + S.sigs.length) := Fin.castAdd _ i
abbrev cell (k : Fin S.sigs.length) : Fin (m + S.sigs.length) := Fin.natAdd m k

/-- One step down, from a node that is not a leaf to a child. -/
def Step (i j : Fin m) : Prop := S.kind i ≠ .leaf ∧ j ∈ S.ch i

/-- Some leaf at or below `i` accepts the listed bearer `b`. -/
def Below (i : Fin m) (b : ℕ) : Prop :=
  b ∈ S.bs ∧ ∃ l, Relation.ReflTransGen S.Step i l ∧ S.kind l = .leaf ∧ S.test l b = true

/-- Different children of an aspect node have no common listed bearer and no common strict descendant. -/
def Separated : Prop :=
  ∀ i, S.kind i = .asp → ∀ y ∈ S.ch i, ∀ z ∈ S.ch i, y ≠ z →
    (∀ b, S.Below y b → ¬ S.Below z b) ∧
      ∀ a, Relation.TransGen S.Step y a → ¬ Relation.TransGen S.Step z a

theorem mem_sig {l : Fin m} {b : ℕ} : l ∈ S.sig b ↔ S.kind l = .leaf ∧ S.test l b = true := by simp [sig]

theorem exists_cell {b : ℕ} (hb : b ∈ S.bs) : ∃ k, S.sigs.get k = S.sig b :=
  List.mem_iff_get.1 (List.mem_dedup.2 (List.mem_map_of_mem hb))

theorem exists_bearer (k : Fin S.sigs.length) : ∃ b ∈ S.bs, S.sig b = S.sigs.get k :=
  List.mem_map.1 (List.mem_dedup.1 (S.sigs.get_mem k))

theorem mem_μ_cell {k : Fin S.sigs.length} {b : ℕ} : b ∈ S.μ (S.cell k) ↔ b ∈ S.bs ∧ S.sig b = S.sigs.get k := by
  simp [μ, cell]

theorem sub_cell (k : Fin S.sigs.length) : S.H.sub (S.cell k) = [] := by simp [H, cell]

theorem sub_leaf {i : Fin m} (h : S.kind i = .leaf) :
    S.H.sub (S.node i) = ((List.finRange S.sigs.length).filter fun k => i ∈ S.sigs.get k).map S.cell := by
  simp [H, node, h]

theorem sub_node {i : Fin m} (h : S.kind i ≠ .leaf) : S.H.sub (S.node i) = (S.ch i).map S.node := by
  simp [H, node, h]

theorem mem_sub_node {i : Fin m} {a : Fin (m + S.sigs.length)} : a ∈ S.H.sub (S.node i) ↔
    (∃ j, S.Step i j ∧ a = S.node j) ∨ ∃ k, S.kind i = .leaf ∧ i ∈ S.sigs.get k ∧ a = S.cell k := by
  by_cases h : S.kind i = .leaf
  · simp [S.sub_leaf h, Step, h, eq_comm]
  · simp [S.sub_node h, Step, h, eq_comm]

theorem acyclic : S.H.acyclicCheck = true := by
  refine S.H.check_of_acyclic (S.H.acyclic_of_rank (r := fun x => m + S.sigs.length - x.val) fun x y hy => ?_)
  induction x using Fin.addCases with
  | right k => simp [H] at hy
  | left i =>
    rcases S.mem_sub_node.1 hy with ⟨j, hj, rfl⟩ | ⟨k, -, -, rfl⟩
    · have := S.lt i j hj.2; simp only [node, Fin.val_castAdd]; omega
    · simp only [cell, Fin.val_castAdd, Fin.val_natAdd]; omega

theorem subStar_node {i : Fin m} {a : Fin (m + S.sigs.length)} : S.H.SubStar (S.node i) a ↔
    ∃ l, Relation.ReflTransGen S.Step i l ∧
      (a = S.node l ∨ ∃ k, S.kind l = .leaf ∧ l ∈ S.sigs.get k ∧ a = S.cell k) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨i, .refl, .inl rfl⟩
    | tail _ hs ih =>
      obtain ⟨l, hl, rfl | ⟨k, -, -, rfl⟩⟩ := ih
      · rcases S.mem_sub_node.1 hs with ⟨j, hj, rfl⟩ | h
        · exact ⟨j, hl.tail hj, .inl rfl⟩
        · exact ⟨l, hl, .inr h⟩
      · have : _ ∈ S.H.sub _ := hs
        simp [S.sub_cell] at this
  · rintro ⟨l, hl, h⟩
    have key : S.H.SubStar (S.node i) (S.node l) := hl.lift S.node fun a b h => S.mem_sub_node.2 (.inl ⟨b, h, rfl⟩)
    rcases h with rfl | h
    · exact key
    · exact key.tail (S.mem_sub_node.2 (.inr h))

theorem constituent_iff (i : Fin m) (b : ℕ) : ConstituentOf S.H S.μ (S.node i) b ↔ S.Below i b := by
  constructor
  · rintro ⟨a, ha, -, hb⟩
    obtain ⟨l, hl, rfl | ⟨k, h1, h2, rfl⟩⟩ := S.subStar_node.1 ha
    · simp [μ, node] at hb
    · obtain ⟨hb, e⟩ := S.mem_μ_cell.1 hb
      exact ⟨hb, l, hl, S.mem_sig.1 (e ▸ h2)⟩
  · rintro ⟨hb, l, hl, h⟩
    obtain ⟨k, hk⟩ := S.exists_cell hb
    exact ⟨S.cell k, S.subStar_node.2 ⟨l, hl, .inr ⟨k, h.1, hk ▸ S.mem_sig.2 h, rfl⟩⟩, S.sub_cell k,
      S.mem_μ_cell.2 ⟨hb, hk.symm⟩⟩

theorem subPlus_node {i a : Fin m} : S.H.SubPlus (S.node i) (S.node a) ↔ Relation.TransGen S.Step i a := by
  constructor
  · intro h
    obtain ⟨p, hp, ha⟩ := Relation.TransGen.tail'_iff.1 h
    obtain ⟨l, hl, rfl | ⟨k, -, -, rfl⟩⟩ := S.subStar_node.1 hp
    · rcases S.mem_sub_node.1 ha with ⟨j, hj, e⟩ | ⟨k, -, -, e⟩
      · obtain rfl : a = j := Fin.castAdd_injective _ _ e
        exact Relation.TransGen.tail'_iff.2 ⟨l, hl, hj⟩
      · have := congrArg Fin.val e; simp [node, cell] at this; omega
    · have : _ ∈ S.H.sub _ := ha
      simp [S.sub_cell] at this
  · exact fun h => h.lift S.node fun a b h => S.mem_sub_node.2 (.inl ⟨b, h, rfl⟩)

theorem subPlus_cell {i : Fin m} {k : Fin S.sigs.length} {b : ℕ} (hb : b ∈ S.bs) (e : S.sig b = S.sigs.get k) :
    S.H.SubPlus (S.node i) (S.cell k) ↔ S.Below i b := by
  have hne : S.cell k ≠ S.node i := fun e => by have := congrArg Fin.val e; simp [node, cell] at this; omega
  have : S.H.SubPlus (S.node i) (S.cell k) ↔ S.H.SubStar (S.node i) (S.cell k) :=
    ⟨Relation.TransGen.to_reflTransGen, fun h => (Relation.reflTransGen_iff_eq_or_transGen.1 h).resolve_left hne⟩
  rw [this, S.subStar_node]
  constructor
  · rintro ⟨l, hl, h | ⟨k', -, h2, h⟩⟩
    · have := congrArg Fin.val h; simp [node, cell] at this; omega
    · obtain rfl : k = k' := Fin.natAdd_injective _ _ h
      exact ⟨hb, l, hl, S.mem_sig.1 (e ▸ h2)⟩
  · rintro ⟨-, l, hl, h⟩; exact ⟨l, hl, .inr ⟨k, h.1, e ▸ S.mem_sig.2 h, rfl⟩⟩

theorem comp_node (i : Fin m) (y : Fin (m + S.sigs.length)) :
    S.H.comp (S.node i) y = if S.kind i = .asp then y.val else 0 := by simp [H, node]

theorem wellFormed_iff : S.org.wellFormed = true ↔ S.Separated := by
  have hat : S.org.atomicPairs = true := by
    simp only [Org.atomicPairs, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    intro x y
    by_cases hxy : x = y
    · exact .inl (.inl (.inl hxy))
    refine .inr fun b hx hy => hxy ?_
    change b ∈ S.μ x at hx; change b ∈ S.μ y at hy
    induction x using Fin.addCases with
    | left i => simp [μ] at hx
    | right k =>
      induction y using Fin.addCases with
      | left i => simp [μ] at hy
      | right k' =>
        have := (S.mem_μ_cell.1 hx).2.symm.trans (S.mem_μ_cell.1 hy).2
        rw [(List.nodup_dedup _).injective_get this]
  rw [Org.wellFormed_eq_pairs, hat, Bool.and_true, show S.org.H.acyclicCheck = true from S.acyclic, Bool.true_and]
  change S.H.disjointSource = true ↔ _
  have hd : ∀ {x a}, a ∈ S.H.desc x ↔ S.H.SubPlus x a := S.H.mem_desc_iff S.acyclic _ _
  simp only [disjointSource, decide_eq_true_eq]
  constructor
  · intro h i hi y hy z hz hyz
    have hs : ∀ {w}, w ∈ S.ch i → S.node w ∈ S.H.sub (S.node i) := fun hw =>
      S.mem_sub_node.2 (.inl ⟨_, ⟨by simp [hi], hw⟩, rfl⟩)
    have := h _ _ (hs hy) _ (hs hz) (by simpa [S.comp_node, hi, Fin.ext_iff] using hyz)
    refine ⟨fun b hb hb' => ?_,
      fun a ha ha' => this (S.node a) (hd.2 (S.subPlus_node.2 ha)) (hd.2 (S.subPlus_node.2 ha'))⟩
    obtain ⟨k, hk⟩ := S.exists_cell hb.1
    exact this (S.cell k) (hd.2 ((S.subPlus_cell hb.1 hk.symm).2 hb)) (hd.2 ((S.subPlus_cell hb.1 hk.symm).2 hb'))
  · intro h x y hy z hz hc a ha ha'
    induction x using Fin.addCases with
    | right k => simp [H] at hy
    | left i =>
      by_cases hi : S.kind i = .asp
      swap
      · simp [S.comp_node, hi] at hc
      have hl : S.kind i ≠ .leaf := by simp [hi]
      rw [show S.H.sub (Fin.castAdd _ i) = _ from S.sub_node hl, List.mem_map] at hy hz
      obtain ⟨y, hy, rfl⟩ := hy
      obtain ⟨z, hz, rfl⟩ := hz
      obtain ⟨h1, h2⟩ := h i hi y hy z hz (by rintro rfl; exact hc rfl)
      induction a using Fin.addCases with
      | left a => exact h2 a (S.subPlus_node.1 (hd.1 ha)) (S.subPlus_node.1 (hd.1 ha'))
      | right k =>
        obtain ⟨b, hb, e⟩ := S.exists_bearer k
        exact h1 b ((S.subPlus_cell hb e).1 (hd.1 ha)) ((S.subPlus_cell hb e).1 (hd.1 ha'))

/-! ### Meaning at every node -/

theorem labels_asp {i : Fin m} (hi : S.kind i = .asp) : S.H.labels (S.node i) = (S.ch i).map Fin.val := by
  rw [labels, S.sub_node (by simp [hi]), List.map_map]
  simp only [Function.comp_def, S.comp_node, hi, if_true, Fin.val_castAdd]
  exact ((S.nodup i).map Fin.val_injective).dedup

theorem labels_length {i : Fin m} (hi : S.kind i ≠ .asp) : (S.H.labels (S.node i)).length ≤ 1 := by
  refine len_le_one (List.nodup_dedup _) fun c hc => ?_
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hc)
  rw [S.comp_node, if_neg hi]

theorem leaf_meaning {i : Fin m} (hi : S.kind i = .leaf) (v : Value ℕ) :
    OrdMeans S.H S.μ (S.node i) v ↔ ∃ b ∈ S.bs, v = .atom b ∧ S.test i b = true := by
  have hp : S.H.partitioned (S.node i) = false := by
    have := S.labels_length (i := i) (by simp [hi]); simp [partitioned]; omega
  constructor
  · intro h
    rcases ordMeans_cases _ _ h with ⟨-, d, hd, -⟩ | ⟨-, -, y, hy, hm⟩ | ⟨h, -⟩
    · simp [μ, node] at hd
    · rw [S.sub_leaf hi, List.mem_map] at hy
      obtain ⟨k, hk, rfl⟩ := hy
      obtain ⟨b, hb, rfl⟩ := (ordMeans_atomic_iff _ _ (S.sub_cell k) v).1 hm
      obtain ⟨hb, e⟩ := S.mem_μ_cell.1 hb
      exact ⟨b, hb, rfl, (S.mem_sig.1 (e ▸ by simpa using hk)).2⟩
    · simp [hp] at h
  · rintro ⟨b, hb, rfl, ht⟩
    obtain ⟨k, hk⟩ := S.exists_cell hb
    have hs : S.cell k ∈ S.H.sub (S.node i) := S.mem_sub_node.2 (.inr ⟨k, hi, hk ▸ S.mem_sig.2 ⟨hi, ht⟩, rfl⟩)
    exact .union (List.ne_nil_of_mem hs) hp hs (.atom (S.sub_cell k) (S.mem_μ_cell.2 ⟨hb, hk.symm⟩))

theorem union_meaning {i : Fin m} (hl : S.kind i ≠ .leaf) (hi : S.kind i = .asp → (S.ch i).length ≤ 1) (v : Value ℕ) :
    OrdMeans S.H S.μ (S.node i) v ↔ ∃ j ∈ S.ch i, OrdMeans S.H S.μ (S.node j) v := by
  have hp : S.H.partitioned (S.node i) = false := by
    have : (S.H.labels (S.node i)).length ≤ 1 := by
      by_cases h : S.kind i = .asp
      · simpa [S.labels_asp h] using hi h
      · exact S.labels_length h
    simp [partitioned]; omega
  constructor
  · intro h
    rcases ordMeans_cases _ _ h with ⟨-, d, hd, -⟩ | ⟨-, -, y, hy, hm⟩ | ⟨h, -⟩
    · simp [μ, node] at hd
    · rw [S.sub_node hl, List.mem_map] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      exact ⟨j, hj, hm⟩
    · simp [hp] at h
  · rintro ⟨j, hj, h⟩
    have hs : S.node j ∈ S.H.sub (S.node i) := by rw [S.sub_node hl]; exact List.mem_map_of_mem hj
    exact .union (List.ne_nil_of_mem hs) hp hs h

theorem asp_meaning {i : Fin m} (hi : S.kind i = .asp) (h2 : 2 ≤ (S.ch i).length) (v : Value ℕ) :
    OrdMeans S.H S.μ (S.node i) v ↔
      ∃ vs, v = .tup vs ∧ List.Forall₂ (fun j => OrdMeans S.H S.μ (S.node j)) (S.ch i) vs := by
  rw [ordMeans_partitioned_iff _ _ (by simpa [partitioned, S.labels_asp hi] using h2), S.labels_asp hi]
  simp only [List.forall₂_map_left_iff]
  refine exists_congr fun vs => and_congr_right fun _ => forall₂_congr_mem fun j hj w => ?_
  have : ∀ y, y ∈ S.H.component (S.node i) j.val ↔ y = S.node j := by
    intro y
    simp only [mem_component_iff, S.sub_node (i := i) (by simp [hi]), S.comp_node, hi, if_true, List.mem_map]
    exact ⟨fun h => Fin.ext h.2, by rintro rfl; exact ⟨⟨j, hj, rfl⟩, rfl⟩⟩
  simp [this]

theorem asp_nonempty_iff {i : Fin m} (hi : S.kind i = .asp) (h2 : 2 ≤ (S.ch i).length) :
    (∃ v, OrdMeans S.H S.μ (S.node i) v) ↔ ∀ j ∈ S.ch i, ∃ v, OrdMeans S.H S.μ (S.node j) v := by
  have := OptionalComponents.hprod_nonempty_iff ((S.ch i).map fun j => OrdMeans S.H S.μ (S.node j))
  simp only [OptionalComponents.HProd, List.forall₂_map_left_iff, List.forall_mem_map] at this
  rw [← this]
  simp only [S.asp_meaning hi h2]
  exact ⟨fun ⟨_, vs, _, h⟩ => ⟨vs, h⟩, fun ⟨vs, h⟩ => ⟨_, vs, rfl, h⟩⟩

/-- Two aspect nodes, `1` and `2`, share the class node `3`, which holds `10`; the leaves `4` and `5` hold `20` and
`30`.  The root is of the given kind. -/
def sharedClass (k : Kind) : Nesting 7 where
  kind := ![k, .asp, .asp, .cls, .leaf, .leaf, .leaf]
  ch := ![[1, 2], [3, 4], [3, 5], [6], [], [], []]
  nodup := by decide
  lt := by decide
  test l b := (l == 4 && b == 20) || (l == 5 && b == 30) || (l == 6 && b == 10)
  bs := [10, 20, 30]

theorem sharedClass_wellFormed :
    (sharedClass .cls).org.wellFormed = true ∧ (sharedClass .asp).org.wellFormed = false := by decide +kernel

end Nesting

/-! ### Trees -/

open Nesting

/-- A tree with its bearer cells replaced by signature cells. -/
def _root_.Cascade.Organization.ProductMeaning.NestedClassification.NSpec.signed (S : NSpec) : Nesting S.m where
  kind i := S.kind i
  ch i := toFin S.m (S.tkids i)
  nodup i := by
    refine List.Nodup.of_map Fin.val ?_
    rw [toFin_map_val fun v hv => (S.mem_tkids.1 hv).1]; exact S.tkids_nodup _
  lt i j hj := S.lt_of_mem_tkids (mem_toFin.1 hj)
  test l b := S.test l b
  bs := S.bs

end Cascade.Organization.ProductMeaning.SharedNesting

namespace Cascade.Organization.ProductMeaning.NestedClassification.NSpec
open Cascade.FinHigraph _root_.Organization.CellGen SharedNesting
variable (S : NSpec)

theorem signed_step {i j : Fin S.m} : S.signed.Step i j ↔ S.TStep i j := by
  unfold Nesting.Step TStep
  by_cases h : S.kind i = .leaf
  · simp only [signed, h, ne_eq, not_true, false_and, false_iff, S.subN_leaf i.2 h, S.mem_cells]
    rintro ⟨⟨k, -, -, e⟩, h⟩; omega
  · simp [signed, h, S.subN_nonleaf i.2 h, mem_toFin]

theorem signed_star {i l : Fin S.m} : Relation.ReflTransGen S.signed.Step i l ↔ S.TStar i l := by
  refine ⟨fun h => h.lift Fin.val fun _ _ => S.signed_step.1, fun h => ?_⟩
  suffices ∀ j, S.TStar i j → ∀ hj : j < S.m, Relation.ReflTransGen S.signed.Step i ⟨j, hj⟩ from this l h l.2
  intro j h
  induction h with
  | refl => exact fun _ => .refl
  | tail _ hs ih => exact fun hj => (ih (S.lt_m_of_mem_subN hs.1)).tail (S.signed_step.2 hs)

theorem signed_below {i : Fin S.m} {b : ℕ} : S.signed.Below i b ↔ S.Below i b := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨l, h, h1, h2⟩; exact ⟨l, S.signed_star.1 h, l.2, h1, h2⟩
  · rintro ⟨l, h, hl, h1, h2⟩; exact ⟨⟨l, hl⟩, S.signed_star.2 h, h1, h2⟩

theorem signed_wellFormed_iff : S.signed.org.wellFormed = true ↔ S.NoShare := by
  rw [Nesting.wellFormed_iff]
  constructor
  · intro h x hx hk y hy z hz hyz b hb hb'
    have hy' := (S.mem_tkids.1 hy).1
    have hz' := (S.mem_tkids.1 hz).1
    exact (h ⟨x, hx⟩ hk ⟨y, hy'⟩ (mem_toFin.2 hy) ⟨z, hz'⟩ (mem_toFin.2 hz) (by simpa using hyz)).1 b
      (S.signed_below.2 hb) (S.signed_below.2 hb')
  · intro h i hi y hy z hz hyz
    have hy := mem_toFin.1 hy
    have hz := mem_toFin.1 hz
    refine ⟨fun b hb hb' => h i i.2 hi y hy z hz (fun e => hyz (Fin.ext e)) b (S.signed_below.1 hb)
      (S.signed_below.1 hb'), fun a ha ha' => ?_⟩
    have hN : ∀ w : Fin S.m, w.val < S.N := fun w => by unfold N; omega
    have hk : S.kind i ≠ .leaf := by rw [show S.kind i = .asp from hi]; decide
    refine S.no_shared_tree (x := ⟨i, hN i⟩) (y := ⟨y, hN y⟩) (z := ⟨z, hN z⟩) (a := ⟨a, hN a⟩) ?_ ?_
      (fun e => hyz (Fin.ext (congrArg (fun w : Fin S.N => w.val) e))) a.2
      ((S.subStar_iff_tstar a.2).2 (S.signed_star.1 ha.to_reflTransGen))
      ((S.subStar_iff_tstar a.2).2 (S.signed_star.1 ha'.to_reflTransGen))
    all_goals rwa [S.mem_sub, S.subN_nonleaf i.2 hk]

theorem signed_constituent_iff (i : Fin S.m) (b : ℕ) :
    ConstituentOf S.signed.H S.signed.μ (S.signed.node i) b ↔
      ConstituentOf S.H S.μF ⟨i, by unfold N; omega⟩ b := by
  rw [Nesting.constituent_iff, S.constituent_iff _ i.2, S.signed_below]

theorem signed_meaning_iff (i : Fin S.m) (v : Value ℕ) :
    OrdMeans S.signed.H S.signed.μ (S.signed.node i) v ↔ OrdMeans S.H S.μF ⟨i, by unfold N; omega⟩ v := by
  have hN : ∀ {w}, w < S.m → w < S.N := fun h => by unfold N; omega
  induction hd : S.m - i.val using Nat.strong_induction_on generalizing i v with
  | _ d ih =>
  have ih' : ∀ j : Fin S.m, j.val ∈ S.tkids i → ∀ w,
      OrdMeans S.signed.H S.signed.μ (S.signed.node j) w ↔ OrdMeans S.H S.μF ⟨j, hN j.2⟩ w := fun j hj w =>
    ih _ (by have := S.lt_of_mem_tkids hj; omega) j w rfl
  have hlen : (S.signed.ch i).length = (S.tkids i).length := by
    rw [← congrArg List.length (toFin_map_val (l := S.tkids i) fun v hv => (S.mem_tkids.1 hv).1), List.length_map]; rfl
  have hu : (∃ j ∈ S.signed.ch i, OrdMeans S.signed.H S.signed.μ (S.signed.node j) v) ↔
      ∃ y : Fin S.N, y.val ∈ S.tkids i ∧ OrdMeans S.H S.μF y v := by
    constructor
    · rintro ⟨j, hj, h⟩; exact ⟨⟨j, hN j.2⟩, (mem_toFin.1 hj : j.val ∈ _), (ih' j (mem_toFin.1 hj) v).1 h⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨⟨y, (S.mem_tkids.1 hy).1⟩, mem_toFin.2 hy, (ih' ⟨y, (S.mem_tkids.1 hy).1⟩ hy v).2 h⟩
  rcases hk : S.kind i with _ | _ | _
  · rw [Nesting.leaf_meaning _ hk, S.leaf_meaning i.2 hk]
    exact ⟨fun ⟨b, h1, h2, h3⟩ => ⟨b, h2, h1, h3⟩, fun ⟨b, h2, h1, h3⟩ => ⟨b, h1, h2, h3⟩⟩
  · rw [Nesting.union_meaning _ (by simp [signed, hk]) (by simp [signed, hk]), S.cls_meaning i.2 hk, hu]
  · by_cases h2 : 2 ≤ (S.tkids i).length
    · rw [Nesting.asp_meaning _ hk (by omega), S.asp_meaning i.2 hk h2]
      refine exists_congr fun vs => and_congr_right fun _ => ?_
      rw [← show (S.signed.ch i).map Fin.val = S.tkids i from toFin_map_val fun v hv => (S.mem_tkids.1 hv).1,
        List.forall₂_map_left_iff]
      refine forall₂_congr_mem fun j hj w => (ih' j (mem_toFin.1 hj) w).trans ?_
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨y, e, h⟩ => by obtain rfl : y = ⟨j, hN j.2⟩ := Fin.ext e; exact h⟩
    · rw [Nesting.union_meaning _ (by simp [signed, hk]) (fun _ => by omega),
        S.asp_meaning_small (x := ⟨i, hN i.2⟩) i.2 hk (Nat.le_of_lt_succ (not_le.1 h2)), hu]

end Cascade.Organization.ProductMeaning.NestedClassification.NSpec
