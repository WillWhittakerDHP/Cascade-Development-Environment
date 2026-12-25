import CascadeMemory.Withdrawal.Cuts.CutExactness
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Which separators suffice

Conditions with given scopes are put on configurations `K → V` with at least two values, and each half of a cut keeps
the conditions whose scope avoids the other side.  Composition is exact for all such conditions, all readings of the
closed sides and all withdrawals iff the reading of the separator distinguishes every two configurations that differ on
the separator and no scope meets both sides (`forall_cutEq_iff`).  Adding a set of coordinates to the separator restores
exactness for all conditions iff it is a vertex cover of the graph of pairs that some scope joins across the cut
(`forall_cutEq_enlarge_iff`); for finitely many coordinates the least size of a cover is the greatest number of edges in
a matching of that graph (`isGreatest_matching_crossing`).  Vertex covers that are minimal under inclusion can differ in
size: when the scopes join one left coordinate to each of the others, all on the right, that coordinate alone and the
set of the others are both minimal (`minimal_isVertexCover_star`).  For given conditions, readings and withdrawal,
adding more coordinates keeps exactness (`cutEq_enlarge_mono`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Cuts.TwoNode

open Windows

variable {K V ι T U U' : Type}

/-- The joint field after withdrawing `D` is the composition over `σ` of the two halves, each keeping the conditions
whose scope avoids the other side. -/
def CutEq (side : K → Side) (scope : ι → Set K) (σ : (K → V) → T) (E : ι → Set (K → V)) (a : (K → V) → U)
    (b : (K → V) → U') (D : Set ι) : Prop :=
  (fun x => (a x, b x)) '' J Set.univ (fun _ x => x) E D =
    field σ σ a b (J Set.univ (fun _ x => x) E (D ∪ {i | ∃ k ∈ scope i, side k = Side.R}))
      (J Set.univ (fun _ x => x) E (D ∪ {i | ∃ k ∈ scope i, side k = Side.L}))

theorem cutEq_iff {side : K → Side} {scope : ι → Set K} {σ : (K → V) → T} {E : ι → Set (K → V)} {a : (K → V) → U}
    {b : (K → V) → U'} {D : Set ι} : CutEq side scope σ E a b D ↔
      ∀ x ∈ J Set.univ (fun _ x => x) E (D ∪ {i | ∃ k ∈ scope i, side k = Side.R}),
        ∀ y ∈ J Set.univ (fun _ x => x) E (D ∪ {i | ∃ k ∈ scope i, side k = Side.L}),
          σ x = σ y → ∃ w ∈ J Set.univ (fun _ x => x) E D, a w = a x ∧ b w = b y :=
  image_pair_eq_field_iff ⟨id, id, σ, σ, fun _ _ => rfl⟩ (J_mono _ _ _ Set.subset_union_left)
    (J_mono _ _ _ Set.subset_union_left) a b

theorem forall_cutEq_iff [Nontrivial V] (side : K → Side) (scope : ι → Set K) (σ : (K → V) → T)
    (hσ : ∀ x y, (∀ k, side k = Side.S → x k = y k) → σ x = σ y) :
    (∀ (E : ι → Set (K → V)), (∀ i x y, (∀ k ∈ scope i, x k = y k) → y ∈ E i → x ∈ E i) →
      ∀ (U U' : Type) (a : (K → V) → U) (b : (K → V) → U'),
        (∀ x y, (∀ k, side k ≠ Side.R → x k = y k) → a x = a y) →
        (∀ x y, (∀ k, side k ≠ Side.L → x k = y k) → b x = b y) → ∀ D, CutEq side scope σ E a b D) ↔
      (∀ x y, σ x = σ y → ∀ k, side k = Side.S → x k = y k) ∧
        ∀ i, ∀ l ∈ scope i, ∀ r ∈ scope i, side l = Side.L → side r ≠ Side.R := by
  classical
  constructor
  · refine fun h => ⟨fun x y e k hk => ?_, fun i l hl r hr hsl hsr => ?_⟩
    · obtain ⟨w, -, h₁, h₂⟩ := cutEq_iff.1 (h (fun _ => Set.univ) (fun _ _ _ _ _ => trivial) V V (· k) (· k)
        (fun _ _ h => h k (by simp [hk])) (fun _ _ h => h k (by simp [hk])) ∅) x ⟨trivial, fun _ _ => trivial⟩ y
        ⟨trivial, fun _ _ => trivial⟩ e
      exact h₁.symm.trans h₂
    · obtain ⟨p, q, hpq⟩ := exists_pair_ne V
      let E : ι → Set (K → V) := fun j => {x | j = i → x l = x r}
      have free (x : K → V) {D : Set ι} (hi : i ∈ D) : x ∈ J Set.univ (fun _ x => x) E D :=
        ⟨trivial, fun j hj e => absurd (e ▸ hi) hj⟩
      obtain ⟨w, hw, h₁, h₂⟩ := cutEq_iff.1 (h E
        (fun j x y h hy e => by subst e; rw [h l hl, h r hr]; exact hy rfl) V V (· l) (· r)
        (fun _ _ h => h l (by simp [hsl])) (fun _ _ h => h r (by simp [hsr])) ∅)
        (fun _ => p) (free _ (.inr ⟨r, hr, hsr⟩))
        (Function.update (fun _ => p) r q) (free _ (.inr ⟨l, hl, hsl⟩))
        (hσ _ _ fun k hk => by rw [Function.update_of_ne fun e => by simp [e, hsr] at hk])
      have hw : w l = w r := hw.2 i (Set.notMem_empty i) rfl
      exact hpq (by simpa using h₁.symm.trans (hw.trans h₂))
  · rintro ⟨hσ', hs⟩ E hE U U' a b ha hb D
    refine cut_eq_of_surviving side (glueClosed_univ side) (fun _ x => x) E {i | ∃ k ∈ scope i, side k = Side.R}
      {i | ∃ k ∈ scope i, side k = Side.L} D (fun i _ => ?_)
      (fun i _ hi x y h => hE i x y fun k hk => h k fun e => hi ⟨k, hk, e⟩)
      (fun i _ hi x y h => hE i x y fun k hk => h k fun e => hi ⟨k, hk, e⟩) σ hσ' a ha b hb
    by_contra! h
    obtain ⟨⟨r, hr, hsr⟩, l, hl, hsl⟩ := h
    exact hs i l hl r hr hsl hsr

open Classical in
/-- The cut whose separator has the coordinates in `Z` added. -/
noncomputable def enlarge (side : K → Side) (Z : Set K) : K → Side := fun k => if k ∈ Z then Side.S else side k

theorem enlarge_eq {side : K → Side} {Z : Set K} {k : K} {s : Side} (hs : s ≠ Side.S) :
    enlarge side Z k = s ↔ k ∉ Z ∧ side k = s := by
  by_cases h : k ∈ Z <;> simp [enlarge, h, hs.symm]

/-- The pairs of a left and a right coordinate that lie in one scope. -/
def crossing (side : K → Side) (scope : ι → Set K) : SimpleGraph K :=
  .fromRel fun l r => side l = Side.L ∧ side r = Side.R ∧ ∃ i, l ∈ scope i ∧ r ∈ scope i

theorem forall_cutEq_enlarge_iff [Nontrivial V] (side : K → Side) (scope : ι → Set K) (Z : Set K) :
    (∀ (E : ι → Set (K → V)), (∀ i x y, (∀ k ∈ scope i, x k = y k) → y ∈ E i → x ∈ E i) →
      ∀ (U U' : Type) (a : (K → V) → U) (b : (K → V) → U'),
        (∀ x y, (∀ k, enlarge side Z k ≠ Side.R → x k = y k) → a x = a y) →
        (∀ x y, (∀ k, enlarge side Z k ≠ Side.L → x k = y k) → b x = b y) →
          ∀ D, CutEq (enlarge side Z) scope (restrictSep (enlarge side Z)) E a b D) ↔
      (crossing side scope).IsVertexCover Z := by
  rw [forall_cutEq_iff _ _ _ fun x y => (restrictSep_eq_iff _ x y).2,
    and_iff_right fun x y => (restrictSep_eq_iff _ x y).1]
  simp only [ne_eq, enlarge_eq (s := .L) nofun, enlarge_eq (s := .R) nofun]
  constructor
  · rintro h l r ⟨-, ⟨hl, hr, i, hil, hir⟩ | ⟨hr, hl, i, hir, hil⟩⟩ <;> by_contra! hn
    · exact h i l hil r hir ⟨hn.1, hl⟩ ⟨hn.2, hr⟩
    · exact h i r hir l hil ⟨hn.2, hr⟩ ⟨hn.1, hl⟩
  · rintro h i l hil r hir ⟨hlZ, hl⟩ ⟨hrZ, hr⟩
    exact (h ⟨by rintro rfl; simp [hl] at hr, .inl ⟨hl, hr, i, hil, hir⟩⟩).elim hlZ hrZ

theorem minimal_isVertexCover_star [Nontrivial K] {side : K → Side} {k : K} (hk : side k = Side.L)
    (h : ∀ j, j ≠ k → side j = Side.R) :
    Minimal (crossing side fun j : K => {k, j}).IsVertexCover {k} ∧
      Minimal (crossing side fun j : K => {k, j}).IsVertexCover {k}ᶜ := by
  have adj {j : K} (hj : j ≠ k) : (crossing side fun j : K => {k, j}).Adj k j :=
    ⟨hj.symm, .inl ⟨hk, h j hj, j, by simp, by simp⟩⟩
  have left {j : K} (hj : side j = Side.L) : j = k := by
    by_contra e
    simp [h j e] at hj
  refine ⟨⟨?_, fun Z hZ hs => ?_⟩, ⟨?_, fun Z hZ hs j hj => ?_⟩⟩
  · rintro a b ⟨-, ⟨ha, -⟩ | ⟨hb, -⟩⟩
    exacts [.inl (left ha), .inr (left hb)]
  · obtain ⟨j, hj⟩ := exists_ne k
    rintro _ rfl
    exact (hZ (adj hj)).elim id fun hm => absurd (hs hm) hj
  · rintro a b ⟨hab, -⟩
    by_cases ha : a = k
    exacts [.inr fun hb => hab (ha.trans hb.symm), .inl ha]
  · exact (hZ (adj hj)).resolve_left fun hm => hs hm rfl

theorem cutEq_enlarge_mono {side : K → Side} {scope : ι → Set K} {Z Z' : Set K} (hZ : Z ⊆ Z') {E : ι → Set (K → V)}
    {a : (K → V) → U} {b : (K → V) → U'} {D : Set ι}
    (h : CutEq (enlarge side Z) scope (restrictSep (enlarge side Z)) E a b D) :
    CutEq (enlarge side Z') scope (restrictSep (enlarge side Z')) E a b D := by
  have sub {s : Side} (hs : s ≠ Side.S) :
      {i | ∃ k ∈ scope i, enlarge side Z' k = s} ⊆ {i | ∃ k ∈ scope i, enlarge side Z k = s} := by
    rintro i ⟨k, hk, e⟩
    rw [enlarge_eq hs] at e
    exact ⟨k, hk, (enlarge_eq hs).2 ⟨fun h => e.1 (hZ h), e.2⟩⟩
  refine cutEq_iff.2 fun x hx y hy e => cutEq_iff.1 h
    x (J_mono _ _ _ (Set.union_subset_union_right D (sub (s := .R) (by simp))) hx)
    y (J_mono _ _ _ (Set.union_subset_union_right D (sub (s := .L) (by simp))) hy) ?_
  rw [restrictSep_eq_iff] at e ⊢
  refine fun k hk => e k ?_
  by_cases h' : k ∈ Z' <;> simp_all [enlarge]
  exact hk fun h => h' (hZ h)

theorem encard_edgeSet_le_of_isVertexCover {G : SimpleGraph K} {M : G.Subgraph} (hM : M.IsMatching) {C : Set K}
    (hC : G.IsVertexCover C) : M.edgeSet.encard ≤ C.encard := by
  classical
  have h : ∀ e ∈ M.edgeSet, ∃ v ∈ C, v ∈ e := fun e he => by
    induction e with
    | h a b => exact (hC (M.adj_sub he)).elim (fun h => ⟨a, h, by simp⟩) fun h => ⟨b, h, by simp⟩
  choose f hf hfe using h
  refine Function.Embedding.encard_le ⟨fun e : M.edgeSet => ⟨f e e.2, hf e e.2⟩, fun ⟨e, he⟩ ⟨e', he'⟩ h => ?_⟩
  replace h : f e he = f e' he' := congrArg Subtype.val h
  refine Subtype.ext (show e = e' from ?_)
  have aux : ∀ v ∈ e, v ∈ e' → e = e' := by
    rintro v ⟨w, rfl⟩ ⟨w', rfl⟩
    exact congrArg (s(v, ·)) ((hM (M.edge_vert he)).unique he he')
  exact aux _ (hfe e he) (h ▸ hfe e' he')

open Classical in
theorem exists_isMatching_encard_eq_vertexCoverNum [Finite K] {G : SimpleGraph K} (c : G.Coloring Bool) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.encard = G.vertexCoverNum := by
  have := Fintype.ofFinite K
  obtain ⟨C, hn, hC⟩ := G.vertexCoverNum_exists
  -- Hall's condition holds on either side of a least cover
  have key (s : Bool) : ∃ f : {v // v ∈ C ∧ c v = s} → K, Function.Injective f ∧
      ∀ v : {v // v ∈ C ∧ c v = s}, f v ∈ ({w | G.Adj v w ∧ w ∉ C} : Finset K) := by
    refine (Finset.all_card_le_biUnion_card_iff_exists_injective fun v : {v // v ∈ C ∧ c v = s} =>
      ({w | G.Adj v w ∧ w ∉ C} : Finset K)).1 fun S => ?_
    let T : Set K := Subtype.val '' (S : Set {v // v ∈ C ∧ c v = s})
    let N := S.biUnion fun v => ({w | G.Adj v w ∧ w ∉ C} : Finset K)
    have hT : T ⊆ C := by rintro _ ⟨v, -, rfl⟩; exact v.2.1
    have hTs : ∀ v ∈ T, c v = s := by rintro _ ⟨v, -, rfl⟩; exact v.2.2
    have hc' : G.IsVertexCover (C \ T ∪ N) := by
      have aux {a b} (hab : G.Adj a b) (ha : a ∈ C) : a ∈ C \ T ∪ ↑N ∨ b ∈ C \ T ∪ ↑N := by
        by_cases haT : a ∈ T
        · right
          by_cases hb : b ∈ C
          · exact .inl ⟨hb, fun hbT => c.valid hab ((hTs a haT).trans (hTs b hbT).symm)⟩
          · obtain ⟨v, hv, rfl⟩ := haT
            exact .inr (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨v, hv, by simp [hab, hb]⟩))
        · exact .inl (.inl ⟨ha, haT⟩)
      intro a b hab
      exact (hC hab).elim (aux hab) fun hb => (aux hab.symm hb).symm
    have h1 := (hn ▸ hc'.vertexCoverNum_le).trans (Set.encard_union_le _ _)
    rw [← Set.encard_sdiff_add_encard_of_subset hT, Set.encard_coe_eq_coe_finsetCard] at h1
    have h2 := (ENat.add_le_add_iff_left (Set.toFinite (C \ T)).encard_lt_top.ne).1 h1
    rwa [Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at h2
  choose f hf hfN using key
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfN
  let g : C → K := fun v => f (c v.1) ⟨v.1, v.2, rfl⟩
  have hgG (v : C) : G.Adj v (g v) := (hfN _ ⟨v.1, v.2, rfl⟩).1
  have hgC (v : C) : g v ∉ C := (hfN _ ⟨v.1, v.2, rfl⟩).2
  have hg : Function.Injective g := fun v w h => by
    have hvw : c v = c w := by
      have h1 := c.valid (hgG v)
      have h2 := c.valid (hgG w)
      rw [← h] at h2
      revert h1 h2
      cases c v <;> cases c w <;> cases c (g v) <;> simp
    have (s : Bool) (hs : c w = s) (hv : c v = s) (e : f s ⟨v.1, v.2, hv⟩ = f s ⟨w.1, w.2, hs⟩) : v = w :=
      Subtype.ext (congrArg (·.1) (hf s e))
    refine this _ rfl hvw ?_
    have (s : Bool) (hv : c v = s) : f s ⟨v.1, v.2, hv⟩ = g v := by subst hv; rfl
    exact (this _ hvw).trans h
  let M : G.Subgraph :=
    { verts := C ∪ Set.range g
      Adj := fun a b => (∃ v : C, v.1 = a ∧ g v = b) ∨ ∃ v : C, v.1 = b ∧ g v = a
      adj_sub := by
        rintro a b (⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩)
        exacts [hgG v, (hgG v).symm]
      edge_vert := by
        rintro a b (⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩)
        exacts [.inl v.2, .inr ⟨v, rfl⟩]
      symm := ⟨fun _ _ h => h.symm⟩ }
  have hM : M.IsMatching := by
    rintro a (ha | ⟨v, rfl⟩)
    · refine ⟨g ⟨a, ha⟩, .inl ⟨⟨a, ha⟩, rfl, rfl⟩, ?_⟩
      rintro b (⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩)
      exacts [rfl, (hgC v ha).elim]
    · refine ⟨v, .inr ⟨v, rfl, rfl⟩, ?_⟩
      rintro b (⟨w, hw, rfl⟩ | ⟨w, rfl, hw⟩)
      exacts [(hgC v (hw ▸ w.2)).elim, congrArg _ (hg hw)]
  refine ⟨M, hM, (hn ▸ encard_edgeSet_le_of_isVertexCover hM hC).antisymm ?_⟩
  rw [← hn]
  refine Function.Embedding.encard_le ⟨fun v : C => ⟨s(v.1, g v), .inl ⟨v, rfl, rfl⟩⟩, fun v w h => ?_⟩
  rcases Sym2.eq_iff.1 (congrArg Subtype.val h) with h | h
  exacts [Subtype.ext h.1, (hgC w (h.1 ▸ v.2)).elim]

theorem isGreatest_matching_crossing [Finite K] (side : K → Side) (scope : ι → Set K) :
    IsGreatest {n | ∃ M : (crossing side scope).Subgraph, M.IsMatching ∧ M.edgeSet.encard = n}
      (⨅ (Z : Set K) (_ : (crossing side scope).IsVertexCover Z), Z.encard) := by
  classical
  have c : (crossing side scope).Coloring Bool := SimpleGraph.Coloring.mk (fun k => decide (side k = Side.L)) <| by
    rintro a b ⟨-, ⟨h, h', -⟩ | ⟨h, h', -⟩⟩ <;> simp [h, h']
  obtain ⟨M, hM, e⟩ := exists_isMatching_encard_eq_vertexCoverNum c
  have h0 : (crossing side scope).vertexCoverNum =
      ⨅ (Z : Set K) (_ : (crossing side scope).IsVertexCover Z), Z.encard := by
    obtain ⟨C, hn, hC⟩ := (crossing side scope).vertexCoverNum_exists
    exact (le_iInf₂ fun Z hZ => hZ.vertexCoverNum_le).antisymm (hn ▸ iInf₂_le C hC)
  refine ⟨⟨M, hM, e.trans h0⟩, ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  exact le_iInf₂ fun Z hZ => encard_edgeSet_le_of_isVertexCover hM hZ

end Cascade.Withdrawal.Cuts.TwoNode
