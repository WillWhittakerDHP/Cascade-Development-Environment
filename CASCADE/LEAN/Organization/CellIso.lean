import Organization.CellGen

/-!
# Organization.CellIso — the generated organization as one isomorphism, and the difference over `ℕ`

## Isomorphisms of higraphs

Harel's higraphs (`Cascade.PriorArt.Harel`) come without a notion of isomorphism; the natural one is
fixed here.  A `HigraphIso` is a bijection of blobs preserving and reflecting immediate subblobs,
orthogonal components (`SameComponent`) and edges.  It preserves and reflects strict and reflexive
descendants, atomic blobs, partitioned blobs, cycle-freeness and both orthogonal-disjointness
clauses (`HigraphIso.cycleFree_iff`, `orthogonalDisjoint_iff`, `reflexiveOD_iff`).  With models
corresponding along an injective map of elements (`HigraphIso.ModelCorr`), constituency is carried
across in both directions (`HigraphIso.const_iff`), and so is Harel's meaning in every region without
partitioned blobs (`HigraphIso.setMeans_atom_iff`).

## The generated organization is the cell organization over its listed bearers

`Organization.CellGen.Spec.listedIso`: under `WellTagged`, the higraph source of the generated
presentation (`Cascade.Correspondence.Harel.toSource`) is isomorphic to `Perspectives.CellOrg` of the
classification restricted to the listed bearers (`toClsL`) — root to root, perspectives to
perspectives, classes by index, cells through `cellSig` (`listedIso_blob`, `blobNum`) — and the
models correspond through the inclusion of the listed bearers (`listedIso_model`).  So meanings
agree at **every** blob (`listed_meaning_iff`), and nothing unlisted is placed anywhere
(`source_meaning_listed`).  `listed_cells_correspond` is the cell part of this isomorphism.  Without
`WellTagged` there is no isomorphism at all (`UntaggedClass.no_iso`: six blobs against four).

## Over all of `ℕ`: the difference as an equation

The general cell organization `CellOrg S.toCls` takes every natural number as a bearer.
* Its realized signatures are those of the listed bearers together with the empty signature
  (`realized_eq`): an unlisted bearer has the empty signature (`sig_unlisted`), a listed one the same
  signature as over the listed bearers (`sig_listed`).
* Its cells are the listed cells plus one cell of the empty signature exactly when no listed bearer
  has the empty signature (`generalCells`; against the generator, `generatedCells`, with
  `listedEmpty_iff`: under `WellTagged` a listed bearer has the empty signature iff it is in no class).
* At the level of blobs: the listed organization embeds, preserving and reflecting subblobs and the
  placement of listed bearers (`embedBlob_injective`, `embedBlob_sub_iff`, `embedBlob_model`); the
  only blob outside the image is that empty-signature cell (`not_mem_range_embedBlob_iff`); it lies
  below no blob (`emptySig_orphan`) and holds every unlisted bearer (`unlisted_model`).

So the general organization is the generated one up to isomorphism, plus at most one orphan atomic
cell that collects the unlisted bearers.
-/

namespace Organization.CellIso
open Cascade.PriorArt.Harel

section Iso
variable {B B' : Type} (H : Higraph B) (H' : Higraph B')

/-- An **isomorphism of higraphs**: a bijection of blobs that preserves and reflects immediate
subblobs, orthogonal components and edges. -/
structure HigraphIso where
  blob : B ≃ B'
  sub_iff : ∀ x y, y ∈ H.σ x ↔ blob y ∈ H'.σ (blob x)
  comp_iff : ∀ x y z, SameComponent H x y z ↔ SameComponent H' (blob x) (blob y) (blob z)
  edge_iff : ∀ x y, (x, y) ∈ H.E ↔ (blob x, blob y) ∈ H'.E

variable {H H'}

namespace HigraphIso
variable (e : HigraphIso H H')

theorem child_iff (x y : B) : child H x y ↔ child H' (e.blob x) (e.blob y) := e.sub_iff x y

theorem child_symm_iff (x' y' : B') : child H (e.blob.symm x') (e.blob.symm y') ↔ child H' x' y' := by
  rw [e.child_iff]; simp

theorem reflTransGen_iff (x y : B) :
    Relation.ReflTransGen (child H) x y ↔ Relation.ReflTransGen (child H') (e.blob x) (e.blob y) := by
  constructor
  · intro h
    exact Relation.ReflTransGen.lift e.blob (fun a b hab => (e.child_iff a b).1 hab) _ _ h
  · intro h
    have := Relation.ReflTransGen.lift e.blob.symm (fun a b hab => (e.child_symm_iff a b).2 hab) _ _ h
    simpa [Function.onFun] using this

theorem transGen_iff (x y : B) :
    Relation.TransGen (child H) x y ↔ Relation.TransGen (child H') (e.blob x) (e.blob y) := by
  constructor
  · intro h
    exact Relation.TransGen.lift e.blob (fun a b hab => (e.child_iff a b).1 hab) _ _ h
  · intro h
    have := Relation.TransGen.lift e.blob.symm (fun a b hab => (e.child_symm_iff a b).2 hab) _ _ h
    simpa [Function.onFun] using this

theorem mem_sigmaStar_iff (x y : B) : y ∈ sigmaStar H x ↔ e.blob y ∈ sigmaStar H' (e.blob x) := by
  rw [Cascade.PriorArt.Harel.mem_sigmaStar_iff, Cascade.PriorArt.Harel.mem_sigmaStar_iff,
    e.reflTransGen_iff]

theorem mem_sigmaPlus_iff (x y : B) : y ∈ sigmaPlus H x ↔ e.blob y ∈ sigmaPlus H' (e.blob x) := by
  rw [Cascade.PriorArt.Harel.mem_sigmaPlus_iff, Cascade.PriorArt.Harel.mem_sigmaPlus_iff,
    e.transGen_iff]

theorem mem_atoms_iff (x : B) : x ∈ atoms H ↔ e.blob x ∈ atoms H' := by
  show H.σ x = ∅ ↔ H'.σ (e.blob x) = ∅
  simp only [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h y' hy'
    exact h (e.blob.symm y') ((e.sub_iff _ _).2 (by simpa using hy'))
  · intro h y hy
    exact h (e.blob y) ((e.sub_iff _ _).1 hy)

theorem sameComponent_iff_pi {G : Higraph B} {x y z : B} (hy : y ∈ G.σ x) (hz : z ∈ G.σ x) :
    G.π x ⟨y, hy⟩ ⟨z, hz⟩ ↔ SameComponent G x y z :=
  ⟨fun h => ⟨hy, hz, h⟩, fun ⟨_, _, h⟩ => h⟩

theorem partitioned_iff' {G : Higraph B} (x : B) :
    Partitioned G x ↔ ∃ y z, y ∈ G.σ x ∧ z ∈ G.σ x ∧ ¬ SameComponent G x y z := by
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩, h⟩
    exact ⟨y, z, hy, hz, fun hs => h ((sameComponent_iff_pi hy hz).2 hs)⟩
  · rintro ⟨y, z, hy, hz, h⟩
    exact ⟨⟨y, hy⟩, ⟨z, hz⟩, fun hp => h ((sameComponent_iff_pi hy hz).1 hp)⟩

theorem partitioned_iff (x : B) : Partitioned H x ↔ Partitioned H' (e.blob x) := by
  rw [partitioned_iff', partitioned_iff']
  constructor
  · rintro ⟨y, z, hy, hz, h⟩
    exact ⟨e.blob y, e.blob z, (e.sub_iff _ _).1 hy, (e.sub_iff _ _).1 hz,
      fun hs => h ((e.comp_iff _ _ _).2 hs)⟩
  · rintro ⟨y', z', hy, hz, h⟩
    refine ⟨e.blob.symm y', e.blob.symm z', (e.sub_iff _ _).2 (by simpa using hy),
      (e.sub_iff _ _).2 (by simpa using hz), fun hs => h ?_⟩
    have := (e.comp_iff _ _ _).1 hs
    simpa using this

include e in
/-- Harel's restriction on `σ` is invariant. -/
theorem cycleFree_iff : CycleFree H ↔ CycleFree H' := by
  constructor
  · intro h x' hx'
    exact h (e.blob.symm x') ((e.mem_sigmaPlus_iff _ _).2 (by simpa using hx'))
  · intro h x hx
    exact h (e.blob x) ((e.mem_sigmaPlus_iff _ _).1 hx)

include e in
/-- Harel's printed orthogonal-disjointness clause is invariant. -/
theorem orthogonalDisjoint_iff : OrthogonalDisjoint H ↔ OrthogonalDisjoint H' := by
  constructor
  · intro h x' y' z' hy hz hc
    rw [Set.disjoint_left]
    intro a' ha hb
    have := Set.disjoint_left.1 (h (e.blob.symm x') (e.blob.symm y') (e.blob.symm z')
      ((e.sub_iff _ _).2 (by simpa using hy)) ((e.sub_iff _ _).2 (by simpa using hz))
      (fun hs => hc (by simpa using (e.comp_iff _ _ _).1 hs)))
      ((e.mem_sigmaPlus_iff _ (e.blob.symm a')).2 (by simpa using ha))
    exact this ((e.mem_sigmaPlus_iff _ _).2 (by simpa using hb))
  · intro h x y z hy hz hc
    rw [Set.disjoint_left]
    intro a ha hb
    exact Set.disjoint_left.1 (h (e.blob x) (e.blob y) (e.blob z) ((e.sub_iff _ _).1 hy)
      ((e.sub_iff _ _).1 hz) (fun hs => hc ((e.comp_iff _ _ _).2 hs)))
      ((e.mem_sigmaPlus_iff _ _).1 ha) ((e.mem_sigmaPlus_iff _ _).1 hb)

include e in
/-- The reflexive clause is invariant. -/
theorem reflexiveOD_iff : ReflexiveOrthogonalDisjoint H ↔ ReflexiveOrthogonalDisjoint H' := by
  constructor
  · intro h x' y' z' hy hz hc
    rw [Set.disjoint_left]
    intro a' ha hb
    have := Set.disjoint_left.1 (h (e.blob.symm x') (e.blob.symm y') (e.blob.symm z')
      ((e.sub_iff _ _).2 (by simpa using hy)) ((e.sub_iff _ _).2 (by simpa using hz))
      (fun hs => hc (by simpa using (e.comp_iff _ _ _).1 hs)))
      ((e.mem_sigmaStar_iff _ (e.blob.symm a')).2 (by simpa using ha))
    exact this ((e.mem_sigmaStar_iff _ _).2 (by simpa using hb))
  · intro h x y z hy hz hc
    rw [Set.disjoint_left]
    intro a ha hb
    exact Set.disjoint_left.1 (h (e.blob x) (e.blob y) (e.blob z) ((e.sub_iff _ _).1 hy)
      ((e.sub_iff _ _).1 hz) (fun hs => hc ((e.comp_iff _ _ _).2 hs)))
      ((e.mem_sigmaStar_iff _ _).1 ha) ((e.mem_sigmaStar_iff _ _).1 hb)

/-! ### Models along an isomorphism -/

variable {D D' : Type}

/-- Models correspond along the isomorphism and a map of elements `ι`: every atomic blob's
meaning is carried by `ι` onto the meaning of its image. -/
def ModelCorr (M : Model H D) (M' : Model H' D') (ι : D → D') : Prop :=
  ∀ (a : atoms H) (a' : atoms H'), a'.1 = e.blob a.1 → M'.μ a' = ι '' M.μ a

/-- **Constituency is carried across**: along an injective `ι`, `d` is a constituent of `x` iff
`ι d` is a constituent of the image of `x`. -/
theorem const_iff {M : Model H D} {M' : Model H' D'} {ι : D → D'} (hM : e.ModelCorr M M' ι)
    (hι : Function.Injective ι) (x : B) (d : D) :
    Organization.Perspectives.Const H M x d ↔ Organization.Perspectives.Const H' M' (e.blob x) (ι d) := by
  constructor
  · rintro ⟨a, ha, hd⟩
    refine ⟨⟨e.blob a.1, (e.mem_atoms_iff _).1 a.2⟩, (e.mem_sigmaStar_iff _ _).1 ha, ?_⟩
    rw [hM a _ rfl]; exact ⟨d, hd, rfl⟩
  · rintro ⟨a', ha, hd⟩
    let a : atoms H := ⟨e.blob.symm a'.1, (e.mem_atoms_iff _).2 (by simp)⟩
    rw [hM a a' (by simp [a])] at hd
    obtain ⟨d', hd', hdd⟩ := hd
    rw [← hι hdd] at *
    exact ⟨a, (e.mem_sigmaStar_iff _ _).2 (by simpa [a] using ha), hd'⟩

/-- Every element in a meaning of the target is in the image of `ι`. -/
theorem const_mem_range {M : Model H D} {M' : Model H' D'} {ι : D → D'} (hM : e.ModelCorr M M' ι)
    {x' : B'} {d' : D'} (h : Organization.Perspectives.Const H' M' x' d') : d' ∈ Set.range ι := by
  obtain ⟨a', -, hd⟩ := h
  let a : atoms H := ⟨e.blob.symm a'.1, (e.mem_atoms_iff _).2 (by simp)⟩
  rw [hM a a' (by simp [a])] at hd
  obtain ⟨d, -, rfl⟩ := hd
  exact ⟨d, rfl⟩

/-- **Meaning is carried across in union regions**: where no blob at or below `x` is partitioned,
`d` is in Harel's meaning of `x` iff `ι d` is in the meaning of its image. -/
theorem setMeans_atom_iff {M : Model H D} {M' : Model H' D'} {ι : D → D'} (hM : e.ModelCorr M M' ι)
    (hι : Function.Injective ι) {x : B}
    (hreg : ∀ y, Relation.ReflTransGen (child H) x y → ¬ Partitioned H y) (d : D) :
    SetMeans H M x (.atom d) ↔ SetMeans H' M' (e.blob x) (.atom (ι d)) := by
  have hreg' : ∀ y', Relation.ReflTransGen (child H') (e.blob x) y' → ¬ Partitioned H' y' := by
    intro y' hy hp
    exact hreg (e.blob.symm y') ((e.reflTransGen_iff _ _).2 (by simpa using hy))
      ((e.partitioned_iff _).2 (by simpa using hp))
  rw [setMeans_atom_iff_of_unpartitioned _ _ hreg, setMeans_atom_iff_of_unpartitioned _ _ hreg']
  have := e.const_iff hM hι x d
  simp only [Organization.Perspectives.Const, Cascade.PriorArt.Harel.mem_sigmaStar_iff] at this
  exact this

end HigraphIso
end Iso
end Organization.CellIso

namespace Organization.CellGen.Spec
open Cascade Cascade.FinHigraph Cascade.PriorArt.Harel Organization.Perspectives Organization.CellIso
variable (S : Spec)

/-- The generated cell of a cell of the cell organization over the listed bearers. -/
noncomputable def cellIdx (hT : S.WellTagged) (s : RSig S.toClsL) : Fin S.nS :=
  (Equiv.ofBijective S.cellSig (S.cellSig_bijective hT)).symm s

theorem cellSig_cellIdx (hT : S.WellTagged) (s : RSig S.toClsL) : S.cellSig (S.cellIdx hT s) = s :=
  (Equiv.ofBijective S.cellSig (S.cellSig_bijective hT)).apply_symm_apply s

theorem cellIdx_cellSig (hT : S.WellTagged) (j : Fin S.nS) : S.cellIdx hT (S.cellSig j) = j :=
  (Equiv.ofBijective S.cellSig (S.cellSig_bijective hT)).symm_apply_apply j

/-- **The blob numbering**: the root, the perspectives, the classes by their indices and the cells
through `cellSig`. -/
noncomputable def blobNum (hT : S.WellTagged) : Blob S.toClsL → Fin S.n
  | .root => S.rootF
  | .persp p => S.perspF p.2
  | .cls _ c => S.clsF c.1.2
  | .cell s => S.cellF (S.cellIdx hT s).2

theorem blobNum_injective (hT : S.WellTagged) : Function.Injective (S.blobNum hT) := by
  intro u v h
  have hv := congrArg Fin.val h
  rcases u with _ | p | ⟨p, c⟩ | s <;> rcases v with _ | p' | ⟨p', c'⟩ | s' <;>
    simp only [blobNum, rootF, perspF, clsF, cellF, perspB, clsB, cellB] at hv
  all_goals try first | rfl | omega
  · exact congrArg _ (Fin.ext (by omega))
  · have hk : c.1 = c'.1 := Fin.ext (by omega)
    have hp : p = p' := Fin.ext (by rw [← c.2, ← c'.2, hk])
    subst hp
    have : c = c' := Subtype.ext hk
    subst this; rfl
  · have := congrArg (S.cellSig) (Fin.ext (by omega) : S.cellIdx hT s = S.cellIdx hT s')
    rw [cellSig_cellIdx, cellSig_cellIdx] at this
    rw [this]

theorem blobNum_surjective (hT : S.WellTagged) : Function.Surjective (S.blobNum hT) := by
  intro x
  have hx := x.2
  unfold n at hx
  by_cases h0 : x.val = 0
  · exact ⟨.root, Fin.ext (by simp [blobNum, rootF, h0])⟩
  by_cases h1 : x.val ≤ S.np
  · exact ⟨.persp ⟨x.val - 1, by omega⟩, Fin.ext (by simp [blobNum, perspF, perspB]; omega)⟩
  by_cases h2 : x.val ≤ S.np + S.K
  · let k : Fin S.K := ⟨x.val - 1 - S.np, by omega⟩
    exact ⟨.cls ⟨S.ks.getD k 0, hT k k.2⟩ ⟨k, rfl⟩, Fin.ext (by simp [blobNum, clsF, clsB, k]; omega)⟩
  · let j : Fin S.nS := ⟨x.val - 1 - S.np - S.K, by omega⟩
    refine ⟨.cell (S.cellSig j), Fin.ext ?_⟩
    simp only [blobNum, cellIdx_cellSig, cellF, cellB, j]
    omega

theorem mem_sub_persp_val {p : ℕ} (hp : p < S.np) {y : Fin S.n} :
    y ∈ S.H.sub (S.perspF hp) ↔ ∃ k < S.K, S.ks.getD k 0 = p ∧ y.val = S.clsB k := by
  rw [S.mem_sub]; simp only [perspF]; rw [S.subN_persp hp]
  simp only [List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨k, ⟨hk, hkp⟩, e⟩; exact ⟨k, hk, hkp, e.symm⟩
  · rintro ⟨k, hk, hkp, e⟩; exact ⟨k, ⟨hk, hkp⟩, e.symm⟩

theorem mem_sub_cls_val {k : ℕ} (hk : k < S.K) {y : Fin S.n} :
    y ∈ S.H.sub (S.clsF hk) ↔ ∃ j < S.nS, (S.sigs.getD j []).getD k false = true ∧ y.val = S.cellB j := by
  rw [S.mem_sub]; simp only [clsF]; rw [S.subN_cls hk]
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨j, ⟨hj, hjk⟩, e⟩; exact ⟨j, hj, hjk, e.symm⟩
  · rintro ⟨j, hj, hjk, e⟩; exact ⟨j, ⟨hj, hjk⟩, e.symm⟩

/-- The numbering preserves and reflects immediate subblobs. -/
theorem blobNum_sub_iff (hT : S.WellTagged) (u v : Blob S.toClsL) :
    v ∈ (CellOrg S.toClsL).σ u ↔ S.blobNum hT v ∈ S.H.sub (S.blobNum hT u) := by
  rcases u with _ | p | ⟨p, c⟩ | s
  · show _ ↔ _ ∈ S.H.sub S.rootF
    rw [S.mem_sub_root]
    rcases v with _ | p' | ⟨p', c'⟩ | s' <;>
      simp only [CellOrg, cellσ, Set.mem_ofPred_eq, reduceCtorEq, exists_false, false_iff, blobNum,
        rootF, perspF, clsF, cellF, perspB, clsB, cellB, not_exists, not_and]
    · intro p _; omega
    · exact ⟨fun _ => ⟨p', p'.2, rfl⟩, fun _ => ⟨p', rfl⟩⟩
    · intro q _; have := c'.1.2; omega
    · intro q _; omega
  · show _ ↔ _ ∈ S.H.sub (S.perspF p.2)
    rw [S.mem_sub_persp_val]
    rcases v with _ | p' | ⟨p', c'⟩ | s' <;>
      simp only [CellOrg, cellσ, Set.mem_ofPred_eq, reduceCtorEq, exists_false, false_iff, blobNum,
        rootF, perspF, clsF, cellF, perspB, clsB, cellB, not_exists, not_and]
    · intro k _ _; omega
    · intro k _ _; have := p'.2; omega
    · constructor
      · rintro ⟨c, hc⟩
        cases hc
        exact ⟨c.1, c.1.2, c.2, rfl⟩
      · rintro ⟨k, hk, hkp, e⟩
        have hk' : c'.1.val = k := by omega
        have hp : p' = p := Fin.ext (by rw [← c'.2, hk', hkp])
        subst hp
        exact ⟨c', rfl⟩
    · intro k hk _; omega
  · show _ ↔ _ ∈ S.H.sub (S.clsF c.1.2)
    rcases v with _ | p' | ⟨p', c'⟩ | s'
    all_goals try (rw [S.mem_sub_cls_val]
                   simp only [CellOrg, cellσ, Set.mem_ofPred_eq, reduceCtorEq, and_false, exists_false,
                     false_iff, blobNum, rootF, perspF, clsF, cellF, perspB, clsB, cellB, not_exists,
                     not_and]
                   intro j _ _
                   omega)
    rw [show S.blobNum hT (.cell s') = S.cellF (S.cellIdx hT s').2 from rfl, S.cell_sub_iff,
      cellSig_cellIdx]
  · show _ ↔ _ ∈ S.H.sub (S.cellF (S.cellIdx hT s).2)
    rw [S.sub_cell_nil]
    simp [CellOrg, cellσ]


/-- **The generated organization is the cell organization over the listed bearers, as one
isomorphism of higraphs** (under `WellTagged`): root to root, perspectives to perspectives, classes
by index, cells through `cellSig`; immediate subblobs, orthogonal components (one per blob on both
sides) and edges (none on both sides) are preserved and reflected. -/
noncomputable def listedIso (hT : S.WellTagged) :
    HigraphIso (CellOrg S.toClsL) (Cascade.Correspondence.Harel.toSource S.H) where
  blob := Equiv.ofBijective (S.blobNum hT) ⟨S.blobNum_injective hT, S.blobNum_surjective hT⟩
  sub_iff u v := S.blobNum_sub_iff hT u v
  comp_iff u v w := by
    simp only [Cascade.Correspondence.Harel.sameComponent_iff,
      FinHigraph.piRel]
    constructor
    · rintro ⟨hv, hw, -⟩
      exact ⟨(S.blobNum_sub_iff hT u v).1 hv, (S.blobNum_sub_iff hT u w).1 hw, rfl⟩
    · rintro ⟨hv, hw, -⟩
      exact ⟨(S.blobNum_sub_iff hT u v).2 hv, (S.blobNum_sub_iff hT u w).2 hw, trivial⟩
  edge_iff u v := by
    simp only [CellOrg, Set.mem_empty_iff_false, false_iff]
    intro h; exact absurd h (by simp [Cascade.Correspondence.Harel.toSource, H])

theorem listedIso_blob (hT : S.WellTagged) (u : Blob S.toClsL) :
    (S.listedIso hT).blob u = S.blobNum hT u := rfl

/-- The placement on blob numbers: a bearer is placed at a generated blob iff it is listed and the
cell organization places it at the corresponding blob. -/
theorem blobNum_model (hT : S.WellTagged) (u : Blob S.toClsL) (b : ℕ) :
    b ∈ S.μF (S.blobNum hT u) ↔ ∃ hb : b ∈ S.bs, (⟨b, hb⟩ : {b // b ∈ S.bs}) ∈ cellμ S.toClsL u := by
  rcases u with _ | p | ⟨p, c⟩ | s
  · simp [μF, blobNum, rootF, μN, cellμ]
  · simp only [μF, blobNum, perspF]; rw [S.μN_persp p.2]; simp [cellμ]
  · simp only [μF, blobNum, clsF]; rw [S.μN_cls c.1.2]; simp [cellμ]
  · have hm := S.cell_model_iff hT (S.cellIdx hT s)
    rw [cellSig_cellIdx] at hm
    simp only [μF, blobNum, cellF]
    constructor
    · intro h
      have hb : b ∈ S.bs := by
        rw [S.μN_cell, List.mem_filter] at h; exact h.1
      exact ⟨hb, (hm ⟨b, hb⟩).1 h⟩
    · rintro ⟨hb, h⟩; exact (hm ⟨b, hb⟩).2 h

/-- **The models correspond along the isomorphism**, through the inclusion of listed bearers. -/
theorem listedIso_model (hT : S.WellTagged) :
    (S.listedIso hT).ModelCorr (cellModel S.toClsL)
      (Cascade.Correspondence.Harel.toModel S.H (fun x => S.μN x.val) S.hdisj) Subtype.val := by
  intro a a' ha
  ext d
  show d ∈ S.μF a'.1 ↔ _
  rw [ha, listedIso_blob, S.blobNum_model hT a.1 d]
  constructor
  · rintro ⟨hb, h⟩; exact ⟨⟨d, hb⟩, h, rfl⟩
  · rintro ⟨b, h, rfl⟩; exact ⟨b.2, h⟩

/-- **Meanings correspond at every blob**: a listed bearer is in Harel's meaning of a blob of the
cell organization iff it is in the meaning of the corresponding generated blob, on the higraph
source of the generated organization. -/
theorem listed_meaning_iff (hT : S.WellTagged) (u : Blob S.toClsL) (b : {b // b ∈ S.bs}) :
    SetMeans (CellOrg S.toClsL) (cellModel S.toClsL) u (.atom b) ↔
      SetMeans (Cascade.Correspondence.Harel.toSource S.H)
        (Cascade.Correspondence.Harel.toModel S.H (fun x => S.μN x.val) S.hdisj) (S.blobNum hT u) (.atom b.1) :=
  (S.listedIso hT).setMeans_atom_iff (S.listedIso_model hT) Subtype.val_injective
    (fun y _ => cell_not_partitioned S.toClsL y) b

/-- Every element of a meaning of the generated organization is a listed bearer. -/
theorem source_meaning_listed {x : Fin S.n} {d : ℕ}
    (h : SetMeans (Cascade.Correspondence.Harel.toSource S.H)
      (Cascade.Correspondence.Harel.toModel S.H (fun x => S.μN x.val) S.hdisj) x (.atom d)) :
    d ∈ S.bs := by
  rw [setMeans_atom_iff_of_unpartitioned _ _ (fun y _ hp => by
    have := (Cascade.Correspondence.Harel.partitioned_iff S.H y).1 hp
    rw [S.not_partitioned y] at this; cases this)] at h
  obtain ⟨a, -, hd⟩ := h
  have hd' : d ∈ S.μN a.1.val := hd
  unfold μN at hd'
  split_ifs at hd'
  · exact (List.mem_filter.1 hd').1
  · simp at hd'

end Organization.CellGen.Spec

namespace Organization.CellGen.UntaggedClass
open Cascade.PriorArt.Harel Organization.Perspectives Organization.CellIso

/-- The four blobs of the cell organization of `UntaggedClass.S` over its listed bearers. -/
def blobList (s₀ : RSig S.toClsL) : Fin 4 → Blob S.toClsL
  | 0 => .root
  | 1 => .persp ⟨0, by decide⟩
  | 2 => .cls ⟨0, by decide⟩ ⟨⟨0, by decide⟩, rfl⟩
  | 3 => .cell s₀

theorem blobList_surjective (s₀ : RSig S.toClsL) : Function.Surjective (blobList s₀) := by
  intro u
  rcases u with _ | p | ⟨p, c⟩ | s
  · exact ⟨0, rfl⟩
  · have hp : p = ⟨0, by decide⟩ := Fin.ext (by have := p.2; simp [S] at this; omega)
    subst hp; exact ⟨1, rfl⟩
  · have hp : p = ⟨0, by decide⟩ := Fin.ext (by have := p.2; simp [S] at this; omega)
    subst hp
    obtain ⟨⟨k, hk⟩, hkp⟩ := c
    have hk2 : k < 2 := by simpa [S, Spec.K] using hk
    have hk0 : k = 0 := by
      interval_cases k
      · rfl
      · simp [S] at hkp
    subst hk0
    exact ⟨2, rfl⟩
  · exact ⟨3, by rw [one_cellOrg_cell s s₀]; rfl⟩

/-- **Without `WellTagged` there is no isomorphism at all**: the generated organization of
`UntaggedClass.S` has six blobs (the class tagged with no perspective is an orphan blob, and it
splits the bearers into two cells), the cell organization over the listed bearers has four. -/
theorem no_iso : IsEmpty (HigraphIso (CellOrg S.toClsL) (Cascade.Correspondence.Harel.toSource S.H)) := by
  constructor
  intro e
  obtain ⟨s₀⟩ : Nonempty (RSig S.toClsL) := ⟨⟨_, ⟨⟨0, by simp [S]⟩, rfl⟩⟩⟩
  have hs : Function.Surjective (e.blob ∘ blobList s₀) :=
    e.blob.surjective.comp (blobList_surjective s₀)
  have h := Fintype.card_le_of_surjective _ hs
  rw [Fintype.card_fin, Fintype.card_fin, show S.n = 6 by decide] at h
  omega

end Organization.CellGen.UntaggedClass

namespace Organization.CellGen.Spec
open Cascade.PriorArt.Harel Organization.Perspectives
variable (S : Spec)

/-! ### Over all of `ℕ`: the general cell organization against the listed one -/

/-- A listed bearer has the same signature over all of `ℕ` as over the listed bearers. -/
theorem sig_listed (b : {b // b ∈ S.bs}) : sig S.toClsL b = sig S.toCls b.1 := by
  funext p; ext c; simp [sig, toClsL, toCls, b.2]

/-- An unlisted bearer has the empty signature. -/
theorem sig_unlisted {b : ℕ} (hb : b ∉ S.bs) : sig S.toCls b = fun _ => ∅ := by
  funext p; ext c; simp [sig, toCls, hb]

/-- A number above every listed bearer. -/
def fresh : ℕ := S.bs.foldr max 0 + 1

theorem fresh_not_listed : S.fresh ∉ S.bs := by
  intro h
  have := le_foldr_max h
  unfold fresh at this; omega

/-- **The realized signatures over all of `ℕ`** are the realized signatures of the listed bearers
together with the empty signature. -/
theorem realized_eq :
    Set.range (sig S.toCls) = Set.range (sig S.toClsL) ∪ {fun _ => ∅} := by
  ext s
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, rfl⟩
    by_cases hb : b ∈ S.bs
    · exact Or.inl ⟨⟨b, hb⟩, S.sig_listed ⟨b, hb⟩⟩
    · exact Or.inr (S.sig_unlisted hb)
  · rintro (⟨b, rfl⟩ | rfl)
    · exact ⟨b.1, (S.sig_listed b).symm⟩
    · exact ⟨S.fresh, S.sig_unlisted S.fresh_not_listed⟩

/-- Some listed bearer has the empty signature (it is in no class of an existing perspective). -/
def ListedEmpty : Prop := ∃ b : {b // b ∈ S.bs}, sig S.toClsL b = fun _ => ∅

/-- Under `WellTagged`, `ListedEmpty` says that some listed bearer is in no class at all — exactly
when the generator builds a cell of the all-`false` signature. -/
theorem listedEmpty_iff (hT : S.WellTagged) :
    S.ListedEmpty ↔ ∃ b ∈ S.bs, ∀ k < S.K, S.cls k b = false := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b.1, b.2, fun k hk => ?_⟩
    have := Set.ext_iff.1 (congrFun hb ⟨S.ks.getD k 0, hT k hk⟩) ⟨⟨k, hk⟩, rfl⟩
    simp only [sig, toClsL, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false] at this
    simpa using this
  · rintro ⟨b, hb, h⟩
    refine ⟨⟨b, hb⟩, ?_⟩
    funext p; ext c
    simp only [sig, toClsL, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [h c.1.1 c.1.2]; simp

/-- A cell over the listed bearers, read as a cell over all of `ℕ` (the same signature). -/
def embedSig (s : RSig S.toClsL) : RSig S.toCls :=
  ⟨s.1, by obtain ⟨b, hb⟩ := s.2; exact ⟨b.1, by rw [← S.sig_listed, hb]⟩⟩

/-- The cell of the empty signature over all of `ℕ`, realized by every unlisted bearer. -/
def emptySig : RSig S.toCls := ⟨fun _ => ∅, ⟨S.fresh, S.sig_unlisted S.fresh_not_listed⟩⟩

theorem embedSig_injective : Function.Injective S.embedSig := by
  intro s t h
  have h' : s.1 = t.1 := congrArg (fun x : RSig S.toCls => x.1) h
  exact Subtype.ext h'

/-- The cells over all of `ℕ`: the cells over the listed bearers, and the empty-signature cell
exactly when no listed bearer realizes it. -/
def cellSum : RSig S.toClsL ⊕ PLift (¬ S.ListedEmpty) → RSig S.toCls :=
  Sum.elim S.embedSig (fun _ => S.emptySig)

theorem cellSum_bijective : Function.Bijective S.cellSum := by
  constructor
  · rintro (s | h) (t | h')
    · intro e; exact congrArg Sum.inl (S.embedSig_injective e)
    · intro e
      exact absurd ⟨s.2.choose, s.2.choose_spec.trans (congrArg Subtype.val e)⟩ h'.down
    · intro e
      exact absurd ⟨t.2.choose, t.2.choose_spec.trans (congrArg Subtype.val e).symm⟩ h.down
    · intro _; cases h; cases h'; rfl
  · rintro ⟨s, b, rfl⟩
    by_cases hb : b ∈ S.bs
    · exact ⟨.inl ⟨sig S.toClsL ⟨b, hb⟩, ⟨b, hb⟩, rfl⟩, Subtype.ext (S.sig_listed ⟨b, hb⟩)⟩
    · by_cases hE : S.ListedEmpty
      · obtain ⟨b', hb'⟩ := hE
        refine ⟨.inl ⟨sig S.toClsL b', b', rfl⟩, Subtype.ext ?_⟩
        show sig S.toClsL b' = sig S.toCls b
        rw [hb', S.sig_unlisted hb]
      · exact ⟨.inr ⟨hE⟩, Subtype.ext (S.sig_unlisted hb).symm⟩

/-- **The cells over all of `ℕ`, as an equation**: they are the cells over the listed bearers plus
one cell of the empty signature when no listed bearer has it. -/
noncomputable def generalCells : RSig S.toClsL ⊕ PLift (¬ S.ListedEmpty) ≃ RSig S.toCls :=
  Equiv.ofBijective S.cellSum S.cellSum_bijective

/-- **The same equation against the generator** (under `WellTagged`): the cells of `CellOrg` over
all of `ℕ` are the generated cells plus the empty-signature cell when no listed bearer is in no
class. -/
noncomputable def generatedCells (hT : S.WellTagged) :
    Fin S.nS ⊕ PLift (¬ S.ListedEmpty) ≃ RSig S.toCls :=
  (Equiv.sumCongr (Equiv.ofBijective S.cellSig (S.cellSig_bijective hT)) (Equiv.refl _)).trans
    S.generalCells

theorem generatedCells_inl (hT : S.WellTagged) (j : Fin S.nS) :
    S.generatedCells hT (.inl j) = S.embedSig (S.cellSig j) := rfl

theorem generatedCells_inr (hT : S.WellTagged) (h : PLift (¬ S.ListedEmpty)) :
    S.generatedCells hT (.inr h) = S.emptySig := rfl

/-! ### The blobs over all of `ℕ` -/

/-- Blobs over the listed bearers as blobs over all of `ℕ`. -/
def embedBlob : Blob S.toClsL → Blob S.toCls
  | .root => .root
  | .persp p => .persp p
  | .cls p c => .cls p c
  | .cell s => .cell (S.embedSig s)

theorem embedBlob_injective : Function.Injective S.embedBlob := by
  intro u v h
  rcases u with _ | p | ⟨p, c⟩ | s <;> rcases v with _ | p' | ⟨p', c'⟩ | s' <;>
    simp only [embedBlob, reduceCtorEq, Blob.persp.injEq, Blob.cls.injEq, Blob.cell.injEq] at h ⊢
  · exact h
  · exact h
  · exact S.embedSig_injective h

/-- The embedding preserves and reflects immediate subblobs. -/
theorem embedBlob_sub_iff (u v : Blob S.toClsL) :
    v ∈ (CellOrg S.toClsL).σ u ↔ S.embedBlob v ∈ (CellOrg S.toCls).σ (S.embedBlob u) := by
  rcases u with _ | p | ⟨p, c⟩ | s <;> rcases v with _ | p' | ⟨p', c'⟩ | s' <;>
    simp only [CellOrg, cellσ, embedBlob, Set.mem_ofPred_eq, reduceCtorEq, exists_false,
      Set.mem_empty_iff_false, and_false, Blob.persp.injEq, Blob.cls.injEq, Blob.cell.injEq]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, ht, rfl⟩

/-- **The empty-signature cell is an orphan**: it lies below no blob. -/
theorem emptySig_orphan (u : Blob S.toCls) : Blob.cell S.emptySig ∉ (CellOrg S.toCls).σ u := by
  rcases u with _ | p | ⟨p, c⟩ | s <;>
    simp only [CellOrg, cellσ, Set.mem_ofPred_eq, reduceCtorEq, exists_false,
      Set.mem_empty_iff_false, not_false_eq_true, not_exists, not_and]
  rintro t ht e
  cases e
  exact ht

/-- **What the general cell organization adds**: a blob over all of `ℕ` is the image of a blob over
the listed bearers unless it is the empty-signature cell and no listed bearer has the empty
signature. -/
theorem not_mem_range_embedBlob_iff (x : Blob S.toCls) :
    x ∉ Set.range S.embedBlob ↔ x = .cell S.emptySig ∧ ¬ S.ListedEmpty := by
  constructor
  · intro hx
    rcases x with _ | p | ⟨p, c⟩ | s
    · exact absurd ⟨.root, rfl⟩ hx
    · exact absurd ⟨.persp p, rfl⟩ hx
    · exact absurd ⟨.cls p c, rfl⟩ hx
    · obtain ⟨i, hi⟩ := S.cellSum_bijective.2 s
      rcases i with t | h
      · exact absurd ⟨.cell t, by rw [← hi]; rfl⟩ hx
      · rw [← hi]; exact ⟨rfl, h.down⟩
  · rintro ⟨rfl, hE⟩ ⟨u, hu⟩
    rcases u with _ | p | ⟨p, c⟩ | t <;> simp only [embedBlob, reduceCtorEq, Blob.cell.injEq] at hu
    exact hE ⟨t.2.choose, t.2.choose_spec.trans (congrArg Subtype.val hu)⟩

/-- **The placement of listed bearers is unchanged.** -/
theorem embedBlob_model (u : Blob S.toClsL) (b : {b // b ∈ S.bs}) :
    b.1 ∈ cellμ S.toCls (S.embedBlob u) ↔ b ∈ cellμ S.toClsL u := by
  rcases u with _ | p | ⟨p, c⟩ | s <;> simp only [embedBlob, cellμ, Set.mem_empty_iff_false]
  show sig S.toCls b.1 = s.1 ↔ sig S.toClsL b = s.1
  rw [S.sig_listed]

/-- **Every unlisted bearer is placed at the empty-signature cell, and nowhere else.** -/
theorem unlisted_model {b : ℕ} (hb : b ∉ S.bs) (x : Blob S.toCls) :
    b ∈ cellμ S.toCls x ↔ x = .cell S.emptySig := by
  rcases x with _ | p | ⟨p, c⟩ | s <;>
    simp only [cellμ, Set.mem_empty_iff_false, reduceCtorEq, Blob.cell.injEq]
  show sig S.toCls b = s.1 ↔ s = S.emptySig
  rw [S.sig_unlisted hb]
  constructor
  · intro h; exact Subtype.ext h.symm
  · rintro rfl; rfl

end Organization.CellGen.Spec

namespace Organization.CellGen

/-- On `spec3` every listed bearer is in some class, so the general cell organization has exactly
one cell more than the generated one, the orphan empty-signature cell. -/
theorem spec3_extra_cell : spec3.WellTagged ∧ ¬ spec3.ListedEmpty := by
  have hT : spec3.WellTagged := by unfold Spec.WellTagged; decide
  refine ⟨hT, fun h => ?_⟩
  obtain ⟨b, hb, hno⟩ := (spec3.listedEmpty_iff hT).1 h
  revert b; decide

end Organization.CellGen
