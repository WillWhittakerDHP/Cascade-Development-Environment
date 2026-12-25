import CascadeMemory.Reorganization.Refinement.AtomCorrespondence
import CascadeMemory.Reorganization.Refinement.BlobQuantifiers

/-!
# What refinements allow at old atomic places

`Refines` compares placements of old bearers only: any other bearers may be placed anywhere
(`refines_of_old_placements`), also at an old atomic place that stays atomic.  None of the five premises of
`Directional` (`KeepsChildren` even as sets) is necessary for keeping the four organizational atoms about old bearers:
all of them can fail at places that hold no bearer (`premises_not_necessary`).  Refinements by one layer of cells do not
compose to such a refinement (`oneLayer_not_comp`), though `Refines` does compose (`Refines.comp`).
-/

set_option autoImplicit false

namespace Cascade.Reorganization.Refinement

open FinHigraph

theorem refines_of_old_placements (O : Org) (μ' : Fin O.n → List ℕ)
    (h : ∀ x, O.H.sub x = [] → ∀ b, OldBearer O b → (b ∈ μ' x ↔ b ∈ O.μ x)) : Refines O ⟨O.n, O.H, μ'⟩ id where
  range _ h := h
  out _ h := h
  inj _ _ _ _ h := h
  contain _ _ := .rfl
  const _ b hb := exists_congr fun _ => exists_congr fun a => and_congr_right fun _ => and_congr_right fun h0 =>
      h a h0 b hb
  newBeneath Y hY := absurd rfl (hY Y)

theorem refines_of_check {O O' : Org} (hn : O.n ≤ O'.n) (hc : O.H.acyclicCheck = true) (hc' : O'.H.acyclicCheck = true)
    (l : List ℕ) (hl : ∀ X : Fin O.n, ∀ b ∈ O.constSet X, b ∈ l)
    (hsub : ∀ X Y : Fin O.n, Y ∈ X :: O.H.desc X ↔
      gF (keepBlobs O.n O'.n) (keepBlobs_lt hn) Y ∈ gF (keepBlobs O.n O'.n) (keepBlobs_lt hn) X ::
        O'.H.desc (gF (keepBlobs O.n O'.n) (keepBlobs_lt hn) X))
    (hconst : ∀ X : Fin O.n, ∀ b ∈ l, b ∈ O'.constSet (gF (keepBlobs O.n O'.n) (keepBlobs_lt hn) X) ↔ b ∈ O.constSet X)
    (hnew : ∀ Y : Fin O'.n, O.n ≤ Y → ∃ X : Fin O.n, O.H.sub X = [] ∧
      Y ∈ O'.H.desc (gF (keepBlobs O.n O'.n) (keepBlobs_lt hn) X)) : Refines O O' (keepBlobs O.n O'.n) where
  range := keepBlobs_lt hn
  out := keepBlobs_out
  inj _ _ _ _ h := keepBlobs_injective hn h
  contain := contain_of_check hc hc' hsub
  const := cc_of_check (hr := keepBlobs_lt hn) hc hc' keepBlobs_out l (fun _ hb => oldBearer_mem hc l hl hb) hconst
  newBeneath Y hY := by
    obtain ⟨X, hX, h⟩ := hnew Y (not_lt.1 fun h => hY ⟨Y, h⟩ (by simp [keepBlobs, h]))
    exact ⟨X, hX, (O'.H.mem_desc_iff hc' _ _).1 h⟩

/-! ## The premises are not necessary -/

/-- A place that holds bearer 0, and an empty place with one empty part. -/
def besideEmpty : Org := ⟨3, FinHigraph.mk' 3 [[], [2], []] [] [], fun x => if x.val = 0 then [0] else []⟩

/-- The empty places change: new parts, orthogonality, labels and an edge. -/
def besideChanged : Org := ⟨5, FinHigraph.mk' 5 [[], [2, 3], [3, 4], [], []] [[], [0, 0, 1, 0], [0, 0, 0, 0, 1]]
  [(1, 2)],
  fun x => if x.val = 0 then [0] else []⟩

theorem premises_not_necessary :
    let hr := keepBlobs_lt (show 3 ≤ 5 by decide)
    Refines besideEmpty besideChanged (keepBlobs 3 5) ∧ OldBearer besideEmpty 0 ∧
      AtomCorrespondence besideEmpty besideChanged (keepBlobs 3 5) (OldBearer besideEmpty) ∧
      ¬ NoNewOrthogonality besideEmpty besideChanged (keepBlobs 3 5) hr ∧
      ¬ KeepsChildrenSet besideEmpty besideChanged (keepBlobs 3 5) hr ∧
      ¬ KeepsPartitioned besideEmpty besideChanged (keepBlobs 3 5) hr ∧
      ¬ KeepsLabels besideEmpty besideChanged (keepBlobs 3 5) hr ∧
      ¬ NoNewEdges besideEmpty besideChanged (keepBlobs 3 5) hr := by
  intro hr
  have hc : besideEmpty.H.acyclicCheck = true := by decide
  have hc' : besideChanged.H.acyclicCheck = true := by decide
  have hR : Refines besideEmpty besideChanged (keepBlobs 3 5) :=
    refines_of_check (O := besideEmpty) (O' := besideChanged) (by decide) hc hc' [0]
      (by decide) (by decide) (by decide) (by decide)
  have hold {b} (hb : OldBearer besideEmpty b) : b = 0 := by simpa using oldBearer_mem hc [0] (by decide) hb
  have h1 : ∀ X, ConstituentOf besideEmpty.H besideEmpty.μ X 0 → X = ⟨0, by decide⟩ := by
    simp only [← besideEmpty.mem_constSet hc]; decide
  have h1' : ∀ X, ConstituentOf besideChanged.H besideChanged.μ X 0 → X = ⟨0, by decide⟩ := by
    simp only [← besideChanged.mem_constSet hc']; decide
  have hg {X} (h : keepBlobs 3 5 X = 0) : X = 0 := by unfold keepBlobs at h; split at h <;> omega
  have hw {k y} (h : besideEmpty.H.Walk k ⟨0, by decide⟩ y) : y = ⟨0, by decide⟩ := by
    cases h with
    | nil => rfl
    | snoc _ he => exact absurd he List.not_mem_nil
  have hw' {k x y} (h : besideChanged.H.Walk k x y) (hx : x = ⟨0, by decide⟩) : y = ⟨0, by decide⟩ := by
    have h0 : ∀ z, (⟨0, by decide⟩, z) ∉ besideChanged.H.edge := by decide
    induction h with
    | nil => exact hx
    | snoc _ he ih => exact absurd (ih hx ▸ he) (h0 _)
  refine ⟨hR, ⟨_, (besideEmpty.mem_constSet hc ⟨0, by decide⟩ 0).1 (by decide)⟩,
    ⟨hR.const, fun X b hb => ?_, fun X c b hb => ?_, ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_,
      fun h => ?_, fun h => ?_⟩
  · cases hold hb
    constructor
    · rintro ⟨_, h⟩
      cases hg (congrArg Fin.val (h1' _ (constituent_of_means_atom _ _ h)))
      exact ⟨by decide, .atom rfl (by decide)⟩
    · rintro ⟨_, h⟩
      cases congrArg Fin.val (h1 _ (constituent_of_means_atom _ _ h))
      exact ⟨by decide, .atom rfl (by decide)⟩
  · cases hold hb
    constructor
    · rintro ⟨_, _, y, hy, h⟩
      exact absurd (h1' y h ▸ mem_sub_of_mem_component _ hy)
          (by generalize (⟨_, _⟩ : Fin besideChanged.n) = x; decide +revert)
    · rintro ⟨_, _, y, hy, h⟩
      exact absurd (h1 y h ▸ mem_sub_of_mem_component _ hy)
          (by generalize (⟨_, _⟩ : Fin besideEmpty.n) = x; decide +revert)
  · refine (reachCorrespondence_iff_walks (hr := hr) keepBlobs_out).2 fun Y b hb => ?_
    cases hold hb
    refine ⟨fun k a h hb => ?_, fun k A h hb => ?_⟩
    · cases Fin.ext (hg (congrArg Fin.val (hw' h (h1' a hb)))) (a := Y) (b := ⟨0, by decide⟩)
      exact ⟨0, k.zero_le, _, .nil _, _, .refl, rfl, by decide⟩
    · cases h1 A hb
      cases hw h
      exact ⟨0, k.zero_le, _, .nil _, _, .refl, rfl, by decide⟩
  · exact absurd (h ⟨2, by decide⟩ (by decide) _ .refl) (by decide)
  · exact absurd ((h ⟨1, by decide⟩ (by decide) ⟨3, by decide⟩).1 (by decide)) (by decide)
  · exact absurd (h ⟨1, by decide⟩ (by decide)) (by decide)
  · exact absurd (h ⟨1, by decide⟩ (by decide) ⟨2, by decide⟩ (by decide)) (by decide)
  · obtain ⟨x, _, hx, _⟩ := (h ⟨1, by decide⟩ ⟨2, by decide⟩).1 (by decide)
    exact absurd hx List.not_mem_nil

/-! ## One layer of cells -/

/-- `O'` refines the atomic places of `O` by one layer of cells: the image of each has only atomic parts, one of which,
its cell, holds the bearers of the place. -/
def OneLayer (O O' : Org) (g : ℕ → ℕ) (hr : ∀ X, X < O.n → g X < O'.n) : Prop :=
  ∃ cell : Fin O.n → Fin O'.n, ∀ X, O.H.sub X = [] →
    cell X ∈ O'.H.sub (gF g hr X) ∧ O'.μ (cell X) = O.μ X ∧ ∀ y ∈ O'.H.sub (gF g hr X), O'.H.sub y = []

/-- The part of `O1` has in turn one part, which holds bearer 0. -/
def placeWithTwoLayers : Org := ⟨3, FinHigraph.mk' 3 [[1], [2], []] [] [], fun x => if x.val = 2 then [0] else []⟩

theorem oneLayer_not_comp :
    let h₁ := keepBlobs_lt (show 1 ≤ 2 by decide)
    let h₂ := keepBlobs_lt (show 2 ≤ 3 by decide)
    (Refines onePlace O1 (keepBlobs 1 2) ∧ KeepsChildren onePlace O1 (keepBlobs 1 2) h₁ ∧
      OneLayer onePlace O1 (keepBlobs 1 2) h₁) ∧
    (Refines O1 placeWithTwoLayers (keepBlobs 2 3) ∧
      KeepsChildren O1 placeWithTwoLayers (keepBlobs 2 3) h₂ ∧
      OneLayer O1 placeWithTwoLayers (keepBlobs 2 3) h₂) ∧
    ¬ OneLayer onePlace placeWithTwoLayers (keepBlobs 2 3 ∘ keepBlobs 1 2) fun X hX => h₂ _ (h₁ X hX) := by
  refine ⟨⟨refines_of_check (O := onePlace) (O' := O1) (by decide) (by decide) (by decide) [0] (by decide) (by decide)
      (by decide) (by decide), by unfold KeepsChildren; decide, fun _ => ⟨1, by decide⟩, by decide⟩,
    ⟨refines_of_check (O := O1) (O' := placeWithTwoLayers) (by decide) (by decide) (by decide) [0] (by decide)
      (by decide)
      (by decide) (by decide), by unfold KeepsChildren; decide, fun _ => ⟨2, by decide⟩, by decide⟩, ?_⟩
  rintro ⟨_, h⟩
  exact absurd ((h ⟨0, by decide⟩ (by decide)).2.2 ⟨1, by decide⟩ (by decide)) (by decide)

end Cascade.Reorganization.Refinement
