import CascadeMemory.Reorganization.Refinement.Directional
import CascadeMemory.Reorganization.Refinement.TreeRefinement

/-!
# Containment and quantification over blobs under a refinement

The field `contain` of `Refines` is the correspondence for containment between old blobs.  Its backward half follows
from none of the other premises (`contain_independent`), and on an acyclic organization it keeps old blobs distinct
(`eq_of_contain`).  The field `newBeneath` does not follow from the others either (`newBeneath_independent`).

A statement that quantifies over all blobs can change under the plain furnace refinement, which satisfies every premise
(`blob_quantifier_changes`).  The blobs at or above the image of an old atomic place are exactly the images of old blobs
when no new blob is at or above such an image, and only then, provided that the source is acyclic and containment
between old blobs is kept forward (`above_atomic_iff_of_contain`).  In a refinement of acyclic organizations
`newBeneath` gives this condition (`Refines.above_atomic_iff`).  The condition does not give `newBeneath`: a new blob
may stand beside the old ones (`newBeneath_independent`).
-/

set_option autoImplicit false

namespace Cascade.Reorganization.Refinement

open FinHigraph

theorem eq_of_contain {O O' : Org} {g : ℕ → ℕ} {hr : ∀ X, X < O.n → g X < O'.n} (hc : O.H.Acyclic)
    (h : ∀ X Y, O'.H.SubStar (gF g hr X) (gF g hr Y) → O.H.SubStar X Y) {X Y : Fin O.n} (e : g X = g Y) : X = Y := by
  have e' : gF g hr X = gF g hr Y := Fin.ext e
  exact eq_of_subStar hc (h X Y (e' ▸ .refl)) (h Y X (e' ▸ .refl))

theorem exists_atomic_below {n : ℕ} (H : FinHigraph n) (hc : H.acyclicCheck = true) (x : Fin n) :
    ∃ a, H.SubStar x a ∧ H.sub a = [] := by
  induction hk : H.rankF n x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases h0 : H.sub x = []
    · exact ⟨x, .refl, h0⟩
    · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ h0
      obtain ⟨a, ha, h⟩ := ih _ (hk ▸ H.rankOK_of_check hc x y hy) y rfl
      exact ⟨a, .head hy ha, h⟩

theorem above_atomic_iff_of_contain {O O' : Org} {g : ℕ → ℕ} {hr : ∀ X, X < O.n → g X < O'.n}
    (hc : O.H.acyclicCheck = true)
    (hs : ∀ X Y : Fin O.n, O.H.SubStar X Y → O'.H.SubStar (gF g hr X) (gF g hr Y)) :
    (∀ Z : Fin O'.n, (∃ X : Fin O.n, O.H.sub X = [] ∧ O'.H.SubStar Z (gF g hr X)) ↔ ∃ Y, gF g hr Y = Z) ↔
      ∀ Z : Fin O'.n, (∀ Y, gF g hr Y ≠ Z) → ∀ X : Fin O.n, O.H.sub X = [] → ¬ O'.H.SubStar Z (gF g hr X) := by
  refine forall_congr' fun Z => ⟨fun h hn X h0 hZ => ?_, fun h => ⟨fun ⟨X, h0, hZ⟩ => ?_, ?_⟩⟩
  · obtain ⟨Y, hY⟩ := h.1 ⟨X, h0, hZ⟩
    exact hn Y hY
  · by_contra hn
    exact h (fun Y hY => hn ⟨Y, hY⟩) X h0 hZ
  · rintro ⟨Y, rfl⟩
    obtain ⟨X, hX, h0⟩ := exists_atomic_below O.H hc Y
    exact ⟨X, h0, hs _ _ hX⟩

theorem Refines.above_atomic_iff {O O' : Org} {g : ℕ → ℕ} (hR : Refines O O' g) (hc : O.H.acyclicCheck = true)
    (hc' : O'.H.acyclicCheck = true) (Z : Fin O'.n) :
    (∃ X : Fin O.n, O.H.sub X = [] ∧ O'.H.SubStar Z (gF g hR.range X)) ↔ ∃ Y, gF g hR.range Y = Z := by
  refine (above_atomic_iff_of_contain hc fun X Y => (hR.contain X Y).1).2 (fun Z hn X _ hZ => ?_) Z
  obtain ⟨W, hW, hs⟩ := hR.newBeneath Z fun Y h => hn Y (Fin.ext h)
  cases subStar_atomic hW ((hR.contain _ _).2 (hs.to_reflTransGen.trans hZ))
  exact O'.H.acyclic_of_check hc' _ (hs.trans_left hZ)

/-! ## Independence -/

/-- An occupied and an empty atomic place. -/
def twoPlaces : Org := ⟨2, FinHigraph.mk' 2 [[], []] [] [], fun x => if x.val = 0 then [0] else []⟩

/-- The empty place becomes a part of the occupied one, whose bearer moves to a new part. -/
def nestedPlaces : Org := ⟨3, FinHigraph.mk' 3 [[2, 1], [], []] [] [], fun x => if x.val = 2 then [0] else []⟩

/-- One occupied atomic place. -/
def onePlace : Org := ⟨1, FinHigraph.mk' 1 [[]] [] [], fun _ => [0]⟩

theorem premises_of_atomic {O O' : Org} {g : ℕ → ℕ} {hr : ∀ X, X < O.n → g X < O'.n} (h0 : ∀ X, O.H.sub X = [])
    (he : O.H.edge = []) (he' : O'.H.edge = []) :
    KeepsChildren O O' g hr ∧ KeepsPartitioned O O' g hr ∧ KeepsLabels O O' g hr ∧ NoNewEdges O O' g hr :=
  ⟨fun X h => absurd (h0 X) h, fun X h => absurd (h0 X) h, fun X h => absurd (h0 X) h, fun u v => by simp [he, he']⟩

theorem contain_independent :
    let hr := keepBlobs_lt (show 2 ≤ 3 by decide)
    ConstituencyCorrespondence twoPlaces nestedPlaces (keepBlobs 2 3) (OldBearer twoPlaces) ∧
      (∀ Y : Fin nestedPlaces.n, (∀ X : Fin twoPlaces.n, keepBlobs 2 3 X ≠ Y) →
        ∃ X : Fin twoPlaces.n, twoPlaces.H.sub X = [] ∧ nestedPlaces.H.SubPlus (gF (keepBlobs 2 3) hr X) Y) ∧
      NoNewOrthogonality twoPlaces nestedPlaces (keepBlobs 2 3) hr ∧
      (KeepsChildren twoPlaces nestedPlaces (keepBlobs 2 3) hr ∧
        KeepsPartitioned twoPlaces nestedPlaces (keepBlobs 2 3) hr ∧
        KeepsLabels twoPlaces nestedPlaces (keepBlobs 2 3) hr ∧ NoNewEdges twoPlaces nestedPlaces (keepBlobs 2 3) hr) ∧
      nestedPlaces.H.SubStar ⟨0, by decide⟩ ⟨1, by decide⟩ ∧ ¬ twoPlaces.H.SubStar ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  have hc : twoPlaces.H.acyclicCheck = true := by decide
  have hc' : nestedPlaces.H.acyclicCheck = true := by decide
  refine ⟨cc_of_check (hr := keepBlobs_lt (by decide)) hc hc' keepBlobs_out [0]
      (fun b hb => oldBearer_mem hc [0] (by decide) hb) (by decide), fun Y hY => ⟨⟨0, by decide⟩, by decide, ?_⟩,
    noNewOrth_of_check hc' (by decide), premises_of_atomic (by decide) rfl rfl,
    .single (show _ ∈ nestedPlaces.H.sub ⟨0, by decide⟩ by decide), fun h => ?_⟩
  · fin_cases Y
    · exact absurd rfl (hY ⟨0, by decide⟩)
    · exact absurd rfl (hY ⟨1, by decide⟩)
    · exact .single (show _ ∈ nestedPlaces.H.sub ⟨0, by decide⟩ by decide)
  · exact absurd (congrArg Fin.val (subStar_atomic (by decide) h)) (by decide)

theorem newBeneath_independent :
    let hr := keepBlobs_lt (show 1 ≤ 2 by decide)
    ConstituencyCorrespondence onePlace twoPlaces (keepBlobs 1 2) (OldBearer onePlace) ∧
      (∀ X Y : Fin onePlace.n, onePlace.H.SubStar X Y ↔ twoPlaces.H.SubStar (gF (keepBlobs 1 2) hr X)
        (gF (keepBlobs 1 2) hr Y)) ∧
      NoNewOrthogonality onePlace twoPlaces (keepBlobs 1 2) hr ∧
      (KeepsChildren onePlace twoPlaces (keepBlobs 1 2) hr ∧ KeepsPartitioned onePlace twoPlaces (keepBlobs 1 2) hr ∧
        KeepsLabels onePlace twoPlaces (keepBlobs 1 2) hr ∧ NoNewEdges onePlace twoPlaces (keepBlobs 1 2) hr) ∧
      (∀ X, ¬ twoPlaces.H.SubPlus X ⟨1, by decide⟩) ∧ ¬ twoPlaces.H.SubStar ⟨1, by decide⟩ ⟨0, by decide⟩ := by
  have hc : onePlace.H.acyclicCheck = true := by decide
  have hc' : twoPlaces.H.acyclicCheck = true := by decide
  refine ⟨cc_of_check (hr := keepBlobs_lt (by decide)) hc hc' keepBlobs_out [0]
      (fun b hb => oldBearer_mem hc [0] (by decide) hb) (by decide), contain_of_check hc hc' (by decide),
    noNewOrth_of_check hc' (by decide), premises_of_atomic (by decide) rfl rfl, fun X h => ?_, fun h => ?_⟩
  · obtain ⟨y, hy, _⟩ := Relation.TransGen.head'_iff.1 h
    have h0 : ∀ X, twoPlaces.H.sub X = [] := by decide
    exact List.ne_nil_of_mem hy (h0 X)
  · exact absurd (congrArg Fin.val (subStar_atomic (by decide) h)) (by decide)

theorem blob_quantifier_changes :
    (∀ Z, ¬ O1.H.SubPlus ⟨1, by decide⟩ Z) ∧ ∃ Z, O2.H.SubPlus ⟨1, by decide⟩ Z := by
  refine ⟨fun Z h => ?_, ⟨2, by decide⟩, .single (show _ ∈ O2.H.sub ⟨1, by decide⟩ by decide)⟩
  obtain ⟨y, hy, _⟩ := Relation.TransGen.head'_iff.1 h
  exact List.ne_nil_of_mem hy (by decide)

end Cascade.Reorganization.Refinement
