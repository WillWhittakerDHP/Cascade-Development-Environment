import CascadeMemory.Reorganization.Refinement.AtomCorrespondence
import CascadeMemory.Reorganization.Refinement.BlobQuantifiers

/-!
# Empty atomic places

Two empty atomic parts of one place can be merged while the five premises of `Directional` hold and all four
organizational atoms are kept (`merge_empty_places`), so these do not exclude merging.  `Refines` does, by its
injectivity and, for acyclic organizations, already by the backward half of `contain` (`eq_of_contain`).  An empty
atomic place can receive a partitioned interior: `NoNewOrthogonality` then fails, the other premises hold, and
membership is kept by `memberCorrespondence_of` (`orthogonality_at_empty_place`).
-/

set_option autoImplicit false

namespace Cascade.Reorganization.Refinement

open FinHigraph

/-- A place with three atomic parts, of which only the last holds a bearer. -/
def threeParts : Org := ⟨4, FinHigraph.mk' 4 [[1, 2, 3], [], [], []] [] [], fun x => if x.val = 3 then [0] else []⟩

/-- The two empty parts are one blob, listed twice. -/
def mergedParts : Org := ⟨3, FinHigraph.mk' 3 [[1, 1, 2], [], []] [] [], fun x => if x.val = 2 then [0] else []⟩

/-- The renaming that sends blobs 1 and 2 to 1 and moves later indices down by one. -/
def mergeParts (X : ℕ) : ℕ := if X < 2 then X else X - 1

theorem mergeParts_lt : ∀ X, X < threeParts.n → mergeParts X < mergedParts.n := by decide

theorem merge_empty_places :
    threeParts.wellFormed = true ∧ mergedParts.wellFormed = true ∧ mergeParts 1 = mergeParts 2 ∧
      (∀ X, threeParts.n ≤ X → mergedParts.n ≤ mergeParts X) ∧
      NoNewOrthogonality threeParts mergedParts mergeParts mergeParts_lt ∧
      KeepsChildren threeParts mergedParts mergeParts mergeParts_lt ∧
      KeepsPartitioned threeParts mergedParts mergeParts mergeParts_lt ∧
      KeepsLabels threeParts mergedParts mergeParts mergeParts_lt ∧
      NoNewEdges threeParts mergedParts mergeParts mergeParts_lt ∧
      AtomCorrespondence threeParts mergedParts mergeParts (OldBearer threeParts) := by
  have hc : threeParts.H.acyclicCheck = true := by decide
  have hc' : mergedParts.H.acyclicCheck = true := by decide
  have hout : ∀ X, threeParts.n ≤ X → mergedParts.n ≤ mergeParts X := fun X (hX : 4 ≤ X) => by
    change 3 ≤ mergeParts X
    unfold mergeParts; split_ifs <;> omega
  have h1 : NoNewOrthogonality threeParts mergedParts mergeParts mergeParts_lt := noNewOrth_of_check hc' (by decide)
  have h2 : KeepsChildren threeParts mergedParts mergeParts mergeParts_lt := by unfold KeepsChildren; decide
  have h4 : KeepsLabels threeParts mergedParts mergeParts mergeParts_lt := by unfold KeepsLabels; decide
  exact ⟨by decide, by decide, rfl, hout, h1, h2, keepsPartitioned_of_set (keepsChildrenSet_of h2) h4, h4,
    fun _ _ => ⟨fun h => (List.not_mem_nil h).elim, fun ⟨_, _, h, _⟩ => (List.not_mem_nil h).elim⟩,
    atomCorrespondence_of (cc_of_check (hr := mergeParts_lt) hc hc' hout [0]
      (fun _ hb => oldBearer_mem hc [0] (by decide) hb) (by decide)) hout (fun X h _ => h1 X h)
      (keepsChildrenSet_of h2) h4 fun _ _ =>
        ⟨fun h => (List.not_mem_nil h).elim, fun ⟨_, h, _⟩ => (List.not_mem_nil h).elim⟩⟩

/-- `twoPlaces` with two orthogonal parts in its empty place. -/
def partitionedEmptyPlace : Org :=
  ⟨4, FinHigraph.mk' 4 [[], [2, 3], [], []] [[], [0, 0, 0, 1]] [], fun x => if x.val = 0 then [0] else []⟩

theorem orthogonality_at_empty_place :
    let hr := keepBlobs_lt (show 2 ≤ 4 by decide)
    partitionedEmptyPlace.wellFormed = true ∧
      ConstituencyCorrespondence twoPlaces partitionedEmptyPlace (keepBlobs 2 4) (OldBearer twoPlaces) ∧
      ¬ NoNewOrthogonality twoPlaces partitionedEmptyPlace (keepBlobs 2 4) hr ∧
      (KeepsChildren twoPlaces partitionedEmptyPlace (keepBlobs 2 4) hr ∧
        KeepsPartitioned twoPlaces partitionedEmptyPlace (keepBlobs 2 4) hr ∧
        KeepsLabels twoPlaces partitionedEmptyPlace (keepBlobs 2 4) hr ∧
        NoNewEdges twoPlaces partitionedEmptyPlace (keepBlobs 2 4) hr) ∧
      MemberCorrespondence twoPlaces partitionedEmptyPlace (keepBlobs 2 4) (OldBearer twoPlaces) := by
  intro hr
  have hc : twoPlaces.H.acyclicCheck = true := by decide
  have hcc : ConstituencyCorrespondence twoPlaces partitionedEmptyPlace (keepBlobs 2 4) (OldBearer twoPlaces) :=
    cc_of_check (hr := hr) hc (by decide) keepBlobs_out [0] (fun _ hb => oldBearer_mem hc [0] (by decide) hb)
        (by decide)
  have hp : KeepsChildren twoPlaces partitionedEmptyPlace (keepBlobs 2 4) hr ∧ _ :=
      premises_of_atomic (by decide) rfl rfl
  refine ⟨by decide, hcc, fun h => absurd (h ⟨1, by decide⟩ (by decide) _ .refl) (by decide), hp,
    memberCorrespondence_of hcc keepBlobs_out ?_ (keepsChildrenSet_of hp.1) hp.2.1⟩
  rintro X - ⟨b, hb, -⟩ y hy
  obtain rfl : X = ⟨0, by decide⟩ := by revert hb; fin_cases X <;> simp [twoPlaces]
  obtain rfl := subStar_atomic (by decide) hy
  decide

end Cascade.Reorganization.Refinement
