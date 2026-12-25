import Organization.ProductMeaning
import CascadeMemory.Organization.ProductMeaning.NestedClassification

open Cascade.Organization.ProductMeaning.NestedClassification (Kind NSpec)
open Cascade.Organization.ProductMeaning.NestedClassification.NSpec (H N cells org par subN tkids μF μN)


/-!
# Classifications by perspectives compared with nested classifications

`toN` presents a classification by perspectives as a nesting of depth one.  For a well-tagged `S`,
`(toN S).NoShare ↔ S.OnePersp` (`noShare_iff`, in `ProductMeaning/PerspectivesAsNesting.lean`), so by
`NSpec.wellFormed_iff` the presentation `(toN S).org` is well formed iff `S.bs.Nodup` and `S.OnePersp`; for a listing
without repetition the two organizations are therefore equally well formed (`toN_wellFormed_eq`, in the same file).

`Spec.prodOrg` has one cell per signature and needs no `Nodup`: `pxDup`, which lists a bearer twice, is well formed
there and not under `toN`.  Without the tagging hypothesis the two also differ (`untagged_release_wf`,
`untagged_nspec_not_wf`): `Spec.prodOrg` ignores a class tagged with a missing perspective, while `toN` hangs its leaf
below the root as a further component.
-/

namespace Cascade.Organization.ProductMeaning.NestedComparison
open Cascade Cascade.FinHigraph _root_.Organization.CellGen

/-- Depth-one translation of a classification by perspectives: root aspect node `0`, class node `1 + p` per
perspective, leaf `1 + np + k` per class `k`, hung below `1 + ks[k]`. -/
def toN (S : Spec) : NSpec where
  m := 1 + S.np + S.K
  kind i := if i = 0 then .asp else if i ≤ S.np then .cls else .leaf
  parent j := if j ≤ S.np then 0 else 1 + S.ks.getD (j - 1 - S.np) 0
  test l b := S.cls (l - 1 - S.np) b
  bs := S.bs

/-! ## 1. A listing with a repeated bearer -/

/-- `Px.spec` with bearer `100` listed twice. -/
def pxDup : Spec where
  np := 2
  ks := [0, 1]
  bs := [100, 200, 100]
  cls k b := (k == 0 && b == 100) || (k == 1 && b == 200)

theorem pxDup_release_wf : pxDup.prodOrg.wellFormed = «true» := pxDup.prod_wellFormed_iff.2 (by decide)

theorem pxDup_nspec_not_wf : (toN pxDup).org.wellFormed = «false» := by decide

/-! ## 2. A class tagged with a missing perspective -/

theorem untagged_release_wf : Boundary.untaggedSpec.prodOrg.wellFormed = «true» :=
  Boundary.untaggedSpec.prod_wellFormed_iff.2 (by decide)

theorem untagged_nspec_not_wf : (toN Boundary.untaggedSpec).org.wellFormed = «false» := by decide

end Cascade.Organization.ProductMeaning.NestedComparison
