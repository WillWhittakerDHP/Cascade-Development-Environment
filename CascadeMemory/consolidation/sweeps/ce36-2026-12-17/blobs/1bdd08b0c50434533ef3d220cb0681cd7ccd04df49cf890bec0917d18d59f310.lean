import Organization.ProductMeaning

/-!
# critic-2 (A002): the NSpec generator against the release's `Spec.prodOrg`

Definitions `Kind`, `NSpec`, `par`, `tkids`, `N`, `cells`, `subN`, `H`, `μN`, `μF`, `org` are copied
verbatim from `Research/A002/NestedProduct.lean` (workspace formal-a002-nested; its branch was not
fetchable).  Only `decide` facts about them are used here.

Claim under review (P1): `org` well formed ↔ `bs.Nodup ∧ NoShare`, "NoShare generalizing OnePersp".
-/

namespace A002Critic2
open Cascade Cascade.FinHigraph Organization.CellGen

inductive Kind | leaf | cls | asp
  deriving DecidableEq, Repr

structure NSpec where
  m : ℕ
  kind : ℕ → Kind
  parent : ℕ → ℕ
  test : ℕ → ℕ → Bool
  bs : List ℕ

namespace NSpec
variable (S : NSpec)
def par (j : ℕ) : ℕ := if S.parent j < j then S.parent j else 0
def tkids (i : ℕ) : List ℕ := (List.range S.m).filter (fun j => j != 0 && S.par j == i)
def N : ℕ := S.m + S.bs.length
def cells (i : ℕ) : List ℕ :=
  ((List.range S.bs.length).filter (fun k => S.test i (S.bs.getD k 0))).map (S.m + ·)
def subN (x : ℕ) : List ℕ :=
  if x < S.m then (if S.kind x = .leaf then S.cells x else S.tkids x) else []
def H : FinHigraph S.N where
  sub x := toFin S.N (S.subN x.val)
  comp x y := if x.val < S.m ∧ S.kind x.val = .asp then y.val else 0
  edge := []
def μN (x : ℕ) : List ℕ := if S.m ≤ x then [S.bs.getD (x - S.m) 0] else []
def μF (x : Fin S.N) : List ℕ := S.μN x.val
def org : Org := ⟨S.N, S.H, S.μF⟩
end NSpec

/-- Depth-one translation of a release classification: root aspect node `0`, class node `1 + p` per
perspective, leaf `1 + np + k` per class `k`, hung below `1 + ks[k]`. -/
def toN (S : Spec) : NSpec where
  m := 1 + S.np + S.K
  kind i := if i = 0 then .asp else if i ≤ S.np then .cls else .leaf
  parent j := if j ≤ S.np then 0 else 1 + S.ks.getD (j - 1 - S.np) 0
  test l b := S.cls (l - 1 - S.np) b
  bs := S.bs

/-! ## 1. The `Nodup` conjunct is an artifact of one-cell-per-listed-bearer -/

/-- `Px.spec` with bearer `100` listed twice. -/
def pxDup : Spec where
  np := 2
  ks := [0, 1]
  bs := [100, 200, 100]
  cls k b := (k == 0 && b == 100) || (k == 1 && b == 200)

/-- The release's signature-cell product presentation is well formed with a duplicated listing … -/
theorem pxDup_release_wf : pxDup.prodOrg.wellFormed = true := pxDup.prod_wellFormed_iff.2 (by decide)

/-- … while the NSpec presentation of the same classification is not (two cells hold `100`). -/
theorem pxDup_nspec_not_wf : (toN pxDup).org.wellFormed = false := by decide

/-! ## 2. Agreement on well-tagged release instances (finite check) -/

theorem agree_px : (toN Px.spec).org.wellFormed = Px.spec.prodOrg.wellFormed := by decide
theorem agree_spec3 : (toN spec3).org.wellFormed = spec3.prodOrg.wellFormed := by decide
theorem agree_specW : (toN Px.specW).org.wellFormed = Px.specW.prodOrg.wellFormed := by decide
theorem agree_spec0 : (toN Px.spec0).org.wellFormed = Px.spec0.prodOrg.wellFormed := by decide
theorem agree_unclassified :
    (toN Boundary.unclassifiedSpec).org.wellFormed =
      Boundary.unclassifiedSpec.prodOrg.wellFormed := by decide

/-! ## 3. Untagged classes have no place in an NSpec tree -/

/-- Release: a class tagged `5` (no such perspective) is ignored; well formed. -/
theorem untagged_release_wf : Boundary.untaggedSpec.prodOrg.wellFormed = true :=
  Boundary.untaggedSpec.prod_wellFormed_iff.2 (by decide)

/-- NSpec: every node lies in the root's tree (`par j < j`, default root), so the untagged class's
leaf becomes a third component of the root and shares bearer `100`. -/
theorem untagged_nspec_not_wf : (toN Boundary.untaggedSpec).org.wellFormed = false := by decide

/-! ## 4. Meanings agree where both are well formed (computed) -/

theorem px_root_same :
    ordMeaning (toN Px.spec).H (toN Px.spec).μF ⟨0, by decide⟩ =
      ordMeaning Px.spec.prodH Px.spec.μF Px.spec.rootF := by decide

end A002Critic2
