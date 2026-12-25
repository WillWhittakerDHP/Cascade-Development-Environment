import CascadeMemory.Organization.Adjacency.StructuralLaws
import CascadeMemory.Reorganization.Refinement.Directional
import Reduce.Plan

/-!
# Routes over an ungated view

When no edge of a view is gated, its frontier formula names only constituents (`frontierFml_structural`,
`frontierFml_orgOK`).  So whether two descriptions are joined depends on what they refer to and on nothing else in the
world (`viewSem_iff_of_ref_eq`).  After a reorganization that keeps constituency among the bearers referred to,
the renamed formula says of the new organization what the view says of the old one, whatever happened to reach,
membership and components (`fsem_mapOrg_frontierFml_iff`).
-/

set_option autoImplicit false

namespace Cascade.Ops.UngatedViews

open Prep Reduce Cascade.Organization.Adjacency Cascade.Reorganization.Refinement

theorem frontierFml_structural (O : Org) (V : View O) (t u : Tm) : Structural (frontierFml O V t u) = true := by
  unfold frontierFml
  induction frontierPairs O V with
  | nil => rfl
  | cons p l ih => simpa [pairTest, Structural] using ih

theorem frontierFml_orgOK (O : Org) (V : View O) (t u : Tm) :
    (frontierFml O V t u).orgOK false false false = true := by
  unfold frontierFml
  induction frontierPairs O V with
  | nil => rfl
  | cons p l ih => simpa [pairTest, Fml.orgOK] using ih

theorem viewSem_iff_of_ref_eq (I : Input) (V : View I.org) (hV : allAlways V.es = true) {W W' : World}
    (h : W.ref = W'.ref) (x y : ℕ) : ViewSem I.org V W x y ↔ ViewSem I.org V W' x y := by
  have e (W : World) := frontierFml_correct I V hV W [] [x, y] (.v 0) (.v 1)
  exact (e W).symm.trans ((fsem_structural I h [] _ _ (by simp) (frontierFml_structural ..)).trans (e W'))

theorem fsem_mapOrg_frontierFml_iff (I I' : Input) (hn : I'.nDesc = I.nDesc) (V : View I.org)
    (hV : allAlways V.es = true) (g : ℕ → ℕ) (bs : ℕ → Prop) (hg : ConstituencyCorrespondence I.org I'.org g bs)
    (W : World) (hW : ∀ d b, W.ref d = some b → bs b) (t u : Tm) (env : List ℕ) :
    fsem I' W [] env ((frontierFml I.org V t u).mapOrg g) ↔ ViewSem I.org V W (t.eval env) (u.eval env) := by
  rw [← frontierFml_correct I V hV W [] env]
  exact fsem_org I I' hn g bs false false false hg (by simp) (by simp) (by simp) W hW [] env _
    (fun l hl => by simp at hl) (frontierFml_orgOK ..)

end Cascade.Ops.UngatedViews
