import CascadeMemory.Form.Glue.Windows.ExactRealization
import Mathlib.Order.FixedPoints
import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Local sets that do not restrict onto each other

`stable U e` is what is left of a family of local sets when readings without an extension to some larger window, or
with a restriction to a smaller one that is not a reading, are removed until nothing changes; some transfinite iterate
of the removal reaches it (`exists_gfpApprox_eq_stable`).  It has the same wholes as `e` (`whole_stable_iff`), and on a
directed family of windows it is compatible (`stable_compatible`).  On a nonempty directed cover it leaves, for every
family, only readings of wholes exactly when the cover is countably cofinal (`stable_exact_iff_cofinal`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.Stabilization

open Cascade.Answer JoinDependency Cofinality ExactRealization

variable {P ι : Type} {V : P → Type} (U : ι → Set P) (e : ∀ i, Set (∀ p : U i, V p))

/-- Taking images once: the readings of `e` that extend into `f` on every larger window and restrict
into `f` on every smaller one. -/
def images : (∀ i, Set (∀ p : U i, V p)) →o (∀ i, Set (∀ p : U i, V p)) where
  toFun f i := {z ∈ e i | ∀ j, (∀ h : U i ⊆ U j, z ∈ Field (f j) (resSub h)) ∧
    ∀ h : U j ⊆ U i, resSub h z ∈ f j}
  monotone' _ _ hf _ _ hz := ⟨hz.1, fun j => ⟨fun h => Set.image_mono (hf j) ((hz.2 j).1 h),
    fun h => hf j ((hz.2 j).2 h)⟩⟩

/-- The greatest fixed point of taking images. -/
def stable : ∀ i, Set (∀ p : U i, V p) := OrderHom.gfp (images U e)

theorem stable_le : stable U e ≤ e := (images U e).map_gfp.ge.trans fun _ _ hz => hz.1

theorem exists_gfpApprox_eq_stable : ∃ a, OrdinalApprox.gfpApprox (images U e) e a = stable U e :=
  have hle : images U e e ≤ e := fun _ _ hz => hz.1
  ⟨_, le_antisymm ((images U e).le_gfp (OrdinalApprox.gfpApprox_ord_mem_fixedPoint _ hle).ge)
    (OrdinalApprox.le_gfpApprox_of_mem_fixedPoints _ (images U e).map_gfp (stable_le U e) _)⟩

theorem stable_compatible (hd : Directed (· ⊆ ·) U) : PairwiseCompatible U (stable U e) := by
  refine (pairwise_iff_subCompatible hd _).2 fun i j h => Set.Subset.antisymm ?_ fun z hz =>
    (((images U e).map_gfp.ge i hz).2 j).1 h
  rintro _ ⟨y, hy, rfl⟩
  exact (((images U e).map_gfp.ge j hy).2 i).2 h

theorem stable_eq_self {e : ∀ i, Set (∀ p : U i, V p)} (hc : PairwiseCompatible U e) :
    stable U e = e :=
  (stable_le U e).antisymm <| (images U e).le_gfp fun i z hz => ⟨hz, fun j =>
    ⟨fun h => (subCompatible_of_pairwise hc i j h).ge hz,
      fun h => (subCompatible_of_pairwise hc j i h).le ⟨z, hz, rfl⟩⟩⟩

theorem whole_stable_iff (g : ∀ p, V p) :
    (∀ i, res (U i) g ∈ stable U e i) ↔ ∀ i, res (U i) g ∈ e i :=
  ⟨fun h i => stable_le U e i (h i), fun h i => (images U e).le_gfp (a := fun i => {res (U i) g})
    (by rintro i _ rfl; exact ⟨h i, fun j => ⟨fun _ => ⟨_, rfl, rfl⟩, fun _ => rfl⟩⟩) i rfl⟩

theorem stable_exact_iff_cofinal [Nonempty ι] (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i) :
    (∀ (V : P → Type) (e : ∀ i, Set (∀ p : U i, V p)) (i : ι),
      stable U e i = {z | ∃ g, (∀ j, res (U j) g ∈ e j) ∧ res (U i) g = z}) ↔
    CountablyCofinal U := by
  constructor
  · intro h
    refine (exact_iff_cofinal hd hv).1 fun V e _ hc i z hz => ?_
    rwa [← stable_eq_self U hc, h V e i] at hz
  · refine fun h V e i => Set.Subset.antisymm (fun z hz => ?_) ?_
    · obtain ⟨g, hg, hz⟩ := extend hd hv h (stable_compatible U e hd) i hz
      exact ⟨g, (whole_stable_iff U e g).1 hg, hz⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact (whole_stable_iff U e g).2 hg i

end Cascade.Form.Glue.Windows.Stabilization
