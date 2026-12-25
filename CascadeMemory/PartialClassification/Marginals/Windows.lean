import CascadeMemory.Form.Splits.Hull.LocalHull
import CascadeMemory.PartialClassification.Marginals.Basic

/-!
# When window projections carry the determined negatives

Windows are sets of coordinates, possibly overlapping.  With at least one window, whether an admitted
family determines the negative of `q` depends only on its window projections iff the negatives of `q`
are closed under gluing members that fit window by window, that is, iff they are their own local hull
(`windowAdequate_iff`).
`marginalAdequate_iff_mixClosed` treats the separate coordinates: for the windows `{i}` the local hull is the product
hull (`prodHull_eq_hull`), and for finitely many coordinates, at least one, the sets closed under mixing are the sets
equal to it (`mixClosed_iff_hull_eq`).
-/

set_option autoImplicit false

namespace Cascade.PartialClassification.NegativeWarrant

open Answer.Polar.Statuses (Excluded)
open Form.Splits.LocalHull Form.Glue.Windows.JoinDependency

theorem windowAdequate_iff {ι J : Type} [Nonempty J] {X : ι → Type} (u : J → Set ι)
    (q : (∀ i, X i) → Prop) :
    (∀ Γ Γ' : Set (∀ i, X i), (∀ j, res (u j) '' Γ = res (u j) '' Γ') → (Excluded Γ q ↔ Excluded Γ' q)) ↔
      H u {x | ¬ q x} = {x | ¬ q x} := by
  refine ⟨fun h => Set.Subset.antisymm (fun z hz => ?_) (subset_hull _ _), fun h => ?_⟩
  · obtain ⟨d, hd, -⟩ := hz (Classical.arbitrary J)
    exact ((h _ _ fun j => (proj_hull u {x | ¬ q x} j).symm).1 ⟨⟨d, hd⟩, fun _ hx => hx⟩).2 z hz
  · have key {Γ Γ' : Set (∀ i, X i)} (e : ∀ j, res (u j) '' Γ = res (u j) '' Γ') (hΓ : Excluded Γ q) :
        Excluded Γ' q := by
      refine ⟨?_, fun x hx => (h ▸ fun j => ?_ : x ∈ {x | ¬ q x})⟩
      · exact Set.image_nonempty.1 (e (Classical.arbitrary J) ▸ hΓ.1.image _)
      · obtain ⟨d, hd, hxd⟩ := hull_greatest u Γ Γ' (fun j => (e j).ge) hx j
        exact ⟨d, hΓ.2 d hd, hxd⟩
    exact fun Γ Γ' e => ⟨key e, key fun j => (e j).symm⟩

open Marginals in
theorem prodHull_eq_hull {ι α : Type} (Γ : Set (ι → α)) :
    prodHull Γ = H (X := fun _ => α) (fun i : ι => {i}) Γ := by
  ext x
  refine forall_congr' fun i => ⟨fun ⟨d, hd, e⟩ => ⟨d, hd, fun j hj => ?_⟩, fun ⟨d, hd, e⟩ => ⟨d, hd, (e i rfl).symm⟩⟩
  obtain rfl := hj; exact e.symm

open Marginals in
theorem mixClosed_iff_hull_eq {ι α : Type} [Finite ι] [Nonempty ι] (S : Set (ι → α)) :
    MixClosed S ↔ H (X := fun _ => α) (fun i : ι => {i}) S = S := by
  classical
  have := Fintype.ofFinite ι
  rw [← prodHull_eq_hull]
  constructor
  · intro h
    refine Set.Subset.antisymm (fun x hx => ?_) (subset_prodHull S)
    exact h.prodHull_subset (nonempty_of_prodHull_nonempty ⟨x, hx⟩) hx
  · intro h; rw [← h, prodHull_eq_pi]; exact mixClosed_pi _

end Cascade.PartialClassification.NegativeWarrant
