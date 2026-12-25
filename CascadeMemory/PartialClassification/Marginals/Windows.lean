import CascadeMemory.Form.Splits.Hull.LocalHull
import CascadeMemory.PartialClassification.Marginals.NegativeWarrant

/-!
# When window projections carry the determined negatives

Windows are sets of coordinates, possibly overlapping.  With at least one window, whether an admitted
family determines the negative of `q` depends only on its window projections iff the negatives of `q`
are closed under gluing members that fit window by window, that is, iff they are their own local hull
(`windowAdequate_iff`).
`marginalAdequate_iff_mixClosed` treats the separate coordinates.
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

end Cascade.PartialClassification.NegativeWarrant
