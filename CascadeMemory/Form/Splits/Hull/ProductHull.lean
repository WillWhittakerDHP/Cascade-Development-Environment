import CascadeMemory.Form.Splits.Closure.Basic

/-!
# The product hull test for relative splitting

The product hull of a set of configurations along a block map is its local hull (`LocalHull.H`) with the fibres of the
map as windows.  It is the least splitting superset (`splits_hull`, `hull_min`), and it gives the test
`relSplits_iff_hull`: `C` splits along `blk` relative to `Γ` iff the hull of `C ∩ Γ` adds no admitted configuration
outside `C`.
-/

open Cascade.Form.Splits (RelSplits Splits)

namespace Cascade.Form.Splits.ProductHull

section Hull
variable {ι : Type} {X : ι → Type} {κ : Type}

/-- The product hull of `D` along `blk`: configurations whose every block agrees with some member. -/
def hull (blk : ι → κ) (D : Set (∀ i, X i)) : Set (∀ i, X i) := LocalHull.H (fun k => {i | blk i = k}) D

theorem sub_hull (blk : ι → κ) (D : Set (∀ i, X i)) : D ⊆ hull blk D := LocalHull.subset_hull _ D

theorem splits_hull (blk : ι → κ) (D : Set (∀ i, X i)) : Splits blk (hull blk D) :=
  (splits_iff_conj blk _).2 (LocalHull.hull_localConj _ D)

theorem hull_min (blk : ι → κ) {D E : Set (∀ i, X i)} (hE : Splits blk E) (hDE : D ⊆ E) :
    hull blk D ⊆ E :=
  LocalHull.hull_least _ D E ((splits_iff_conj blk E).1 hE) hDE

theorem relSplits_iff_hull (blk : ι → κ) (Γ C : Set (∀ i, X i)) :
    RelSplits blk Γ C ↔ ∀ x ∈ Γ, x ∈ hull blk (C ∩ Γ) → x ∈ C :=
  (LocalHull.relLocal_iff (fun k => {i | blk i = k}) Γ C).trans
    ⟨fun h _ hx hh => (h.subset ⟨hx, hh⟩).1, fun h => Set.Subset.antisymm
      (fun x hx => ⟨h x hx.1 hx.2, hx.1⟩) fun _ hx => ⟨hx.2, sub_hull blk _ hx⟩⟩

end Hull

end Cascade.Form.Splits.ProductHull
