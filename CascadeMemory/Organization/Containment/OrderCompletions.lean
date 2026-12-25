import CascadeMemory.Organization.Containment.Union

/-!
# Forced and possible inclusions in two completions of the order

A union inclusion of `L` in `R` is forced iff the down-set of `L` lies in that of `R`
(`forced_iff_lowerClosure`), and possible iff the join of `L` lies below the join of `R` in the
Dedekind–MacNeille completion (`possible_iff_dedekindCut`).
-/

set_option autoImplicit false

universe u

namespace Cascade.Organization.Containment

variable {G : Type u} [Preorder G]

theorem forced_iff_lowerClosure (L R : Set G) :
    (∀ (U : Type u) (F : G → Set U), Faithful F → unionF F L ⊆ unionF F R) ↔
      lowerClosure L ≤ lowerClosure R := by
  rw [forced_iff, lowerClosure_le]
  rfl

theorem possible_iff_dedekindCut (L R : Set G) :
    (∃ (U : Type u) (F : G → Set U), Faithful F ∧ unionF F L ⊆ unionF F R) ↔
      ⨆ g ∈ L, DedekindCut.principal g ≤ ⨆ r ∈ R, DedekindCut.principal r := by
  rw [possible_iff, iSup₂_le_iff]
  refine ⟨fun h g hg => ?_, fun h v hv g hg => ?_⟩
  · rw [DedekindCut.principal_le_iff, ← DedekindCut.lowerBounds_right]
    refine fun u hu => h (fun r hr => ?_) hg
    rw [← DedekindCut.upperBounds_left] at hu
    exact hu (DedekindCut.principal_le_iff.1 (le_iSup₂_of_le r hr le_rfl))
  · exact DedekindCut.principal_le_principal.1 ((h g hg).trans
      (iSup₂_le fun r hr => DedekindCut.principal_le_principal.2 (hv hr)))

end Cascade.Organization.Containment
