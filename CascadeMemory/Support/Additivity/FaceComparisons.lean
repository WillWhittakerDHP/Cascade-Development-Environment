import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Support.Additivity.ClassesOfGrounds

/-!
# The faces of a warrant as a menu of comparisons

A monotone warrant on two classes of grounds is an upper set of pairs, and its two faces are the comparisons at the
pairs in which one class is complete.  So it is determined by its faces iff its minimal members and maximal non-members
all have a complete class.
-/

set_option autoImplicit false

namespace Cascade.Support.Additivity

open Finset Family.UpperSets.Boundary

variable {R P : Type*} [Fintype R] [Fintype P] {f : Finset R → Finset P → Prop}

theorem determinedByFaces_iff_determines :
    DeterminedByFaces f ↔ Determines {x | x.1 = univ ∨ x.2 = univ} {x : Finset R × Finset P | f x.1 x.2} := by
  constructor
  · intro h V hV hag
    have hag (x : Finset R × Finset P) (hx : x.1 = univ ∨ x.2 = univ) : x ∈ V ↔ f x.1 x.2 := by
      simpa [hx] using Set.ext_iff.1 hag x
    ext ⟨r, p⟩
    exact h (fun r p => (r, p) ∈ V) (fun _ _ _ _ hr hp => hV (Prod.mk_le_mk.2 ⟨hr, hp⟩))
      ⟨fun r => hag (r, univ) (.inr rfl), fun p => hag (univ, p) (.inl rfl)⟩ r p
  · intro h f' hf' hs r p
    refine Set.ext_iff.1 (h {x | f' x.1 x.2} (fun _ _ hle => hf' hle.1 hle.2) ?_) (r, p)
    ext ⟨r, p⟩
    refine and_congr_left ?_
    rintro (rfl | rfl)
    exacts [hs.2 p, hs.1 r]

theorem determinedByFaces_iff_boundary_subset (hf : Mono2 f) :
    DeterminedByFaces f ↔
      boundary {x : Finset R × Finset P | f x.1 x.2} ⊆ {x | x.1 = univ ∨ x.2 = univ} :=
  determinedByFaces_iff_determines.trans (determines_iff fun _ _ hle => hf hle.1 hle.2)

end Cascade.Support.Additivity
