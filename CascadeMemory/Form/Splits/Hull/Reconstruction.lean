import Mathlib
import Cascade.Assembly
import CascadeMemory.Agreement.Rejoining.Reconstruction
import CascadeMemory.Agreement.Rejoining.RealizationCriteria
import CascadeMemory.Form.Splits.Hull.LocalHull

/-!
# Local hulls and join dependencies as extraction and reconstruction

* `Cascade.Form.Splits.LocalHull.inter_hull_eq_R`: `Γ ∩ H u D = R Γ proj (E proj D)` (any carrier, any windows);
  `relLocal_iff_recovery`: window-local presentability of `C` on `Γ` is recovery of `C ∩ Γ`.
* `Compact.glue_iff_jd_finite`: with finite value types, on all finite windows of an arbitrary type `Q` (no
  countability), every pairwise compatible family is realized in the full product
  (`Cascade.Agreement.Rejoining.Factorization.free_of_finite_windows_values`), so gluing is the join dependency.
  With values in `ℕ` this fails on every uncountable type
  (`Cascade.Agreement.Rejoining.Factorization.glue_univ_iff_countable_infinite`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.LocalHull

variable {ι J : Type} {X : ι → Type}

theorem inter_hull_eq_R (u : J → Set ι) (Γ D : Set (∀ i, X i)) :
    Γ ∩ H u D = Agreement.Rejoining.Reconstruction.R Γ (fun j => Glue.Windows.JoinDependency.res (V := X) (u j))
      (Agreement.Rejoining.Reconstruction.E (fun j => Glue.Windows.JoinDependency.res (V := X) (u j)) D) := by
  ext x
  constructor
  · rintro ⟨hΓ, h⟩
    refine ⟨hΓ, fun j => ?_⟩
    obtain ⟨d, hd, hxd⟩ := h j
    exact ⟨d, hd, ((proj_eq_iff _ _ _).2 hxd).symm⟩
  · rintro ⟨hΓ, h⟩
    refine ⟨hΓ, fun j => ?_⟩
    obtain ⟨d, hd, e⟩ := h j
    exact ⟨d, hd, (proj_eq_iff _ _ _).1 e.symm⟩

theorem relLocal_iff_recovery (u : J → Set ι) (Γ C : Set (∀ i, X i)) :
    (∃ P : J → (∀ i, X i) → Prop, (∀ j, ReadsOnly (u j) (P j)) ∧ ∀ x ∈ Γ, x ∈ C ↔ ∀ j, P j x) ↔
      Agreement.Rejoining.Reconstruction.R Γ (fun j => Glue.Windows.JoinDependency.res (V := X) (u j))
        (Agreement.Rejoining.Reconstruction.E (fun j => Glue.Windows.JoinDependency.res (V := X) (u j))
          (C ∩ Γ)) = C ∩ Γ := by
  rw [relLocal_iff, inter_hull_eq_R]

end Cascade.Form.Splits.LocalHull

namespace Cascade.Form.Splits.Reconstruction.Compact

open Glue.Windows.JoinDependency Agreement.Rejoining.Factorization

variable {Q : Type} {V : Q → Type}

theorem glue_iff_jd_finite [∀ p, Finite (V p)] (S : Set (∀ p, V p)) :
    Glue S (W (Q := Q)) ↔ JD S W := by
  classical
  rw [glue_iff_jd_and_free W_cover]
  exact ⟨fun h => h.1, fun h => ⟨h, free_of_finite_windows_values
    Glue.Windows.FiniteLocalSets.W_directed W_cover S⟩⟩

theorem real_bool_univ_glue : Glue (V := fun _ : ℝ => Bool) Set.univ W :=
  (glue_iff_jd_finite Set.univ).2 fun g _ => ⟨g, trivial, fun _ _ => rfl⟩

end Cascade.Form.Splits.Reconstruction.Compact
