import Mathlib
import Cascade.Assembly
import Research.B026.Recon
import Research.B026.Factor
import Research.B026.AnswerPreservation
import Research.Organized.LocalHull
import Research.B002.CutAbstract
import Research.B047.DirectedFiniteLocal

/-!
# Bridges for the extraction/reconstruction account (B026 critic-1)

* `Research.B002.image_eq_join_iff`: B002's statement has a second proof as an instance of
  `Research.B026.Recon.recon_eq_iff` (the unnamed `example` in `Research/B026/Recon.lean`).
* `RR18.LocalHull.inter_hull_eq_R`: `Γ ∩ H u D = R Γ proj (E proj D)` (any carrier, any windows);
  `relLocal_iff_recovery`: window-local presentability of `C` on `Γ` is recovery of `C ∩ Γ`.
* `AnswerPreservation` is stated over `Recon.E/R` themselves (its own copies were merged into them).
* `Compact.glue_iff_jd_finite`: with finite value
  types, on all finite windows of an ARBITRARY type `Q` (no countability), every pairwise
  compatible family is realized in the full product by its canonical candidate
  (`Research.B047.DirectedFiniteLocal.realized_W_of_finite`, which needs only finite local sets),
  so gluing is the join dependency.  The extension step is
  `Research.B047.DirectedFiniteLocal.extend_of_finite` at the windows `W` (`W_directed`, `W_cover`,
  every local set finite because the windows and the value types are): the Tychonoff proof for
  finite value types that stood here as `extend_finite` was that theorem's special case and is
  no longer stated separately.
-/

set_option autoImplicit false

namespace RR18.LocalHull

variable {ι J : Type} {X : ι → Type}

/-- The local hull relative to a carrier is reconstruction after extraction. -/
theorem inter_hull_eq_R (u : J → Set ι) (Γ D : Set (∀ i, X i)) :
    Γ ∩ H u D = Research.B026.Recon.R Γ (fun j => Research.WindowGluing.res (V := X) (u j))
      (Research.B026.Recon.E (fun j => Research.WindowGluing.res (V := X) (u j)) D) := by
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

/-- Window-local presentability on `Γ` is recovery `R (E A) = A` of `A = C ∩ Γ` with carrier `Γ`. -/
theorem relLocal_iff_recovery (u : J → Set ι) (Γ C : Set (∀ i, X i)) :
    (∃ P : J → (∀ i, X i) → Prop, (∀ j, ReadsOnly (u j) (P j)) ∧ ∀ x ∈ Γ, x ∈ C ↔ ∀ j, P j x) ↔
      Research.B026.Recon.R Γ (fun j => Research.WindowGluing.res (V := X) (u j))
        (Research.B026.Recon.E (fun j => Research.WindowGluing.res (V := X) (u j)) (C ∩ Γ)) = C ∩ Γ := by
  rw [relLocal_iff, inter_hull_eq_R]

end RR18.LocalHull

namespace Research.B026.Critic

namespace Compact

open Research.WindowGluing Research.B026.Factor Research.B026.Factor.CountableChain

variable {Q : Type} {V : Q → Type}

/-- **Finite value types: gluing is the join dependency on all finite windows of any type.** -/
theorem glue_iff_jd_finite [∀ p, Finite (V p)] (S : Set (∀ p, V p)) :
    Glue S (W (Q := Q)) ↔ JD S W := by
  classical
  rw [glue_iff_jd_and_free W_cover]
  exact ⟨fun h => h.1, fun h => ⟨h, Research.B047.DirectedFiniteLocal.free_finite_W S⟩⟩

/-- Instance: Boolean values on the uncountable `ℝ` (contrast `Uncountable.real_univ_not_glue`). -/
theorem real_bool_univ_glue : Glue (V := fun _ : ℝ => Bool) Set.univ W :=
  (glue_iff_jd_finite Set.univ).2 fun g _ => ⟨g, trivial, fun _ _ => rfl⟩

end Compact

end Research.B026.Critic
