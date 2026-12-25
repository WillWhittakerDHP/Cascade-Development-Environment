import Cascade.Excursion
import Mathlib.Tactic.Common

/-!
# Sealed interiors and unions along an interface

If two relations meet only at vertices of `J`, the vertices of the first that are not in `J` are sealed off by `J` in
the union (`sealed_of_separated`).  Conversely, under a sealed interior the steps touching the interior and the steps
touching none of it meet only at the face (`separated_of_sealed`).
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.SealedUnions

variable {V : Type}

theorem sealed_of_separated {E₁ E₂ : V → V → Prop} {J : V → Prop}
    (hsep : ∀ v, (∃ w, E₁ v w ∨ E₁ w v) → (∃ w, E₂ v w ∨ E₂ w v) → J v) :
    Sealed (fun x y => E₁ x y ∨ E₂ x y) (fun v => (∃ w, E₁ v w ∨ E₁ w v) ∧ ¬ J v) J := by
  constructor
  · rintro x y (h | h) hx
    · by_cases hj : J y
      · exact Or.inr hj
      · exact Or.inl ⟨⟨x, Or.inr h⟩, hj⟩
    · exact absurd (hsep x hx.1 ⟨y, Or.inl h⟩) hx.2
  · rintro x y (h | h) hy
    · by_cases hj : J x
      · exact Or.inr hj
      · exact Or.inl ⟨⟨y, Or.inl h⟩, hj⟩
    · exact absurd (hsep y hy.1 ⟨x, Or.inr h⟩) hy.2

theorem separated_of_sealed {E : V → V → Prop} {In Face : V → Prop} (hs : Sealed E In Face) (v : V)
    (h1 : ∃ w, InStep E In v w ∨ InStep E In w v) (h2 : ∃ w, OutStep E In v w ∨ OutStep E In w v) :
    Face v := by
  have hv : ¬ In v := by
    obtain ⟨w, h | h⟩ := h2; exacts [h.2.1, h.2.2]
  obtain ⟨w, h | h⟩ := h1
  · rcases h.2 with h' | h'
    · exact absurd h' hv
    · exact (hs.bwd _ _ h.1 h').resolve_left hv
  · rcases h.2 with h' | h'
    · exact (hs.fwd _ _ h.1 h').resolve_left hv
    · exact absurd h' hv

end Cascade.Excursion.Hiding.SealedUnions
