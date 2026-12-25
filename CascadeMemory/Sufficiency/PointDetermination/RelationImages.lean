import Mathlib.Basic.Rel
import Mathlib.Tactic.TFAE

/-!
# When the image under one relation determines the image under another

`A` relates each situation to the values it may show and `R` to the values asked for.  On the subfamilies of `D` the
image under `A` determines the image under `R` exactly when each value `v` that `R` gives `m ∈ D` is guaranteed by a
value `a` that `A` gives `m`: every situation of `D` that can show `a` has `v` (`image_determines_tfae`).  The
determination is then monotone, and one relation from the values shown to the values asked for computes it.

When `A` is a function this is constancy on its fibres (`ext_descent_iff`, `ext_mono_iff`, `ext_factor_iff`).
-/

set_option autoImplicit false

namespace Cascade.Sufficiency.PointDetermination

variable {M W V : Type*}

theorem image_determines_tfae (D : Set M) (A : SetRel M W) (R : SetRel M V) : List.TFAE [
    ∀ Γ ⊆ D, ∀ Γ' ⊆ D, A.image Γ = A.image Γ' → R.image Γ = R.image Γ',
    ∀ Γ ⊆ D, ∀ Γ' ⊆ D, A.image Γ ⊆ A.image Γ' → R.image Γ ⊆ R.image Γ',
    ∀ m ∈ D, ∀ v, (m, v) ∈ R → ∃ a, (m, a) ∈ A ∧ ∀ m' ∈ D, (m', a) ∈ A → (m', v) ∈ R,
    ∃ T : SetRel W V, ∀ Γ ⊆ D, R.image Γ = T.image (A.image Γ),
    ∃ Φ : Set W → Set V, ∀ Γ ⊆ D, R.image Γ = Φ (A.image Γ)] := by
  tfae_have 1 → 2 := fun h Γ hΓ Γ' hΓ' e => by
    have := h (Γ ∪ Γ') (Set.union_subset hΓ hΓ') Γ' hΓ' (by rw [SetRel.image_union, Set.union_eq_right.2 e])
    rw [← this, SetRel.image_union]
    exact Set.subset_union_left
  tfae_have 2 → 3 := fun h m hm v hv => by
    by_contra! hno
    -- the situations of `D` without `v` already show everything that `m` can show
    obtain ⟨m', hm', hv'⟩ := h {m} (Set.singleton_subset_iff.2 hm) {m' ∈ D | (m', v) ∉ R} (Set.sep_subset _ _)
      (by
        rintro a ⟨_, rfl, ha⟩
        obtain ⟨m', hm', ha', hn⟩ := hno a ha
        exact ⟨m', ⟨hm', hn⟩, ha'⟩) ⟨m, rfl, hv⟩
    exact hm'.2 hv'
  tfae_have 3 → 4 := fun h => ⟨{p | ∀ m' ∈ D, (m', p.1) ∈ A → (m', p.2) ∈ R}, fun Γ hΓ => by
    ext v
    constructor
    · rintro ⟨m, hm, hv⟩
      obtain ⟨a, ha, h'⟩ := h m (hΓ hm) v hv
      exact ⟨a, ⟨m, hm, ha⟩, h'⟩
    · rintro ⟨a, ⟨m, hm, ha⟩, h'⟩
      exact ⟨m, hm, h' m (hΓ hm) ha⟩⟩
  tfae_have 4 → 5 := fun ⟨T, h⟩ => ⟨T.image, h⟩
  tfae_have 5 → 1 := fun ⟨Φ, h⟩ Γ hΓ Γ' hΓ' e => by rw [h Γ hΓ, h Γ' hΓ', e]
  tfae_finish

end Cascade.Sufficiency.PointDetermination
