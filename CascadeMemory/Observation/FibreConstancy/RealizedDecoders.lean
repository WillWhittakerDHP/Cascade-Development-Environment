import Cascade.Observation

/-!
# The decoder on realized outcomes

A resolved question has exactly one decoder on the outcomes realized in the family, with no assumption on the answers.
Extending it to all outcomes is `resolves_iff_factor`, which needs a nonempty answer type
(`PointDetermination.Correspondences.resolves_without_decoder`).
-/

set_option autoImplicit false

namespace Cascade.Observation

theorem resolves_iff_existsUnique_decoder {M O A : Type} {Γ : Set M} {obs : M → O} {q : M → A} :
    Resolves Γ obs q ↔ ∃! D : obs '' Γ → A, ∀ m (hm : m ∈ Γ), q m = D ⟨obs m, m, hm, rfl⟩ := by
  refine ⟨fun h => ⟨fun o => q o.2.choose, fun m hm => ?_, fun D hD => funext ?_⟩, ?_⟩
  · have hc := Exists.choose_spec (⟨m, hm, rfl⟩ : obs m ∈ obs '' Γ)
    exact h m hm _ hc.1 hc.2.symm
  · rintro ⟨_, m, hm, rfl⟩
    have hc := Exists.choose_spec (⟨m, hm, rfl⟩ : obs m ∈ obs '' Γ)
    exact (hD m hm).symm.trans (h m hm _ hc.1 hc.2.symm)
  · rintro ⟨D, hD, -⟩ m hm m' hm' e
    rw [hD m hm, hD m' hm']
    exact congrArg D (Subtype.ext e)

end Cascade.Observation
