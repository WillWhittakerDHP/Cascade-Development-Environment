import CascadeMemory.State.Operations.FormationQualificationSuccession

/-!
# A law and its evidence reading, compared through an observation

`readings_agree_iff` compares the next families themselves.  Through an observation `h` the two readings of `L` agree at
the next occasion, for every starting family inside `L`, exactly when each step from a state of `L` can be matched by a
step of the same state that stays in `L` and has the same reading (`observed_readings_agree_iff`); with `h = id` this is
invariance of `L`.  Readings that agree after one step can differ after two (`observed_agreement_not_two_steps`).
-/

set_option autoImplicit false

namespace Cascade.State.Operations

theorem observed_readings_agree_iff {X O : Type} (step : X → Set X) (L : Set X) (h : X → O) :
    (∀ Γ ⊆ L, h '' lawNext step L Γ = h '' evidenceNext step L Γ) ↔
      ∀ x ∈ L, ∀ y ∈ step x, ∃ z ∈ step x ∩ L, h z = h y := by
  constructor
  · intro H x hx y hy
    obtain ⟨z, ⟨⟨_, rfl, hz⟩, hL⟩, e⟩ :=
      (H {x} (Set.singleton_subset_iff.2 hx)).superset ⟨y, ⟨x, rfl, hy⟩, rfl⟩
    exact ⟨z, ⟨hz, hL⟩, e⟩
  · refine fun H Γ hΓ => (Set.image_mono Set.inter_subset_left).antisymm ?_
    rintro _ ⟨y, ⟨x, hx, hy⟩, rfl⟩
    obtain ⟨z, ⟨hz, hL⟩, e⟩ := H x (hΓ hx) y hy
    exact ⟨z, ⟨⟨x, hx, hz⟩, hL⟩, e⟩

theorem observed_agreement_not_two_steps : ∃ (step : Fin 3 → Set (Fin 3)) (L : Set (Fin 3)) (h : Fin 3 → Bool),
    (∀ Γ ⊆ L, h '' lawNext step L Γ = h '' evidenceNext step L Γ) ∧
      true ∈ h '' evidenceNext step L (evidenceNext step L L) ∧ ∀ Γ ⊆ L, lawNext step L Γ ⊆ L ∧
        true ∉ h '' lawNext step L (lawNext step L Γ) := by
  -- The steps are `0 → 0`, `0 → 1` and `1 → 2`, the law is `{0}`, and only `2` is read as true.
  refine ⟨fun x => {y | x = 0 ∧ y = 0 ∨ x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 2}, {0}, (· == 2),
    (observed_readings_agree_iff _ _ _).2 ?_, ⟨2, ⟨1, ⟨0, rfl, by simp⟩, by simp⟩, rfl⟩,
    fun Γ _ => ⟨fun _ h => h.2, ?_⟩⟩
  · rintro _ rfl y hy
    exact ⟨0, by simp, by rcases hy with h | h | h <;> simp_all⟩
  · rintro ⟨_, ⟨_, rfl⟩, h⟩
    simp at h

end Cascade.State.Operations
