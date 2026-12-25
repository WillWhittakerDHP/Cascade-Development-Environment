import CascadeMemory.Answer.Readings.UniformInvariance

/-!
# When the possible answers describe the whole family of fields

The fields of the multi-readings of a space are the hitting sets of possible answers (`multiField_attained_iff`).
They reduce to the one set of possible answers exactly when the space is invariant and every stratum member has a
meaning within its contract (`multiFields_eq_singleton_iff`); without the second condition the family is empty although
invariance holds.

On a stratum with one member whose meanings all satisfy the constraints, the possible answers determine the family
(`attained_iff_of_one_member`).  With two members they do not settle invariance, and so do not determine the family
(`possible_not_enough`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Readings.FieldsOfReadings
open Cascade.Answer.Readings.Space UniformInvariance

variable {X Sig A : Type}

theorem multiFields_eq_singleton_iff (S : Space X Sig A) :
    {F | ∃ G, MultiRelative S G ∧ multiField S G = F} = {{a | S.Possible a}} ↔
      S.Invariant ∧ ∀ x, S.base x → ∃ σ, S.within x σ := by
  constructor
  · intro h
    have key : ∀ G, MultiRelative S G → multiField S G = {a | S.Possible a} := fun G hG => h.subset ⟨G, hG, rfl⟩
    obtain ⟨G, hG, -⟩ := h.superset rfl
    exact ⟨invariant_iff_multi.2 fun G G' hG hG' => (key G hG).trans (key G' hG').symm,
      fun x hb => (hG x hb).1.imp (hG x hb).2⟩
  · rintro ⟨hi, hne⟩
    refine Set.eq_singleton_iff_unique_mem.2
      ⟨⟨fun x => {σ | S.within x σ}, fun x hb => ⟨hne x hb, fun _ h => h⟩, rfl⟩, ?_⟩
    rintro _ ⟨G, hG, rfl⟩
    exact multiField_eq_possible hi hG

theorem attained_iff_of_one_member (S : Space X Sig A) {x₀ : X} (hx : ∀ x, S.base x ↔ x = x₀)
    (hc : ∀ σ, S.within x₀ σ → S.cons x₀ σ) (F : Set A) :
    (∃ G, MultiRelative S G ∧ multiField S G = F) ↔ F ⊆ {a | S.Possible a} ∧ F.Nonempty := by
  rw [multiField_attained_iff]
  refine and_congr_right fun hF => ⟨fun h => ?_, fun ⟨a, ha⟩ x hb => ?_⟩
  · obtain ⟨σ, hw, h⟩ := h x₀ ((hx _).2 rfl)
    exact ⟨_, h (hc σ hw)⟩
  · obtain rfl := (hx x).1 hb
    obtain ⟨y, hy, σ, hw, -, he⟩ := hF ha
    obtain rfl := (hx y).1 hy
    exact ⟨σ, hw, fun _ => he ▸ ha⟩

theorem possible_not_enough :
    let S : Space Bool Bool Bool := ⟨fun _ => True, fun _ _ => True, fun _ _ => True, fun x _ => x⟩
    let T : Space Bool Bool Bool := ⟨fun _ => True, fun _ _ => True, fun _ _ => True, fun _ σ => σ⟩
    (∀ a, S.Possible a ∧ T.Possible a) ∧ S.Invariant ∧ ¬ T.Invariant := by
  simp [invariant_iff, Possible, Forced]

end Cascade.Answer.Readings.FieldsOfReadings
