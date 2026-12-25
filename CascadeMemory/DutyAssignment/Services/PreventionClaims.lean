import CascadeMemory.DutyAssignment.Services.FiniteSeparations

/-!
# But-for contribution and the evidence for it

At an admitted `x` that meets the criterion, `i` can matter at its value iff the evidence of that value alone leaves
it possible that `i` is but-for (`canMatterAt_iff_possible`).  In the under-capacity model the running pump is but-for
for a dry basement exactly at the admitted dry nights with demand (`running_pivotal_iff`).  A law that fixes the
demand low leaves the but-for verdict on the specified rate as it is at a night of low demand, and makes `CanMatterAt`
false there (`demand_law_seen_by_canMatterAt`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Contribution

open Form.Splits.LocalHull Answer

variable {ι : Type} {X : ι → Type} {Γ C : Set (∀ i, X i)} {i : ι}

theorem canMatterAt_iff_possible (x : ∀ i, X i) :
    CanMatterAt Γ C i x ↔ x ∈ Γ ∧ x ∈ C ∧ True ∈ Field {w ∈ Γ | w i = x i} (Pivotal Γ C i) := by
  simp only [CanMatterAt, Field.mem_iff, eq_iff_iff, iff_true, Set.mem_setOf_eq]
  exact and_congr_right' (and_congr_right' (exists_congr fun w =>
    ⟨fun h => ⟨⟨h.2.1, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩))

end Cascade.DutyAssignment.Contribution

namespace Cascade.DutyAssignment.Services.PumpDuties.UnderCapacity

open DutyAssignment.Contribution

theorem running_pivotal_iff {x : Cfg} (hx : x ∈ Γ) : Pivotal Γ dry 2 x ↔ x ∈ dry ∧ x 0 ≠ 0 := by
  constructor
  · rintro ⟨-, hd, x', -, ho, hn⟩
    exact ⟨hd, fun h => hn (by simp [dry, demand, ← ho 0 (by decide), h])⟩
  · rintro ⟨hd, h⟩
    refine ⟨hx, hd, Function.update x 2 0, ⟨hx.1, Or.inl rfl⟩, fun j hj => (Function.update_of_ne hj _ _).symm, ?_⟩
    simpa [dry, demand, pumped, Fin.pos_iff_ne_zero] using h

theorem demand_law_seen_by_canMatterAt :
    let x : Cfg := ![1, 2, 1]
    (Pivotal Γ dry 1 x ↔ Pivotal ΓLow dry 1 x) ∧ CanMatterAt Γ dry 1 x ∧ ¬ CanMatterAt ΓLow dry 1 x := by
  refine ⟨Contribution.pivotal_congr fun x' ho => ⟨fun h => ⟨h, (ho 0 (by decide)).symm⟩, fun h => h.1⟩, ?_,
    fun h => rate_not_equipped_low (canMatter_imp_equipped h)⟩
  refine ⟨by show (_ ∨ _) ∧ (_ ∨ _); decide, by show demand _ ≤ pumped _; decide, wSpec, rfl, ?_⟩
  exact ⟨by show (_ ∨ _) ∧ (_ ∨ _); decide, by show demand wSpec ≤ pumped wSpec; decide, wShort,
    by show (_ ∨ _) ∧ (_ ∨ _); decide, by intro j; revert j; decide,
    by show ¬ demand wShort ≤ pumped wShort; decide⟩

end Cascade.DutyAssignment.Services.PumpDuties.UnderCapacity
