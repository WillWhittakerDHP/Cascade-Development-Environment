import Cascade.Answer.Field

/-!
# When a listed attribution survives a new list

`reg` and `reg'` list bearers under names, and `b` is the bearer in each situation, which may be none or unlisted.  If
on a family the bearer is determined to be the one named `c`, it is determined to be the one that `c'` names in the new
list exactly when `c'` lists the same bearer (`attribution_survives_iff`).  So every listed attribution survives under
some new name iff there is a correspondence of names that keeps the bearers, which may merge names, that is, iff every
bearer listed before is still listed (`all_survive_iff`).

For exclusions the same holds over all bearer states (`exclusion_survives_iff`) but not on every family: where there is
no bearer, every name is excluded.
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.SurvivingAttributions
open Cascade.Answer.Field (Determined)

variable {M B C C' : Type} {reg : C → B} {reg' : C' → B}

theorem attribution_survives_iff {Γ : Set M} {b : M → Option B} {c : C} {c' : C'}
    (h : Determined Γ (fun m => b m = some (reg c)) True) :
    Determined Γ (fun m => b m = some (reg' c')) True ↔ reg' c' = reg c := by
  refine ⟨fun h' => ?_, fun e => by rwa [e]⟩
  obtain ⟨m, hm⟩ := h.1
  exact Option.some.inj ((of_eq_true (h'.2 m hm)).symm.trans (of_eq_true (h.2 m hm)))

theorem all_survive_iff :
    ((∀ c, ∃ c', ∃ Γ : Set (Option B), Determined Γ (· = some (reg c)) True ∧ Determined Γ (· = some (reg' c')) True) ↔
      ∃ j : C → C', ∀ c, reg' (j c) = reg c) ∧
    ((∃ j : C → C', ∀ c, reg' (j c) = reg c) ↔ Set.range reg ⊆ Set.range reg') := by
  refine ⟨⟨fun h => ?_, fun ⟨j, hj⟩ c => ⟨j c, {some (reg c)}, ?_⟩⟩, ?_⟩
  · choose j Γ h h' using h
    exact ⟨j, fun c => (attribution_survives_iff (b := id) (h c)).1 (h' c)⟩
  · simp [Determined, hj]
  · exact Set.range_subset_iff.trans Classical.skolem |>.symm

theorem exclusion_survives_iff {c : C} {c' : C'} :
    (∀ r : Option B, r ≠ some (reg c) → r ≠ some (reg' c')) ↔ reg' c' = reg c :=
  ⟨fun h => by_contra fun hne => h (some (reg' c')) (by simpa using hne) rfl, fun e _ h => by rwa [e]⟩

end Cascade.Reference.Identity.SurvivingAttributions
