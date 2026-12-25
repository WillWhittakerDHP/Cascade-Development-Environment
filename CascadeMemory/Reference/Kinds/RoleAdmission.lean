import CascadeMemory.Reference.Kinds.ReadingFrames

/-!
# Roles that exclude their own failures

Admitting only the cases in which a role `ρ` is held makes all evidence of failure inconsistent exactly when
holding the role implies success on the family (`failure_inconsistent_iff`).  Otherwise some evidence determines
failure among the holders (`failure_askable_iff`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Kinds.ReadingFrames

open Cascade.Answer Cascade.Family

variable {M : Type} (Γ : Set M) (ρ : M → Prop) (κ : M → Bool)

theorem failure_askable_iff :
    (∃ E, Field.Determined (restrict (restrict Γ ρ) E) κ false) ↔ ∃ m ∈ Γ, ρ m ∧ κ m = false :=
  ⟨fun ⟨_, ⟨m, hm⟩, h⟩ => ⟨m, hm.1.1, hm.1.2, h m hm⟩,
    fun ⟨m, hm, hr, hk⟩ => ⟨fun x => κ x = false, ⟨m, ⟨hm, hr⟩, hk⟩, fun _ h => h.2⟩⟩

theorem failure_inconsistent_iff :
    (∀ E : M → Prop, (∀ m ∈ Γ, E m → κ m = false) → restrict (restrict Γ ρ) E = ∅) ↔
      ∀ m ∈ Γ, ρ m → κ m = true := by
  refine ⟨fun h m hm hr => ?_, fun h E hE => Set.eq_empty_of_forall_notMem fun m hm => ?_⟩
  · by_contra hk
    have he := h (fun x => κ x = false) fun _ _ => id
    exact (he ▸ (⟨⟨hm, hr⟩, by simpa using hk⟩ : m ∈ restrict (restrict Γ ρ) fun x => κ x = false) :
      m ∈ (∅ : Set M))
  · exact absurd (h m hm.1.1 hm.1.2) (by simp [hE m hm.1.1 hm.2])

end Cascade.Reference.Kinds.ReadingFrames
