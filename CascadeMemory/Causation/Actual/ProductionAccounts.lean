import Mathlib.Order.Minimal

/-!
# When accounts of one outcome can disagree about production

Let an account name, at each setting, active components that would yield the outcome alone.  Two accounts that share an
outcome law can then name different producers at a setting exactly when the outcome holds there and already holds at
some smaller set of active components (`exists_productionAccounts_ne_iff`).
-/

set_option autoImplicit false

namespace Cascade.Causation.Actual

variable {ι : Type*}

/-- `P` names, at each set of active components, those that produced the outcome with law `f`: active components that
would yield it alone, and none when it does not occur. -/
def ProductionAccount (f : Set ι → Prop) (P : Set ι → Set ι) : Prop :=
  ∀ s, P s ⊆ s ∧ (f s → f (P s)) ∧ (¬ f s → P s = ∅)

theorem exists_productionAccounts_ne_iff {f : Set ι → Prop} {s : Set ι} :
    (∃ P P', ProductionAccount f P ∧ ProductionAccount f P' ∧ P s ≠ P' s) ↔ f s ∧ ¬ Minimal f s := by
  classical
  constructor
  · rintro ⟨P, P', h, h', hne⟩
    have hs : f s := by_contra fun hs => hne (((h s).2.2 hs).trans ((h' s).2.2 hs).symm)
    have key {Q} (hQ : ProductionAccount f Q) (hm : Minimal f s) : Q s = s :=
      (hQ s).1.antisymm (hm.2 ((hQ s).2.1 hs) (hQ s).1)
    exact ⟨hs, fun hm => hne ((key h hm).trans (key h' hm).symm)⟩
  · rintro ⟨hs, hm⟩
    obtain ⟨t, hts, ht⟩ := (not_minimal_iff_exists_lt hs).1 hm
    refine ⟨fun u => if f u then u else ∅, fun u => if u = s then t else if f u then u else ∅,
      fun u => ?_, fun u => ?_, ?_⟩
    · by_cases hu : f u <;> simp [hu]
    · by_cases h : u = s
      · subst h; simp [hs, ht, hts.le]
      · by_cases hu : f u <;> simp [h, hu]
    · simpa [hs] using hts.ne'

end Cascade.Causation.Actual
