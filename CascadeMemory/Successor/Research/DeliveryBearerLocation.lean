import Research.DutyDivision

/-!
# Who owes delivery is visible to location (B056, critic-1, on axp6q42f §5)

axp6q42f §5 argues that moving "deliver at the furnace" from the thermostat to the connection
changes nothing that any result of §§1–5 or of je8trn4m can see beyond the window, and that "who
is in breach" is not represented.  Against the real `B055.DutyDivision` (card je8trn4m):

* `thermoOwes` : the thermostat (controller) bears `m → s` and `s → r`; the pump bears `r → d`.
* `same_conjunction` : its conjunction is exactly that of je8trn4m's channel assignment `chain`:
  the set of histories excluded by the organization is unchanged.
* Evidence `E = {1100, 1000}` (high water, no delivery; the call was sent and lost, or never sent).
  - `thermo_located` : under `thermoOwes`, `LocatedTo E` the controller alone.
  - `chain_not_located_single` : under `chain`, `E` is located to no single bearer.
So `LocatedTo` (je8trn4m) separates the two assignments, and not by a renaming of indices: one
locates the evidence to a single bearer, the other to none.
-/

set_option autoImplicit false

namespace CriticB056.DeliveryBearer

open B055.DutyDivision

/-- Thermostat owes delivery: controller bears `m → s` and `s → r`; pump bears `r → d`. -/
def thermoOwes : Two → Set Hist
  | .controller => imp .m .s ∩ imp .s .r
  | .pump => imp .r .d

theorem same_conjunction : (⋂ j, thermoOwes j) = ⋂ j, chain j := by
  ext x
  simp only [Set.mem_iInter]
  constructor
  · intro h j
    cases j
    · exact (h .controller).1
    · exact (h .controller).2
    · exact h .pump
  · intro h j
    cases j
    · exact ⟨h .controller, h .channel⟩
    · exact h .pump

/-- High water, no delivery: sent but not received, or not sent. -/
def E : Set Hist := {mk true true false false, mk true false false false}

theorem thermo_located : LocatedTo E thermoOwes {Two.controller} := by
  rintro v (rfl | rfl)
  · exact ⟨.controller, rfl, fun h => by simpa [imp] using h.2⟩
  · exact ⟨.controller, rfl, fun h => by simpa [imp] using h.1⟩

theorem chain_not_located_single (j : Three) : ¬ LocatedTo E chain {j} := by
  intro h
  cases j
  · obtain ⟨k, hk, hv⟩ := h (mk true true false false) (Or.inl rfl)
    rw [Set.mem_singleton_iff] at hk; subst hk
    exact hv (by simp [chain, imp])
  · obtain ⟨k, hk, hv⟩ := h (mk true false false false) (Or.inr rfl)
    rw [Set.mem_singleton_iff] at hk; subst hk
    exact hv (by simp [chain, imp])
  · obtain ⟨k, hk, hv⟩ := h (mk true true false false) (Or.inl rfl)
    rw [Set.mem_singleton_iff] at hk; subst hk
    exact hv (by simp [chain, imp])

end CriticB056.DeliveryBearer
