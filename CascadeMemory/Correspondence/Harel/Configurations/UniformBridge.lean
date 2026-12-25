import CascadeMemory.Correspondence.Harel.Configurations.GenericStep

/-!
# Which transitions admit the uniform bridge

`opT_fire` covers the transitions between distinct sibling basic states of `Y19`.  Self-transitions on basic states
also commute with the value-level step, and already the unguarded transition rules out every other pair
(`uniform_bridge_iff`).
-/

namespace Cascade.Correspondence.Harel.Configurations.GuardedMenus

open Configurations

def agrees (s t : Fin 8) (g : Option (Fin 8)) (c : Cfg) : Prop :=
  ∃ c' : Cfg, Trans.fire ⟨s, t, g⟩ (ι c) = (ι c', (opT ⟨s, t, g⟩ (enc c)).2) ∧
    (opT ⟨s, t, g⟩ (enc c)).1 = enc c'

instance (s t : Fin 8) (g : Option (Fin 8)) (c : Cfg) : Decidable (agrees s t g c) := by
  unfold agrees
  infer_instance

def basicSiblingsOrSelf (s t : Fin 8) : Prop :=
  sibling s t = true ∨ (s = t ∧ 3 ≤ s.val)

set_option maxRecDepth 100000 in
theorem unguarded_forces_region : ∀ s t : Fin 8, (∀ c : Cfg, agrees s t none c) →
    (sibling s t = true ∨ (s = t ∧ 3 ≤ s.val)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem basic_self_agrees : ∀ s : Fin 8, 3 ≤ s.val → ∀ g : Fin 9, ∀ c : Cfg,
    agrees s s (guardOf g) c := by decide +kernel

theorem uniform_bridge_iff (s t : Fin 8) :
    (∀ g : Fin 9, ∀ c : Cfg, agrees s t (guardOf g) c) ↔ basicSiblingsOrSelf s t := by
  constructor
  · intro h
    exact unguarded_forces_region s t (h 8)
  · rintro (hs | ⟨rfl, hs⟩)
    · exact fun g => opT_fire s t g hs
    · exact basic_self_agrees s hs

end Cascade.Correspondence.Harel.Configurations.GuardedMenus
