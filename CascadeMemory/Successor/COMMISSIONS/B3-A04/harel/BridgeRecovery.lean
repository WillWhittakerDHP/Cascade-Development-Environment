import COMMISSIONS.«B3-A04».harel.Generic

/-! Which source-target pairs admit the uniform guarded bridge on Y19?
The original theorem suffices for distinct siblings. Self-transitions on basic
states also commute. The absent-guard experiment rules out every other pair. -/

namespace Cascade.B3A04.Recovery

open Cascade.B3A04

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

end Cascade.B3A04.Recovery
