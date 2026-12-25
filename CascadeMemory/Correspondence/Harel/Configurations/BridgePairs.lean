import CascadeMemory.Correspondence.Harel.Configurations.UniformBridge

/-!
# The pairs with a uniform bridge, and one guard under which more pairs agree

Agreement under every guard holds for the pairs within `{B, C}` and within `{E, F, G}`.  Under the single guard `in(C)`,
which disables every transition from `B`, the source `B` agrees with every target.
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Harel.Configurations.GuardedMenus

open Configurations

theorem uniform_bridge_pairs :
    {p : Fin 8 × Fin 8 | ∀ (g : Fin 9) (c : Cfg), agrees p.1 p.2 (guardOf g) c} =
        ↑({3, 4} ×ˢ {3, 4} ∪ {5, 6, 7} ×ˢ {5, 6, 7} : Finset (Fin 8 × Fin 8)) ∧
      ({3, 4} ×ˢ {3, 4} ∪ {5, 6, 7} ×ˢ {5, 6, 7} : Finset (Fin 8 × Fin 8)).card = 13 := by
  refine ⟨?_, by decide⟩
  ext p
  rw [Set.mem_ofPred_eq, uniform_bridge_iff, basicSiblingsOrSelf, Finset.mem_coe]
  revert p
  decide +kernel

set_option maxRecDepth 100000 in
theorem disabling_guard_agrees :
    (∀ (t : Fin 8) (c : Cfg), agrees 3 t (some 4) c) ∧ ¬ basicSiblingsOrSelf 3 5 :=
  ⟨by decide +kernel, by unfold basicSiblingsOrSelf; decide⟩

end Cascade.Correspondence.Harel.Configurations.GuardedMenus
