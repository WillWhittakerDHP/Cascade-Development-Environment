import CascadeMemory.Sufficiency.Descent.ChangeDescent
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Lattice.Image

/-!
# Iterating a change on readings

One map on readings gives the reading after any number of changes, by iteration, exactly when the change descends on the
family of all situations reached from the given one (`iterate_descends_iff`); for a family that the change maps into
itself this is descent on the family (`iterate_descends_iff_of_mapsTo`).  In general descent on the given family alone
does not suffice, and closure under the change is not necessary (`descent_limits`).
-/

set_option autoImplicit false

namespace Cascade.Sufficiency.Descent
open Cascade.Observation

variable {M O : Type} {Γ : Set M} {T : M → M} {obs : M → O}

theorem iterate_descends_iff :
    (∃ g : O → O, ∀ n, ∀ m ∈ Γ, obs (T^[n] m) = g^[n] (obs m)) ↔ Resolves (⋃ n, T^[n] '' Γ) obs (obs ∘ T) := by
  rw [← change_descends_iff]
  refine exists_congr fun g => ⟨fun h x hx => ?_, fun h n m hm => ?_⟩
  · obtain ⟨n, m, hm, rfl⟩ := Set.mem_iUnion.1 hx
    rw [← Function.iterate_succ_apply' T, h _ m hm, h n m hm, Function.iterate_succ_apply']
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', h _ (Set.mem_iUnion.2 ⟨n, m, hm, rfl⟩), ih, Function.iterate_succ_apply']

theorem iterate_descends_iff_of_mapsTo (hT : Set.MapsTo T Γ Γ) :
    (∃ g : O → O, ∀ n, ∀ m ∈ Γ, obs (T^[n] m) = g^[n] (obs m)) ↔ Resolves Γ obs (obs ∘ T) := by
  rw [iterate_descends_iff, (Set.iUnion_subset fun n => (hT.iterate n).image_subset).antisymm
    (Set.subset_iUnion_of_subset 0 (Set.image_id Γ).ge)]

theorem descent_limits :
    (let T : Fin 3 → Fin 3 := ![1, 2, 2]; let obs : Fin 3 → Bool := ![false, false, true]
      Resolves {0} obs (obs ∘ T) ∧ ¬ ∃ g : Bool → Bool, ∀ n, ∀ m ∈ ({0} : Set (Fin 3)), obs (T^[n] m) = g^[n] (obs m)) ∧
      ¬ Set.MapsTo not {true} {true} ∧
        ∃ g : Unit → Unit, ∀ n, ∀ m ∈ ({true} : Set Bool), (fun _ => ()) (not^[n] m) = g^[n] () := by
  refine ⟨⟨fun m hm m' hm' _ => by rw [hm, hm'], fun ⟨g, h⟩ => ?_⟩, fun h => by simpa using h rfl, id, fun _ _ _ => rfl⟩
  have h1 : false = g false := h 1 0 rfl
  have h2 : true = g (g false) := h 2 0 rfl
  rw [← h1, ← h1] at h2
  cases h2

end Cascade.Sufficiency.Descent
