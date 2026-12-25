import CascadeMemory.Organization.ProductMeaning.NestedClassification
import CascadeMemory.Organization.ProductMeaning.OptionalComponents

/-!
# Encoding optional components in Harel's product: a vent instance

Root aspect node `0` with two slots, each a class node: slot `1` (water heater) with leaves `3`
(water heaters: `10`) and `4` ("no water heater" marker `90`); slot `2` (furnace) with leaves `5`
(furnaces: `20`) and `6` ("no furnace" marker `91`).

The root means all four combinations, the all-absent tuple `(90, 91)` included (`ventOpt_root_computed`; see
`OptionalComponents.enc_allAbsent`).  One marker shared by both slots is not well formed
(`ventOptShared_not_wellFormed`).  The markers are constituents of the configuration
(`OptionalLimits.marker_constituents`).
-/

namespace Cascade.Organization.ProductMeaning.Examples.VentOptional
open Cascade Cascade.FinHigraph NestedClassification NestedClassification.NSpec

def slotKind (i : ℕ) : Kind := if i = 0 then .asp else if i ≤ 2 then .cls else .leaf

def slotParent (j : ℕ) : ℕ := if j ≤ 2 then 0 else if j ≤ 4 then 1 else 2

/-- Distinct absent markers per slot. -/
def ventOpt : NSpec where
  m := 7
  kind := slotKind
  parent := slotParent
  test l b := (l == 3 && b == 10) || (l == 4 && b == 90) || (l == 5 && b == 20) || (l == 6 && b == 91)
  bs := [10, 20, 90, 91]

theorem ventOpt_wellFormed : ventOpt.org.wellFormed = «true» := by decide

theorem ventOpt_root_computed :
    ordMeaning ventOpt.H ventOpt.μF ⟨0, by decide⟩ =
      [.tup [.atom 10, .atom 20], .tup [.atom 90, .atom 20], .tup [.atom 10, .atom 91],
        .tup [.atom 90, .atom 91]] := by decide

/-- One shared "absent" token for both slots. -/
def ventOptShared : NSpec := { ventOpt with
  test := fun l b => (l == 3 && b == 10) || (l == 4 && b == 90) || (l == 5 && b == 20) || (l == 6 && b == 90)
  bs := [10, 20, 90] }

theorem ventOptShared_not_wellFormed :
    ventOptShared.org.wellFormed = false ∧ ¬ ventOptShared.NoShare := by
  refine ⟨by decide, fun h => ?_⟩
  have := ventOptShared.wellFormed_iff.2 ⟨by decide, h⟩
  revert this; decide

/-- The "absent" leaves with no placed marker. -/
def ventOptBare : NSpec := { ventOpt with
  test := fun l b => (l == 3 && b == 10) || (l == 5 && b == 20)
  bs := [10, 20] }

theorem ventOptBare_root_computed :
    ordMeaning ventOptBare.H ventOptBare.μF ⟨0, by decide⟩ = [.tup [.atom 10, .atom 20]] := by
  decide

/-- No furnace is listed, so the furnace slot holds only its marker. -/
def ventOptNoF : NSpec := { ventOpt with bs := [10, 90, 91] }

theorem ventOptNoF_root_computed :
    ordMeaning ventOptNoF.H ventOptNoF.μF ⟨0, by decide⟩ =
      [.tup [.atom 10, .atom 91], .tup [.atom 90, .atom 91]] := by decide

/-! ### Optional components without markers -/

/-- The water heater alone and both appliances are optional configurations; the empty vent is not. -/
example : OptionalComponents.Opt [fun v : ℕ => v = 10, fun v => v = 20] [some 10, none] ∧
    OptionalComponents.Opt [fun v : ℕ => v = 10, fun v => v = 20] [some 10, some 20] ∧
    ¬ OptionalComponents.Opt [fun v : ℕ => v = 10, fun v => v = 20] [none, none] := by
  refine ⟨⟨.cons (fun w e => by cases e; rfl) (.cons (fun _ e => by cases e) .nil), 10, by simp⟩,
    ⟨.cons (fun w e => by cases e; rfl) (.cons (fun w e => by cases e; rfl) .nil), 10, by simp⟩, ?_⟩
  rintro ⟨-, w, hw⟩; simp at hw

/-- With no furnace at all there is an optional configuration, and Harel's product is empty. -/
example : (∃ os, OptionalComponents.Opt [fun v : ℕ => v = 10, fun _ => False] os) ∧
    ¬ ∃ vs, OptionalComponents.HProd [fun v : ℕ => v = 10, fun _ => False] vs := by
  refine ⟨(OptionalComponents.opt_nonempty_iff _).2 ⟨_, List.mem_cons_self, 10, rfl⟩, fun h => ?_⟩
  obtain ⟨w, hw⟩ := (OptionalComponents.hprod_nonempty_iff _).1 h (fun _ => False) (by simp)
  exact hw

end Cascade.Organization.ProductMeaning.Examples.VentOptional
