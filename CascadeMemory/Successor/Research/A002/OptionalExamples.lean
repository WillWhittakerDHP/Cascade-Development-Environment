import Research.A002.NestedProduct
import Research.A002.OptionalProduct

/-!
# A002 — encoding optional components in Harel's product: a vent instance

Root aspect node `0` with two slots, each a class node: slot `1` (water heater) with leaves `3`
(water heaters: `10`) and `4` ("no water heater" marker `90`); slot `2` (furnace) with leaves `5`
(furnaces: `20`) and `6` ("no furnace" marker `91`).
-/

namespace A002.Optional.Examples
open Cascade Cascade.FinHigraph A002.Nested A002.Nested.NSpec

def slotKind (i : ℕ) : Kind := if i = 0 then .asp else if i ≤ 2 then .cls else .leaf

def slotParent (j : ℕ) : ℕ := if j ≤ 2 then 0 else if j ≤ 4 then 1 else 2

/-- Distinct absent markers per slot. -/
def ventOpt : NSpec where
  m := 7
  kind := slotKind
  parent := slotParent
  test l b := (l == 3 && b == 10) || (l == 4 && b == 90) || (l == 5 && b == 20) || (l == 6 && b == 91)
  bs := [10, 20, 90, 91]

theorem ventOpt_wellFormed : ventOpt.org.wellFormed = true := by decide

/-- The encoded root meaning: all four combinations, **including the all-absent tuple** `(90, 91)`
(as `A002.Optional.enc_allAbsent` predicts). -/
theorem ventOpt_root_computed :
    ordMeaning ventOpt.H ventOpt.μF ⟨0, by decide⟩ =
      [.tup [.atom 10, .atom 20], .tup [.atom 90, .atom 20], .tup [.atom 10, .atom 91],
        .tup [.atom 90, .atom 91]] := by decide

/-- **Cost: the markers are constituents of the configuration**, placed at atomic blobs as if
they were bearers. -/
theorem ventOpt_marker_constituent :
    ConstituentOf ventOpt.H ventOpt.μF ⟨0, by decide⟩ 90 ∧
      ConstituentOf ventOpt.H ventOpt.μF ⟨0, by decide⟩ 91 := by
  constructor
  · exact (ventOpt.org.mem_constSet ventOpt.acyclic _ 90).1 (by decide)
  · exact (ventOpt.org.mem_constSet ventOpt.acyclic _ 91).1 (by decide)

/-- One shared "absent" token for both slots. -/
def ventOptShared : NSpec := { ventOpt with
  test := fun l b => (l == 3 && b == 10) || (l == 4 && b == 90) || (l == 5 && b == 20) || (l == 6 && b == 90)
  bs := [10, 20, 90] }

/-- **A single absent token is not admissible**: it lies below both components of the root, so the
presentation is not well formed (`wellFormed_iff`: `NoShare` fails).  Markers must be per
component. -/
theorem ventOptShared_not_wellFormed :
    ventOptShared.org.wellFormed = false ∧ ¬ ventOptShared.NoShare := by
  refine ⟨by decide, fun h => ?_⟩
  have := ventOptShared.wellFormed_iff.2 ⟨by decide, h⟩
  revert this; decide

/-- An "absent" leaf with no placed marker changes nothing: Harel's meaning is unchanged, the
partial configurations are not represented. -/
def ventOptBare : NSpec := { ventOpt with
  test := fun l b => (l == 3 && b == 10) || (l == 5 && b == 20)
  bs := [10, 20] }

theorem ventOptBare_root_computed :
    ordMeaning ventOptBare.H ventOptBare.μF ⟨0, by decide⟩ = [.tup [.atom 10, .atom 20]] := by
  decide

/-- **Annihilation survives the encoding only through the marker**: with no furnace listed, the
encoded root still has members (furnace slot = marker only) — the rival's "water heater alone". -/
def ventOptNoF : NSpec := { ventOpt with bs := [10, 90, 91] }

theorem ventOptNoF_root_computed :
    ordMeaning ventOptNoF.H ventOptNoF.μF ⟨0, by decide⟩ =
      [.tup [.atom 10, .atom 91], .tup [.atom 90, .atom 91]] := by decide

/-! ### The rival itself on the abstract level, vent instance -/

/-- Water heater alone and both are members of the rival meaning; the empty vent is not. -/
example : Opt [fun v : ℕ => v = 10, fun v => v = 20] [some 10, none] ∧
    Opt [fun v : ℕ => v = 10, fun v => v = 20] [some 10, some 20] ∧
    ¬ Opt [fun v : ℕ => v = 10, fun v => v = 20] [none, none] := by
  refine ⟨⟨.cons (fun w e => by cases e; rfl) (.cons (fun _ e => by cases e) .nil), 10, by simp⟩,
    ⟨.cons (fun w e => by cases e; rfl) (.cons (fun w e => by cases e; rfl) .nil), 10, by simp⟩, ?_⟩
  rintro ⟨-, w, hw⟩; simp at hw

/-- With no furnace at all, the rival is still nonempty (`opt_nonempty_iff`), Harel's product is
empty (`hprod_nonempty_iff`). -/
example : (∃ os, Opt [fun v : ℕ => v = 10, fun _ => False] os) ∧
    ¬ ∃ vs, HProd [fun v : ℕ => v = 10, fun _ => False] vs := by
  refine ⟨(opt_nonempty_iff _).2 ⟨_, List.mem_cons_self, 10, rfl⟩, fun h => ?_⟩
  obtain ⟨w, hw⟩ := (hprod_nonempty_iff _).1 h (fun _ => False) (by simp)
  exact hw

end A002.Optional.Examples
