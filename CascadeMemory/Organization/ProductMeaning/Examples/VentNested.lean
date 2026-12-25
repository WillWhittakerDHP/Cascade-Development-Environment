import CascadeMemory.Organization.ProductMeaning.NestedClassification

/-!
# Nested product presentations: small and adverse instances

`vent`: root aspect node `0` with components `1` (an aspect node: appliances, with components
`3` water heaters and `4` furnaces) and `2` (vent connectors).  Bearers: water heater `10`,
furnace `20`, connector `30`.  The root means exactly the nested tuple `((10, 20), 30)` (`vent_root`).

With no furnace listed the root means nothing (`vent0_root_empty`), although its constituents are `10` and `30`
(`vent0_root_constituents`); with a class node for the appliances it means `(10, 30)` (`ventCls_root_computed`).
-/

namespace Cascade.Organization.ProductMeaning.Examples.VentNested
open Cascade Cascade.FinHigraph NestedClassification NestedClassification.NSpec

def ventKind : ℕ → Kind
  | 0 => .asp
  | 1 => .asp
  | _ => .leaf

def vent : NSpec where
  m := 5
  kind := ventKind
  parent j := if j ≤ 2 then 0 else 1
  test l b := (l == 3 && b == 10) || (l == 4 && b == 20) || (l == 2 && b == 30)
  bs := [10, 20, 30]

theorem vent_wellFormed : vent.org.wellFormed = «true» := by decide

theorem vent_inner (v : Value ℕ) :
    OrdMeans vent.H vent.μF ⟨1, by decide⟩ v ↔ v = .tup [.atom 10, .atom 20] := by
  rw [vent.asp_meaning (x := ⟨1, by decide⟩) (by decide) rfl (by decide)]
  rw [show vent.tkids 1 = [3, 4] by decide]
  have l3 : ∀ w, (∃ y : Fin vent.N, y.val = 3 ∧ OrdMeans vent.H vent.μF y w) ↔ w = .atom 10 := by
    intro w; constructor
    · rintro ⟨y, e, h⟩
      obtain rfl : y = ⟨3, by decide⟩ := Fin.ext e
      obtain ⟨b, rfl, hb, ht⟩ := (vent.leaf_meaning (by decide) rfl w).1 h
      simp [vent] at hb ht; rcases hb with rfl | rfl | rfl <;> simp_all
    · rintro rfl; exact ⟨⟨3, by decide⟩, rfl, (vent.leaf_meaning (by decide) rfl _).2 ⟨10, rfl, by decide, rfl⟩⟩
  have l4 : ∀ w, (∃ y : Fin vent.N, y.val = 4 ∧ OrdMeans vent.H vent.μF y w) ↔ w = .atom 20 := by
    intro w; constructor
    · rintro ⟨y, e, h⟩
      obtain rfl : y = ⟨4, by decide⟩ := Fin.ext e
      obtain ⟨b, rfl, hb, ht⟩ := (vent.leaf_meaning (by decide) rfl w).1 h
      simp [vent] at hb ht; rcases hb with rfl | rfl | rfl <;> simp_all
    · rintro rfl; exact ⟨⟨4, by decide⟩, rfl, (vent.leaf_meaning (by decide) rfl _).2 ⟨20, rfl, by decide, rfl⟩⟩
  simp only [Organization.CellGen.Nx.forall₂_pair, l3, l4]
  constructor
  · rintro ⟨vs, rfl, _, _, rfl, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨_, rfl, _, _, rfl, rfl, rfl⟩

theorem vent_root_computed :
    ordMeaning vent.H vent.μF ⟨0, by decide⟩ = [.tup [.tup [.atom 10, .atom 20], .atom 30]] := by
  decide

theorem vent_root (v : Value ℕ) :
    OrdMeans vent.H vent.μF ⟨0, by decide⟩ v ↔ v = .tup [.tup [.atom 10, .atom 20], .atom 30] := by
  rw [← mem_ordMeaning _ _ vent.acyclic, vent_root_computed]; simp

/-! ### Adverse: a bearer shared by two components of the *inner* aspect node -/

/-- Bearer `10` is both a water heater and a furnace. -/
def ventShared : NSpec := { vent with
  test := fun l b => (l == 3 && b == 10) || (l == 4 && (b == 20 || b == 10)) || (l == 2 && b == 30) }

theorem ventShared_not_wellFormed : ventShared.org.wellFormed = «false» := by decide

theorem ventShared_not_noShare : ¬ ventShared.NoShare := fun h =>
  absurd (ventShared.wellFormed_iff.2 ⟨by decide, h⟩) (by rw [ventShared_not_wellFormed]; decide)

/-- Two subclasses of one class node both contain `10`. -/
def classShare : NSpec where
  m := 5
  kind := fun i => if i = 0 then .asp else if i = 1 then .cls else .leaf
  parent j := if j ≤ 2 then 0 else 1
  test l b := (l == 3 && b == 10) || (l == 4 && b == 10) || (l == 2 && b == 30)
  bs := [10, 30]

theorem classShare_wellFormed : classShare.org.wellFormed = «true» := by decide

/-- `vent` with bearer `10` listed twice, so that two cells hold it. -/
def ventDup : NSpec := { vent with bs := [10, 20, 30, 10] }

theorem ventDup_not_wellFormed : ventDup.org.wellFormed = «false» := by decide

/-! ### Annihilation propagates through aspect nodes, not through class nodes -/

/-- No furnace is listed. -/
def vent0 : NSpec := { vent with bs := [10, 30] }

theorem vent0_furnace_empty : ∀ w, ¬ OrdMeans vent0.H vent0.μF ⟨4, by decide⟩ w :=
  (vent0.leaf_empty_iff (x := ⟨4, by decide⟩) (by decide) rfl).2 (by decide)

theorem vent0_root_empty : ∀ v, ¬ OrdMeans vent0.H vent0.μF ⟨0, by decide⟩ v :=
  (vent0.asp_empty_iff (x := ⟨0, by decide⟩) (by decide) rfl (by decide)).2 ⟨⟨1, by decide⟩, by decide,
    (vent0.asp_empty_iff (x := ⟨1, by decide⟩) (by decide) rfl (by decide)).2
      ⟨⟨4, by decide⟩, by decide, vent0_furnace_empty⟩⟩

theorem vent0_root_constituents : vent0.org.constSet ⟨0, by decide⟩ = [10, 30] := by decide

/-- `vent0` with a class node for the appliances. -/
def ventCls : NSpec := { vent0 with kind := fun i => if i = 0 then .asp else if i = 1 then .cls else .leaf }

theorem ventCls_root_computed :
    ordMeaning ventCls.H ventCls.μF ⟨0, by decide⟩ = [.tup [.atom 10, .atom 30]] := by decide

theorem ventCls_wellFormed : ventCls.org.wellFormed = «true» := by decide

end Cascade.Organization.ProductMeaning.Examples.VentNested
