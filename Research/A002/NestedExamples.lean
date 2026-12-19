import Research.A002.NestedProduct

/-!
# A002 — nested product presentations: small and adverse instances

`vent`: root aspect node `0` with components `1` (an aspect node: appliances, with components
`3` water heaters and `4` furnaces) and `2` (vent connectors).  Bearers: water heater `10`,
furnace `20`, connector `30`.
-/

namespace A002.Nested.Examples
open Cascade Cascade.FinHigraph A002.Nested A002.Nested.NSpec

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

theorem vent_shape : vent.tkids 0 = [1, 2] ∧ vent.tkids 1 = [3, 4] ∧ vent.N = 8 := by decide

/-- Well formed (computed), hence no sharing between components (`wellFormed_iff`). -/
theorem vent_wellFormed : vent.org.wellFormed = true := by decide

theorem vent_noShare : vent.NoShare := (vent.wellFormed_iff.1 vent_wellFormed).2

/-- **Nested tuples, derived from the general theorems** (`asp_meaning`, `leaf_meaning`). -/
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

/-- The executable interpreter agrees (computed), and by `mem_ordMeaning` this is the declarative
meaning: the root means exactly the nested tuple `((10, 20), 30)`. -/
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

theorem ventShared_not_wellFormed : ventShared.org.wellFormed = false := by decide

theorem ventShared_not_noShare : ¬ ventShared.NoShare := fun h =>
  absurd (ventShared.wellFormed_iff.2 ⟨by decide, h⟩) (by rw [ventShared_not_wellFormed]; decide)

/-- Sharing *within* a class node is allowed: two subclasses of one class both containing `10`. -/
def classShare : NSpec where
  m := 5
  kind := fun i => if i = 0 then .asp else if i = 1 then .cls else .leaf
  parent j := if j ≤ 2 then 0 else 1
  test l b := (l == 3 && b == 10) || (l == 4 && b == 10) || (l == 2 && b == 30)
  bs := [10, 30]

theorem classShare_wellFormed : classShare.org.wellFormed = true := by decide

/-- A duplicated listing breaks well-formedness (two cells hold one bearer). -/
def ventDup : NSpec := { vent with bs := [10, 20, 30, 10] }

theorem ventDup_not_wellFormed : ventDup.org.wellFormed = false := by decide

/-! ### Annihilation propagates through aspect nodes, not through class nodes -/

/-- No furnace is listed. -/
def vent0 : NSpec := { vent with bs := [10, 30] }

theorem vent0_furnace_empty : ∀ w, ¬ OrdMeans vent0.H vent0.μF ⟨4, by decide⟩ w :=
  (vent0.leaf_empty_iff (x := ⟨4, by decide⟩) (by decide) rfl).2 (by decide)

/-- The empty furnace component empties the appliance aspect node, and that empties the root
(two applications of `asp_empty_of_child`). -/
theorem vent0_root_empty : ∀ v, ¬ OrdMeans vent0.H vent0.μF ⟨0, by decide⟩ v :=
  vent0.asp_empty_of_child (x := ⟨0, by decide⟩) (y := ⟨1, by decide⟩) (by decide) rfl (by decide)
    (by decide)
    (vent0.asp_empty_of_child (x := ⟨1, by decide⟩) (y := ⟨4, by decide⟩) (by decide) rfl (by decide)
      (by decide) vent0_furnace_empty)

/-- ... while the root's constituents are still `10` and `30` (constituency is blind to this). -/
theorem vent0_root_constituents : vent0.org.constSet ⟨0, by decide⟩ = [10, 30] := by decide

/-- Make the appliance node a *class* node: then the missing furnace does not annihilate. -/
def ventCls : NSpec := { vent0 with kind := fun i => if i = 0 then .asp else if i = 1 then .cls else .leaf }

theorem ventCls_root_computed :
    ordMeaning ventCls.H ventCls.μF ⟨0, by decide⟩ = [.tup [.atom 10, .atom 30]] := by decide

theorem ventCls_wellFormed : ventCls.org.wellFormed = true := by decide

/-! ### The release's root-only product is the depth-one case -/

/-- `Organization.CellGen.Px.spec` as a nested classification: root aspect node, one class node
per perspective, one leaf per class. -/
def px : NSpec where
  m := 5
  kind := fun i => if i = 0 then .asp else if i ≤ 2 then .cls else .leaf
  parent j := if j ≤ 2 then 0 else j - 2
  test l b := (l == 3 && b == 100) || (l == 4 && b == 200)
  bs := [100, 200]

theorem px_wellFormed : px.org.wellFormed = true := by decide

theorem px_root_computed :
    ordMeaning px.H px.μF ⟨0, by decide⟩ = [.tup [.atom 100, .atom 200]] := by decide

end A002.Nested.Examples
