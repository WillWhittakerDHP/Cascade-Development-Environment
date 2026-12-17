import Organization.CellScope

/-! Critic probe (A002, critic-1): does the control `cell_unstable` depend on the extension
inserting the new bearer *before* the listed one?  Same `S` as `A002.Conv.S`. -/

namespace A002Critic
open Cascade Cascade.Reference Organization.CellGen

def S : Spec := ⟨1, [0], [10], fun k b => k == 0 && b == 10⟩
/-- insertion before (the investigator's `S2`) -/
def Sb : Spec := ⟨1, [0], [11, 10], fun k b => k == 0 && b == 10⟩
/-- append after -/
def Sa : Spec := ⟨1, [0], [10, 11], fun k b => k == 0 && b == 10⟩
/-- pure reordering of two listed bearers -/
def T : Spec := ⟨1, [0], [10, 11], fun k b => k == 0 && b == 10⟩
def T' : Spec := ⟨1, [0], [11, 10], fun k b => k == 0 && b == 10⟩

example : Spec.ListingExtension S Sa := ⟨rfl, rfl, by decide, fun _ _ _ => rfl⟩
example : Spec.ListingExtension T T' := ⟨rfl, rfl, by decide, fun _ _ _ => rfl⟩

example : 10 ∈ S.org.constSet ⟨3, by decide⟩ := by decide
example : 10 ∉ Sb.org.constSet ⟨3, by decide⟩ := by decide
-- appended: does 10 stay in cell 3?
#eval (decide (10 ∈ Sa.org.constSet ⟨3, by decide⟩), decide (11 ∈ Sa.org.constSet ⟨4, by decide⟩))
-- reorder alone (no new bearer): does cell 3 change?
#eval (decide (10 ∈ T.org.constSet ⟨3, by decide⟩), decide (10 ∈ T'.org.constSet ⟨3, by decide⟩))
/-- appending keeps 10 in cell 3 -/
example : 10 ∈ Sa.org.constSet ⟨3, by decide⟩ := by decide
/-- a listing extension that lists nothing new (pure reordering) moves 10 out of cell 3 -/
example : Spec.ListingExtension T T' ∧ T'.bs.length = T.bs.length ∧
    10 ∈ T.org.constSet ⟨3, by decide⟩ ∧ 10 ∉ T'.org.constSet ⟨3, by decide⟩ :=
  ⟨⟨rfl, rfl, by decide, fun _ _ _ => rfl⟩, rfl, by decide, by decide⟩
#eval (S.classBlobBound, Sa.org.n, Sb.org.n)

end A002Critic
