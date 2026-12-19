import Research.B033.FieldRealization

/-!
# The last supplier: withdrawal that removes `no` is not restriction (B033)

Outcomes of a diagnostic question, with `uninterpreted` as a value. If withdrawing the last
supplier `A` turned the field `{no}` into `{uninterpreted}`, no carrier, readout and premises
present the two fields by restriction (`Support.fam`): restriction can only add outcomes on
withdrawal (`Support.field_anti`). Whatever withdrawal took away was not a case of the family.
-/

namespace B033
open Cascade

inductive Outcome | yes | no | uninterpreted deriving DecidableEq

theorem withdrawal_not_restriction {M P : Type} (base : Set M) (prem : P → M → Prop)
    (q : M → Outcome) (a : P)
    (hwith : Answer.Field (Support.fam base prem {a}) q = {Outcome.no})
    (hwithout : Answer.Field (Support.fam base prem ∅) q = {Outcome.uninterpreted}) : False := by
  have h := Support.field_anti (base := base) (prem := prem) (q := q)
    (Set.empty_subset ({a} : Set P))
  rw [hwith, hwithout] at h
  have := h (Set.mem_singleton Outcome.no)
  simp at this

/-- What *is* compatible with restriction: the outcome `uninterpreted` joins `no` on withdrawal.
The fields `{no}` at `{a}` and `{no, uninterpreted}` at `∅` are realized (by `realize`). -/
def lastSupplierField (S : Set Unit) : Set Outcome :=
  {o | o = Outcome.no ∨ (() ∉ S ∧ o = Outcome.uninterpreted)}

theorem lastSupplierField_anti :
    ∀ ⦃S T : Set Unit⦄, S ⊆ T → lastSupplierField T ⊆ lastSupplierField S := by
  rintro S T h o (ho | ⟨hT, ho⟩)
  · exact Or.inl ho
  · exact Or.inr ⟨fun hS => hT (h hS), ho⟩

end B033
