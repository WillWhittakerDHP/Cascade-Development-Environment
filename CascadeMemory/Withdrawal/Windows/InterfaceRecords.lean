import Cascade.Support
import Mathlib.Data.Set.Image
import Mathlib.Tactic

/-!
# Interface records that can be revised

The record of a part keeps, for each case, its value at the interface and the standing premises it violates.  It can be
revised without the part itself, by withdrawals of premises and corrections of a premise to a content the interface can
read (`record_revise`).  After any finite sequence of these it says exactly which interface values are left
(`revise_then_decode`).  The interface values alone are not enough even for withdrawals
(`Cascade.Withdrawal.Reopening.Examples.SameFamily.withdrawal_differs`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Windows.InterfaceRecords

open Cascade.Support

/-- A revision of a part with premises `P` and interface values `Y`.  A correction replaces the content of a premise,
and changes nothing in force if that premise has been withdrawn. -/
inductive Revision (P Y : Type)
  | withdraw (W : Set P)
  | correct (p : P) (c : Y → Prop)

variable {M P Y : Type} [DecidableEq P]

/-- Revise the part: its standing premises and their contents. -/
def revise (ι : M → Y) : Set P × (P → M → Prop) → Revision P Y → Set P × (P → M → Prop)
  | (C, prem), .withdraw W => (C \ W, prem)
  | (C, prem), .correct p c => (C, Function.update prem p (c ∘ ι))

/-- The standing premises, and each case's interface value with the standing premises it violates. -/
def record (base : Set M) (ι : M → Y) (s : Set P × (P → M → Prop)) : Set P × Set (Y × Set P) :=
  (s.1, (fun m => (ι m, {p ∈ s.1 | ¬ s.2 p m})) '' base)

/-- Revise the record, without the part. -/
def reviseRecord : Set P × Set (Y × Set P) → Revision P Y → Set P × Set (Y × Set P)
  | (C, R), .withdraw W => (C \ W, (fun r => (r.1, r.2 \ W)) '' R)
  | (C, R), .correct p c => (C, (fun r => (r.1, {q ∈ C | if q = p then ¬ c r.1 else q ∈ r.2})) '' R)

theorem record_revise (base : Set M) (ι : M → Y) (s : Set P × (P → M → Prop)) (a : Revision P Y) :
    record base ι (revise ι s a) = reviseRecord (record base ι s) a := by
  obtain ⟨C, prem⟩ := s
  rcases a with W | ⟨p, c⟩ <;> simp only [record, revise, reviseRecord, Set.image_image] <;> congr! 4 with m _ <;>
    ext q
  · exact and_right_comm
  · by_cases h : q = p <;> simp +contextual [h]

theorem revise_then_decode (base : Set M) (ι : M → Y) (s : Set P × (P → M → Prop)) (as : List (Revision P Y)) :
    ι '' fam base (as.foldl (revise ι) s).2 (as.foldl (revise ι) s).1 =
      {y | (y, ∅) ∈ (as.foldl reviseRecord (record base ι s)).2} := by
  rw [List.foldl_hom (record base ι) (g₁ := revise ι) (H := fun s a => (record_revise base ι s a).symm)]
  ext y
  simp [record, fam, Set.eq_empty_iff_forall_notMem, and_assoc, and_comm (a := ι _ = y)]

end Cascade.Withdrawal.Windows.InterfaceRecords
