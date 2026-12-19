import Research.Memory.Corpus.Withdrawal.Resolution
import Research.Memory.Inherited.B005.WithdrawalSurvival
import Research.Memory.Inherited.RR13.Ch9Relations

/-!
# Withdrawal · the inherited statements, recovered

Each theorem here has the statement of an inherited or adopted result and is proved from the general
development.  `SameStatement` then checks, against the inherited file copied unchanged from its pin, that
the two statements are the same type.  A docstring line `recovers: <declaration> @ <pin>` names the
inherited result; the memory tool reads those lines.
-/

namespace Corpus.Withdrawal.Recovers
open Cascade.Support Cascade.Answer

/-- Holds when its two arguments have the same type; elaboration fails otherwise. -/
def SameStatement {α : Sort _} (_ _ : α) : Prop := True

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}

/-- recovers: Cascade.Support.recorded_iff_support @ adopted:1.0.1 -/
theorem recorded_iff_support [DecidableEq P] (C R : Finset P) (hR : R ⊆ C) :
    Excludes base prem q X ↑R ↔ ∃ S, IsSupport base prem q X ↑C S ∧ S ⊆ ↑R :=
  excludes_sub_iff (minComplete_of_finite _ C.finite_toSet) (Finset.coe_subset.2 hR)

/-- recovers: Cascade.Support.essential_iff_forall_support @ adopted:1.0.1 -/
theorem essential_iff_forall_support [DecidableEq P] (C : Finset P) (hx : Excludes base prem q X ↑C)
    {p : P} : Essential base prem q X ↑C p ↔ p ∈ C ∧ ∀ S, IsSupport base prem q X ↑C S → p ∈ S :=
  essential_iff_forall_support' (minComplete_of_finite _ C.finite_toSet) hx p

/-- recovers: B005.WithdrawalSurvival.survival @ exp:d8c33d4a4223b50e65f9e5caaf25bcbbe714f4e9 -/
theorem b005_survival [DecidableEq P] (C : Finset P) {C' : Set P} (h : C' ⊆ ↑C) :
    Excludes base prem q X C' ↔ ∃ S, IsSupport base prem q X ↑C S ∧ S ⊆ C' :=
  excludes_sub_iff (minComplete_of_finite _ C.finite_toSet) h

/-- recovers: B005.WithdrawalSurvival.withdraw_survives_iff @ exp:d8c33d4a4223b50e65f9e5caaf25bcbbe714f4e9 -/
theorem b005_withdraw_survives_iff [DecidableEq P] (C : Finset P) (Y : Set P) :
    Excludes base prem q X (↑C \ Y) ↔ ∃ S, IsSupport base prem q X ↑C S ∧ Disjoint S Y :=
  exclusion_survives_iff_finite C.finite_toSet Y

/-- recovers: B005.WithdrawalSurvival.withdraw_kills_iff @ exp:d8c33d4a4223b50e65f9e5caaf25bcbbe714f4e9 -/
theorem b005_withdraw_kills_iff [DecidableEq P] (C : Finset P) (Y : Set P) :
    ¬ Excludes base prem q X (↑C \ Y) ↔ ∀ S, IsSupport base prem q X ↑C S → (S ∩ Y).Nonempty :=
  exclusion_dies_iff (minComplete_of_finite _ C.finite_toSet) Y

/-- recovers: B005.WithdrawalSurvival.isSupport_withdraw_iff @ exp:d8c33d4a4223b50e65f9e5caaf25bcbbe714f4e9 -/
theorem b005_isSupport_withdraw_iff {C Y S : Set P} :
    IsSupport base prem q X (C \ Y) S ↔ IsSupport base prem q X C S ∧ Disjoint S Y :=
  isSupport_sdiff_iff C Y S

/-- recovers: RR13.delete_keeps_iff @ exp:5014b89873ac318c8bf742b2ca197a08e144002b -/
theorem rr13_delete_keeps_iff [DecidableEq P] (C D : Finset P) :
    Excludes base prem q X ↑(C \ D) ↔ ∃ S, IsSupport base prem q X ↑C S ∧ Disjoint S ↑D := by
  rw [Finset.coe_sdiff]; exact exclusion_survives_iff_finite C.finite_toSet _

/-- recovers: RR13.delete_loses_iff @ exp:5014b89873ac318c8bf742b2ca197a08e144002b -/
theorem rr13_delete_loses_iff [DecidableEq P] (C D : Finset P) :
    ¬ Excludes base prem q X ↑(C \ D) ↔ ∀ S, IsSupport base prem q X ↑C S → (S ∩ ↑D).Nonempty := by
  rw [Finset.coe_sdiff]; exact exclusion_dies_iff (minComplete_of_finite _ C.finite_toSet) _

/-- recovers: RR13.determined_sub_iff_support @ exp:5014b89873ac318c8bf742b2ca197a08e144002b -/
theorem rr13_determined_sub_iff_support [DecidableEq P] (C R : Finset P) (hR : R ⊆ C) {a : A}
    (hd : Field.Determined (fam base prem (↑C : Set P)) q a) :
    Field.Determined (fam base prem (↑R : Set P)) q a ↔
      ∃ S, IsSupport base prem q {b | b ≠ a} ↑C S ∧ S ⊆ ↑R :=
  determined_sub_iff (minComplete_of_finite _ C.finite_toSet) hd (Finset.coe_subset.2 hR)

/-- recovers: RR13.determined_sub_eq @ exp:5014b89873ac318c8bf742b2ca197a08e144002b -/
theorem rr13_determined_sub_eq {C R : Set P} (hR : R ⊆ C) {a b : A}
    (hd : Field.Determined (fam base prem C) q a) (hb : Field.Determined (fam base prem R) q b) : b = a :=
  determined_sub_eq hR hd hb

/-! ## The statements are the inherited statements -/

example : SameStatement (@recorded_iff_support) (@Cascade.Support.recorded_iff_support) := trivial
example : SameStatement (@essential_iff_forall_support) (@Cascade.Support.essential_iff_forall_support) := trivial
example : SameStatement (@b005_survival) (@B005.WithdrawalSurvival.survival) := trivial
example : SameStatement (@b005_withdraw_survives_iff) (@B005.WithdrawalSurvival.withdraw_survives_iff) := trivial
example : SameStatement (@b005_withdraw_kills_iff) (@B005.WithdrawalSurvival.withdraw_kills_iff) := trivial
example : SameStatement (@b005_isSupport_withdraw_iff) (@B005.WithdrawalSurvival.isSupport_withdraw_iff) := trivial
example : SameStatement (@rr13_delete_keeps_iff) (@RR13.delete_keeps_iff) := trivial
example : SameStatement (@rr13_delete_loses_iff) (@RR13.delete_loses_iff) := trivial
example : SameStatement (@rr13_determined_sub_iff_support) (@RR13.determined_sub_iff_support) := trivial
example : SameStatement (@rr13_determined_sub_eq) (@RR13.determined_sub_eq) := trivial

end Corpus.Withdrawal.Recovers
