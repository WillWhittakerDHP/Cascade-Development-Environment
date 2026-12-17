import CascadeMemory.Corpus.Withdrawal.Resolution
import CascadeMemory.Inherited.B005.WithdrawalSurvival
import CascadeMemory.Inherited.RR13.Ch9Relations
import CascadeMemory.Corpus.SameStatement

/-!
# Withdrawal · the inherited statements, recovered

Each theorem here has the statement of an inherited result and is proved from the general development.
`SameStatement` then checks, against the inherited file copied unchanged from its pin, that the two
statements are the same type.  A docstring line `recovers: <declaration> @ <pin>` names the inherited
result; the memory tool reads those lines.  An inherited result that is already a theorem of the general
development (`isSupport_sdiff_iff`, `determined_sub_eq` in `Exclusion.lean`) is not restated: the line sits
on that theorem and only the check is here.

The two adopted finite statements, `Cascade.Support.recorded_iff_support` and
`Cascade.Support.essential_iff_forall_support`, are in the release under those names, so they get no second
name here: each is proved again from the general development as an unnamed `example` whose statement is
the adopted theorem's own type.
-/

namespace Corpus.Withdrawal.Recovers
open Cascade.Support Cascade.Answer

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}

/-- The adopted `Cascade.Support.recorded_iff_support` is `excludes_sub_iff` at a finite catalogue.  The
statement proved is the adopted theorem's own type, so nothing here needs a second name. -/
example : type_of% @Cascade.Support.recorded_iff_support := by
  intro M A P base prem q X _ C R hR
  exact excludes_sub_iff (minComplete_of_finite _ C.finite_toSet) (Finset.coe_subset.2 hR)

/-- The adopted `Cascade.Support.essential_iff_forall_support` is `essential_iff_forall_support'` at a
finite catalogue; again the statement proved is the adopted theorem's own type. -/
example : type_of% @Cascade.Support.essential_iff_forall_support := by
  intro M A P base prem q X _ C hx p
  exact essential_iff_forall_support' (minComplete_of_finite _ C.finite_toSet) hx p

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

/-! ## The statements are the inherited statements -/

example : SameStatement (@b005_survival) (@B005.WithdrawalSurvival.survival) := trivial
example : SameStatement (@b005_withdraw_survives_iff) (@B005.WithdrawalSurvival.withdraw_survives_iff) := trivial
example : SameStatement (@b005_withdraw_kills_iff) (@B005.WithdrawalSurvival.withdraw_kills_iff) := trivial
example : SameStatement (@isSupport_sdiff_iff) (@B005.WithdrawalSurvival.isSupport_withdraw_iff) := trivial
example : SameStatement (@rr13_delete_keeps_iff) (@RR13.delete_keeps_iff) := trivial
example : SameStatement (@rr13_delete_loses_iff) (@RR13.delete_loses_iff) := trivial
example : SameStatement (@rr13_determined_sub_iff_support) (@RR13.determined_sub_iff_support) := trivial
example : SameStatement (@determined_sub_eq) (@RR13.determined_sub_eq) := trivial

end Corpus.Withdrawal.Recovers
