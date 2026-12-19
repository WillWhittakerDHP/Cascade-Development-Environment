import Cascade.Support
import Research.Memory.Corpus.Withdrawal.Resolution

/-!
# Withdrawal · a worked inquiry: the shower and the ceiling stain

A shower is run briefly with no one standing in it.  Could it be the source of the stain below?  The model
is small enough to list, so the adopted executables (`excludesB`, `shrink`) compute every fact stated here
and the general theorems are applied to a case whose answers can be checked by hand.

**The model guarantees detection.**  Fresh moisture appears during the test exactly for an `immediate`
leak; it is seen exactly when it appears, the area was watched throughout and moisture there is visible; a
sensitive meter reads wet exactly when it appears; the area is wet the next day for an `immediate` or a
`slow` leak.  These laws are assumptions of the model, not findings about any house.  Time is not modelled:
the test, the meter reading and the next-day check are separate premises, not dated events.
-/

namespace Corpus.Withdrawal.Stain
open Cascade.Support

/-- How the shower leaks, if it does. -/
inductive Leak | none | immediate | loadOnly | slow
  deriving DecidableEq, Repr

/-- A situation: the leak, and the three conditions the observations depend on. -/
structure Sit where
  leak : Leak
  watched : Bool
  visible : Bool
  sensitive : Bool
  deriving DecidableEq, Repr

/-- Fresh moisture appears during the brief unloaded test. -/
def Sit.moist (m : Sit) : Bool := m.leak == .immediate
/-- Fresh moisture was seen. -/
def Sit.seen (m : Sit) : Bool := m.moist && m.watched && m.visible
/-- The meter read wet after the test. -/
def Sit.meterWet (m : Sit) : Bool := m.moist && m.sensitive
/-- The area was wet the next day. -/
def Sit.wetNextDay (m : Sit) : Bool := m.leak == .immediate || m.leak == .slow

/-- Every situation of the model. -/
def all : List Sit :=
  [Leak.none, .immediate, .loadOnly, .slow].flatMap fun l =>
    [true, false].flatMap fun w => [true, false].flatMap fun v => [true, false].map fun s => ⟨l, w, v, s⟩

/-- The premises on record. -/
inductive Prem | report | watched | visible | meterDry | meterSensitive | dryNextDay
  deriving DecidableEq, Repr

def prem : Prem → Sit → Bool
  | .report, m => !m.seen
  | .watched, m => m.watched
  | .visible, m => m.visible
  | .meterDry, m => !m.meterWet
  | .meterSensitive, m => m.sensitive
  | .dryNextDay, m => !m.wetNextDay

def catalogue : List Prem := [.report, .watched, .visible, .meterDry, .meterSensitive, .dryNextDay]

/-- "The leak is `l`." -/
def isLeak (l : Leak) : Leak → Bool := fun a => a == l

/-- The premises `S` exclude the explanation `l`. -/
abbrev Ex (l : Leak) (S : Set Prem) : Prop :=
  Excludes {m | m ∈ all} (fun p m => prem p m = true) Sit.leak {a | isLeak l a = true} S

/-- `S` is a support, within the catalogue, of the exclusion of `l`. -/
abbrev Sup (l : Leak) (S : Set Prem) : Prop :=
  IsSupport {m | m ∈ all} (fun p m => prem p m = true) Sit.leak {a | isLeak l a = true} {p | p ∈ catalogue} S

theorem catalogue_eq (C : List Prem) (h : ∀ p, p ∈ C) : {p | p ∈ C} = {p | p ∈ catalogue} := by
  ext p; simp only [Set.mem_ofPred_eq]; exact ⟨fun _ => by cases p <;> decide, fun _ => h p⟩

theorem catalogue_finite : {p | p ∈ catalogue}.Finite := List.finite_toSet catalogue

/-! ## The exclusion and its three independent supports -/

/-- **The record excludes an immediate leak.** -/
theorem immediate_excluded : Ex .immediate {p | p ∈ catalogue} :=
  (excludesB_iff ..).1 (by decide)

/-- **Seeing nothing**: the report, having watched, and visibility, together. -/
theorem support_seen : Sup .immediate {p | p ∈ [Prem.report, .watched, .visible]} := by
  have h := shrink_isSupport all prem Sit.leak (isLeak .immediate)
    (C := [.meterDry, .meterSensitive, .dryNextDay, .report, .watched, .visible]) (by decide)
  rw [catalogue_eq _ (by intro p; cases p <;> decide),
    show shrink _ [] _ = [Prem.report, .watched, .visible] from by decide] at h
  exact h

/-- **The meter**: a dry reading from a meter that responds to any fresh moisture. -/
theorem support_meter : Sup .immediate {p | p ∈ [Prem.meterDry, .meterSensitive]} := by
  have h := shrink_isSupport all prem Sit.leak (isLeak .immediate)
    (C := [.report, .watched, .visible, .dryNextDay, .meterDry, .meterSensitive]) (by decide)
  rw [catalogue_eq _ (by intro p; cases p <;> decide),
    show shrink _ [] _ = [Prem.meterDry, .meterSensitive] from by decide] at h
  exact h

/-- **The next day**: the area was still dry. -/
theorem support_nextDay : Sup .immediate {p | p ∈ [Prem.dryNextDay]} := by
  have h := shrink_isSupport all prem Sit.leak (isLeak .immediate) (C := catalogue) (by decide)
  rw [show shrink _ [] _ = [Prem.dryNextDay] from by decide] at h
  exact h

/-! ## Withdrawing a premise -/

/-- **Withdraw visibility: the exclusion stands**, because the meter support avoids the withdrawal. -/
theorem withdraw_visible_survives : Ex .immediate ({p | p ∈ catalogue} \ {Prem.visible}) :=
  (exclusion_survives_iff_finite catalogue_finite _).2
    ⟨_, support_meter, Set.disjoint_singleton_right.2 (by simp)⟩

/-- **Withdraw one premise from each support: the exclusion is lost.**  The report of seeing nothing is
still on record. -/
theorem withdraw_transversal_dies :
    ¬ Ex .immediate ({p | p ∈ catalogue} \ {Prem.visible, Prem.meterSensitive, Prem.dryNextDay}) ∧
      Prem.report ∈ ({p | p ∈ catalogue} \ {Prem.visible, Prem.meterSensitive, Prem.dryNextDay} : Set Prem) := by
  refine ⟨fun h => ?_, ⟨by simp [catalogue], by simp⟩⟩
  refine h ⟨.immediate, true, false, false⟩ ⟨by decide, fun p hp => ?_⟩ (by decide)
  cases p <;> first | rfl | exact absurd (by simp) hp.2

/-- **A leak that needs weight on the base is never excluded**, even by the whole record. -/
theorem loadOnly_not_excluded : ¬ Ex .loadOnly {p | p ∈ catalogue} := fun h =>
  absurd ((excludesB_iff all prem Sit.leak (isLeak .loadOnly) catalogue).2 h) (by decide)

/-! ## Keeping some answer and keeping this answer

The buyer asks for *one explanation that can be crossed off*.  Crossing off `l` is acceptable in a
situation whose leak is not `l`; any such response resolves the demand. -/

/-- Crossing off `l` is acceptable where the leak is not `l`. -/
def crossOff : Sit → Leak → Prop := fun m l => m.leak ≠ l

theorem crossOff_iff (l : Leak) (S : Set Prem) :
    Warrants crossOff {m | m ∈ all} (fun p m => prem p m = true) l S ↔ Ex l S := by
  constructor
  · intro h m hm hX; exact h m hm (by simpa [isLeak] using hX)
  · intro h m hm hl; exact h m hm (by simp [isLeak, hl])

/-- **Withdraw the next-day check.**  "Cross off a slow leak" is lost; "cross off an immediate leak"
survives; the demand stays resolved. -/
theorem withdraw_nextDay :
    Ex .slow {p | p ∈ catalogue} ∧
      ¬ Ex .slow ({p | p ∈ catalogue} \ {Prem.dryNextDay}) ∧
      Ex .immediate ({p | p ∈ catalogue} \ {Prem.dryNextDay}) ∧
      ({p | p ∈ catalogue} \ {Prem.dryNextDay}) ∈
        Resolving crossOff {m | m ∈ all} (fun p m => prem p m = true) := by
  have hi : Ex .immediate ({p | p ∈ catalogue} \ {Prem.dryNextDay}) :=
    (exclusion_survives_iff_finite catalogue_finite _).2
      ⟨_, support_meter, Set.disjoint_singleton_right.2 (by simp)⟩
  refine ⟨(excludesB_iff ..).1 (by decide), fun h => ?_, hi, ⟨.immediate, (crossOff_iff _ _).2 hi⟩⟩
  refine h ⟨.slow, true, true, true⟩ ⟨by decide, fun p hp => ?_⟩ (by decide)
  cases p <;> first | rfl | exact absurd (by simp) hp.2

end Corpus.Withdrawal.Stain
