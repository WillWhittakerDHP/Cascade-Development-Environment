import Cascade.Answer.Field
import Mathlib.Tactic

/-!
# Bitemporal logs with two valid times

A log is a list of entries, each giving a Boolean value at one of two valid times and the stage at which it was
admitted.  As of stage `k`, the value in force at a valid time is that of the last listed entry admitted by `k`
(`current`), and the family consists of the histories that agree with the values in force (`fam`).  Where a value is
in force the answer is settled (`field_of_current`).

The logs `changed` and `wrong` give the same answer about time `1` as of stage `3` and the same answer about time `0`
as of stage `1`, and different answers about time `0` as of stage `3` (`changed_vs_wrong`).  Only `wrong` has two
admitted entries that disagree about one valid time (`conflict_only_in_wrong`), and only `changed` has a change
between the two valid times (`change_recorded`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Bitemporal

open Cascade.Answer

/-- An entry: at valid time `vt` the value was `val`; admitted at stage `stage`. -/
structure Entry where
  vt : Fin 2
  val : Bool
  stage : ℕ
  deriving DecidableEq

/-- Histories: a value at each valid time. -/
abbrev H := Fin 2 → Bool

/-- The entries about `vt` admitted by stage `k`, in the order of the log. -/
def held (k : ℕ) (log : List Entry) (vt : Fin 2) : List Entry :=
  log.filter fun e => decide (e.stage ≤ k) && decide (e.vt = vt)

/-- The value in force for `vt` as of stage `k`: that of the last entry listed, which need not be the latest admitted
(`current_unsorted`). -/
def current (k : ℕ) (log : List Entry) (vt : Fin 2) : Option Bool := ((held k log vt).getLast?).map Entry.val

/-- The histories compatible with the log as of stage `k`. -/
def fam (k : ℕ) (log : List Entry) : Set H := {h | ∀ vt b, current k log vt = some b → h vt = b}

/-- Two admitted entries about one valid time disagree. -/
def conflict (k : ℕ) (log : List Entry) (vt : Fin 2) : Bool :=
  (held k log vt).any fun e => (held k log vt).any fun e' => e.val != e'.val

theorem field_of_current {k : ℕ} {log : List Entry} {vt : Fin 2} {b : Bool} (hc : current k log vt = some b) :
    Field (fam k log) (fun h => h vt) = {b} := by
  ext c
  simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩; exact hh vt b hc
  · rintro rfl
    refine ⟨fun v => (current k log v).getD false, fun v b' hb' => by simp [hb'], by simp [hc]⟩

/-- Leaking at time 0 (stage 1); not leaking at time 1 (stage 2). -/
def changed : List Entry := [⟨0, true, 1⟩, ⟨1, false, 2⟩]

/-- As `changed`, then at stage 3 an entry saying it was not leaking at time 0. -/
def wrong : List Entry := [⟨0, true, 1⟩, ⟨1, false, 2⟩, ⟨0, false, 3⟩]

theorem conflict_only_in_wrong :
    (∀ k vt, conflict k changed vt = false) ∧ conflict 3 wrong 0 = true ∧ conflict 2 wrong 0 = false := by
  refine ⟨fun k vt => ?_, by decide, by decide⟩
  fin_cases vt <;> by_cases h1 : 1 ≤ k <;> by_cases h2 : 2 ≤ k <;>
    simp [conflict, held, changed, h1, h2]

theorem current_changed_3_0 : current 3 changed 0 = some true := by decide
theorem current_changed_3_1 : current 3 changed 1 = some false := by decide
theorem current_wrong_3_0 : current 3 wrong 0 = some false := by decide
theorem current_wrong_3_1 : current 3 wrong 1 = some false := by decide
theorem current_changed_1_0 : current 1 changed 0 = some true := by decide
theorem current_wrong_1_0 : current 1 wrong 0 = some true := by decide

theorem changed_vs_wrong :
    Field (fam 3 changed) (fun h => h 1) = {false} ∧ Field (fam 3 wrong) (fun h => h 1) = {false} ∧
    Field (fam 1 changed) (fun h => h 0) = {true} ∧ Field (fam 1 wrong) (fun h => h 0) = {true} ∧
    Field (fam 3 changed) (fun h => h 0) = {true} ∧ Field (fam 3 wrong) (fun h => h 0) = {false} :=
  ⟨field_of_current current_changed_3_1, field_of_current current_wrong_3_1,
    field_of_current current_changed_1_0, field_of_current current_wrong_1_0,
    field_of_current current_changed_3_0, field_of_current current_wrong_3_0⟩

/-- Did the subject change between the two valid times? -/
def changedBetween (h : H) : Bool := h 0 != h 1

theorem change_recorded :
    Field (fam 3 changed) changedBetween = {true} ∧ Field (fam 3 wrong) changedBetween = {false} := by
  have pin : ∀ (log : List Entry) (b0 b1 : Bool), current 3 log 0 = some b0 → current 3 log 1 = some b1 →
      Field (fam 3 log) changedBetween = {b0 != b1} := by
    intro log b0 b1 h0 h1
    ext c
    simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, hh, rfl⟩; simp [changedBetween, hh 0 b0 h0, hh 1 b1 h1]
    · rintro rfl
      refine ⟨fun v => (current 3 log v).getD false, fun v b' hb' => by simp [hb'], ?_⟩
      simp [changedBetween, h0, h1]
  exact ⟨pin _ _ _ current_changed_3_0 current_changed_3_1, pin _ _ _ current_wrong_3_0 current_wrong_3_1⟩

end Cascade.Inquiry.Revision.Bitemporal
