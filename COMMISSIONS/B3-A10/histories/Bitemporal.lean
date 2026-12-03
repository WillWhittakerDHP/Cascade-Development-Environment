import Cascade.Answer.Field
import Mathlib.Tactic

/-!
# B3-A10 · Bitemporal records: deriving "we were wrong" from conflict, and token-wise correction

Nothing here is adopted.  This module imports locked N-r2 and Mathlib.

The critique observed that `Revision.AsOf.changed_vs_wrong` separated "the subject changed" from "we were
wrong" only because the correcting evidence *asserted* a different value for the earlier valid time, and
that `rebase` (replacing all evidence) reopens unrelated settled answers.  Bitemporal databases treat a
correction as a new row about the same valid time, admitted later.  This module models that directly.

A **log** is a list of entries, each saying what held at a valid time, admitted at a stage.  The
answer as of stage `k` reads, for each valid time, the **latest** entry admitted by `k` (a recency policy:
a supplied supply, not a theorem).  Two entries about the same valid time with different values form a
**conflict**.

* **"Wrong" is derived, not written in.**  In the *changed* log no two admitted entries ever concern the
  same valid time; in the *wrong* log the stage-3 entry conflicts with the stage-1 entry about valid time
  `0` (`conflict_only_in_wrong`).  The verdict "we were wrong about time 0" is the conflict resolved by
  recency; the verdict "it changed" is two values at two valid times with no conflict.
* **The same present answer, the same earlier answer, different histories** (`changed_vs_wrong`): both
  logs now answer "not leaking at time 1" and answered "leaking at time 0" as of stage 1; as of stage 3
  they disagree about time 0, and only the changed log contains a change between the two valid times.
* **Token-wise correction keeps unrelated answers** (`correction_keeps_unrelated`): the time-1 answer
  stays settled through the correction, unlike a rebase of all evidence.

Scope.  Two valid times, Boolean values, a recency policy.  Other resolution policies (source priority,
voting), conflicts between a record and a law, and corrections of admission time are not modelled.
-/

set_option autoImplicit false

namespace CascadeResearch.Bitemporal

open Cascade.Answer

/-- An entry: at valid time `vt` the value was `val`; admitted at stage `stage`. -/
structure Entry where
  vt : Fin 2
  val : Bool
  stage : ℕ
  deriving DecidableEq

/-- Histories: a value at each valid time. -/
abbrev H := Fin 2 → Bool

/-- The entries about `vt` admitted by stage `k`, in admission order. -/
def held (k : ℕ) (log : List Entry) (vt : Fin 2) : List Entry :=
  log.filter fun e => decide (e.stage ≤ k) && decide (e.vt = vt)

/-- The value currently recorded for `vt` as of stage `k`, under the recency policy. -/
def current (k : ℕ) (log : List Entry) (vt : Fin 2) : Option Bool := ((held k log vt).getLast?).map Entry.val

/-- The histories compatible with the log as of stage `k`. -/
def fam (k : ℕ) (log : List Entry) : Set H := {h | ∀ vt b, current k log vt = some b → h vt = b}

/-- Two admitted entries about one valid time disagree. -/
def conflict (k : ℕ) (log : List Entry) (vt : Fin 2) : Bool :=
  (held k log vt).any fun e => (held k log vt).any fun e' => e.val != e'.val

/-- **A recorded value settles its valid time.** -/
theorem field_of_current {k : ℕ} {log : List Entry} {vt : Fin 2} {b : Bool} (hc : current k log vt = some b) :
    Field (fam k log) (fun h => h vt) = {b} := by
  ext c
  simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩; exact hh vt b hc
  · rintro rfl
    refine ⟨fun v => (current k log v).getD false, fun v b' hb' => by simp [hb'], by simp [hc]⟩

/-- The subject changed: leaking at time 0 (stage 1); not leaking at time 1 (stage 2). -/
def changed : List Entry := [⟨0, true, 1⟩, ⟨1, false, 2⟩]

/-- We were wrong: as above, then at stage 3 an entry saying it was not leaking at time 0. -/
def wrong : List Entry := [⟨0, true, 1⟩, ⟨1, false, 2⟩, ⟨0, false, 3⟩]

/-- **The conflict exists only in the wrong log.** -/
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
theorem current_wrong_2_1 : current 2 wrong 1 = some false := by decide

/-- **Changed against wrong, derived.**  Same present answer about time 1; same answer about time 0 as of
stage 1; different answers about time 0 as of stage 3. -/
theorem changed_vs_wrong :
    Field (fam 3 changed) (fun h => h 1) = {false} ∧ Field (fam 3 wrong) (fun h => h 1) = {false} ∧
    Field (fam 1 changed) (fun h => h 0) = {true} ∧ Field (fam 1 wrong) (fun h => h 0) = {true} ∧
    Field (fam 3 changed) (fun h => h 0) = {true} ∧ Field (fam 3 wrong) (fun h => h 0) = {false} :=
  ⟨field_of_current current_changed_3_1, field_of_current current_wrong_3_1,
    field_of_current current_changed_1_0, field_of_current current_wrong_1_0,
    field_of_current current_changed_3_0, field_of_current current_wrong_3_0⟩

/-- Did the subject change between the two valid times? -/
def changedBetween (h : H) : Bool := h 0 != h 1

/-- **Only the changed log records a change.** -/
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

/-- **Token-wise correction keeps unrelated answers**: the time-1 answer is settled before the correction
(stage 2) and after it (stage 3). -/
theorem correction_keeps_unrelated :
    Field (fam 2 wrong) (fun h => h 1) = {false} ∧ Field (fam 3 wrong) (fun h => h 1) = {false} :=
  ⟨field_of_current current_wrong_2_1, field_of_current current_wrong_3_1⟩

end CascadeResearch.Bitemporal
