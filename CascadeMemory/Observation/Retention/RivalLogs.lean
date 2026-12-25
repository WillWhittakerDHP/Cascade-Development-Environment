import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Logs of operations against logs of reports

A log of a run may keep the word of operations with the last report (`w` and `(w.foldlM act q).map high`), or the report
at every date without the operations (`reports q w`).  In one system of six states neither determines what the other
does (`logs_incomparable`): among runs that start at the states `q < 4`, the reports of the run `[2]` from `2` settle
that it ends in `1` while its word with the last report does not, and the word `[0, 0]` from `0` with its last report
settles that it ends in `3` while its reports do not.
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention.RivalLogs

/-- Operations `0`, `1`, `2` on six states, each defined at some states only. -/
def act (q : Fin 6) (o : Fin 3) : Option (Fin 6) :=
  (![![some 1, some 2, none], ![some 3, some 2, some 0], ![some 4, none, some 1],
    ![some 3, some 5, none], ![some 4, some 5, some 1], ![some 2, none, some 0]] : Fin 6 → Fin 3 → _) q o

/-- The report. -/
def high : Fin 6 → Bool := ![false, false, true, false, true, true]

/-- The reports after each initial part of `w`, the empty one and `w` included. -/
def reports (q : Fin 6) (w : List (Fin 3)) : List (Option Bool) := w.inits.map fun v => (v.foldlM act q).map high

theorem logs_incomparable :
    ((∀ q < 4, ∀ w, reports q w = reports 2 [2] → w.foldlM act q = some 1) ∧
      ∃ q < 4, ([2].foldlM act q).map high = ([2].foldlM act 2).map high ∧ [2].foldlM act q = some 0) ∧
    (∀ q < 4, ([0, 0].foldlM act q).map high = ([0, 0].foldlM act 0).map high → [0, 0].foldlM act q = some 3) ∧
      ∃ q < 4, ∃ w, reports q w = reports 0 [0, 0] ∧ w.foldlM act q = some 0 := by
  refine ⟨⟨fun q hq w h => ?_, 1, by decide⟩, by decide, 0, by decide, [0, 2], by decide⟩
  obtain ⟨o, rfl⟩ : ∃ o, w = [o] := List.length_eq_one_iff.1 (by simpa [reports] using congrArg List.length h)
  revert q o; decide

end Cascade.Observation.Retention.RivalLogs
