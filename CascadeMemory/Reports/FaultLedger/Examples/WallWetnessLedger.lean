import Mathlib
import CascadeMemory.Reports.FaultLedger.Examples.WallWetness
import CascadeMemory.Reports.FaultLedger.Ledger

/-!
# The per-source and transmission rules as costs of the fault ledger

* `perSource_eq_pcost`: the rule `perSource` is `pcost` with base `d * changes`,
  source costs `Src.cost` and each report labelled by its own source (all logs, all `d`).
* `ledger_AC_ne`: the ledgers of `[A, C]` and `[A', C]` differ (at `DDD` with only `L1` charged),
  although their costs agree (`WallWetness.perSource_AC_eq`): the ledger keeps which source is charged,
  and the cost does not.
* `perSource_order_invisible`: under the per-source rule the cost does not depend on the delivery order; under the
  transmission rule it can (`WallWetness.order_matters_d6`).
* `labelRuns`, `labelled`: reports labelled by (run index, source).  The transmission rule is
  `pcost` of the labelled reports, in every log (`TransmissionRule.transmission_eq_pcost_labelled`).
-/

namespace Cascade.Reports.FaultLedger.Examples.WallWetnessLedger

open WallWetness FaultLedger

/-- Label a report by its own source. -/
def toL (r : WallWetness.Report) : LReport H Src := ⟨r.src, r.viol⟩

theorem perSource_eq_pcost (d : ℕ) (xs : List WallWetness.Report) :
    perSource d xs = pcost (fun h => d * changes h) Src.cost (xs.map toL) := by
  funext h
  simp only [perSource, pcost, perSourcePen, violSrc]
  congr 1
  have : ((xs.map toL).filter (·.viol h)).map (·.src) = (xs.filter (·.viol h)).map (·.src) := by
    induction xs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases hv : r.viol h = true
      · simp only [toL, hv, ite_true, List.map_cons]; rw [← ih]
      · simp only [toL, hv]; exact ih
  rw [this]
  rfl

theorem ledger_AC_ne (d : ℕ) :
    ledger (fun h => d * changes h) Src.cost ([A, C].map toL) (DDD, {Src.L1}) ≠
      ledger (fun h => d * changes h) Src.cost ([A', C].map toL) (DDD, {Src.L1}) := by
  have h1 : (∀ r ∈ [A, C].map toL, Covers ({Src.L1} : Finset Src) DDD r) := by decide
  have h2 : ¬ (∀ r ∈ [A', C].map toL, Covers ({Src.L1} : Finset Src) DDD r) := by decide
  unfold ledger
  rw [ite_eq_left h1, ite_eq_right h2]
  exact WithTop.coe_ne_top

theorem perSource_order_invisible (d : ℕ) {xs ys : List WallWetness.Report} (hp : xs.Perm ys) :
    perSource d xs = perSource d ys := by
  rw [perSource_eq_pcost, perSource_eq_pcost]
  exact pcost_eq_of_ledger_eq _ _ (ledger_perm _ _ (hp.map toL))

/-- Label reports by (run index, source). -/
def labelRuns : List (List WallWetness.Report) → ℕ → List (LReport H (ℕ × Src))
  | [], _ => []
  | run :: rest, n => run.map (fun r => ⟨(n, r.src), r.viol⟩) ++ labelRuns rest (n + 1)

def labelled (xs : List WallWetness.Report) : List (LReport H (ℕ × Src)) := labelRuns (runs xs) 0

end Cascade.Reports.FaultLedger.Examples.WallWetnessLedger
