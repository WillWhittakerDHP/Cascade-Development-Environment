import Mathlib
import Research.B067.Wall
import Research.B067.Ledger

/-!
# B067 — the wall example read through the fault ledger

* `perSource_eq_pcost`: Part 2's per-source rule is Part 3's `pcost` with base `d * changes`,
  source costs `Src.cost` and each report labelled by its own source (all logs, all `d`).
* `ledger_AC_ne`: the ledgers of `[A, C]` and `[A', C]` differ (at `DDD` with only `L1` charged),
  although their costs agree (`Wall.perSource_AC_eq`): the ledger keeps exactly what the cost
  forgot.
* `perSource_order_invisible`: under the per-source rule, the delivery order never matters (from
  `ledger_perm`), in contrast with the transmission rule (`Wall.order_matters_d6`).
* `transmission_eq_labelled`: on the logs of the brief, the transmission rule is `pcost` of the
  reports labelled by (run index, source), checked by `decide` for every history. This is checked
  on these logs only, not proved for all logs.
-/

namespace B067.WallLedger

open B067.Wall B067.Ledger

/-- Label a report by its own source. -/
def toL (r : Report) : LReport H Src := ⟨r.src, r.viol⟩

theorem perSource_eq_pcost (d : ℕ) (xs : List Report) :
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

theorem perSource_order_invisible (d : ℕ) {xs ys : List Report} (hp : xs.Perm ys) :
    perSource d xs = perSource d ys := by
  rw [perSource_eq_pcost, perSource_eq_pcost]
  exact pcost_eq_of_ledger_eq _ _ (ledger_perm _ _ (hp.map toL))

/-- Label reports by (run index, source). -/
def labelRuns : List (List Report) → ℕ → List (LReport H (ℕ × Src))
  | [], _ => []
  | run :: rest, n => run.map (fun r => ⟨(n, r.src), r.viol⟩) ++ labelRuns rest (n + 1)

def labelled (xs : List Report) : List (LReport H (ℕ × Src)) := labelRuns (runs xs) 0

theorem transmission_eq_labelled (d : ℕ) :
    ∀ xs ∈ ([[C, A, B], [A, C, B], withdrawAt 1 [A, C, B, X], deleteAt 1 [A, C, B, X]] :
        List (List Report)),
      transmission d xs = pcost (fun h => d * changes h) (fun p => p.2.cost) (labelled xs) := by
  intro xs hxs
  funext h
  simp only [transmission, pcost]
  congr 1
  revert h
  revert xs
  decide

end B067.WallLedger
