import Mathlib
import Research.B067.Persistence

/-!
# B067 Part 2 — the wall example

Histories `H = Fin 3 → Bool` (`true` = wet; indices 0, 1, 2 = Mon, Tue, Wed). `changes h` counts
the `i ∈ {0, 1}` with `h i ≠ h (i+1)`. A report has a source and an optional content
`(day, value)`; a report with no content (a withdrawn report) keeps its place in the delivery
log but is violated by no history. Fault costs: logger 3, inspection 5.

Two cost rules on a delivery log:
* `perSource d xs h = d * changes h + Σ` over distinct sources with a violated report of the
  source cost;
* `transmission d xs h = d * changes h + Σ` over maximal contiguous runs of reports from one
  logger (each inspection report its own run) containing a violated report, of the run's cost.

Everything concrete is checked by `decide` (no `native_decide`).
-/

namespace B067.Wall

open B067.Persistence

/-- Histories: wet (`true`) or dry on Mon, Tue, Wed. -/
abbrev H := Fin 3 → Bool

/-- Sources: two loggers and two inspections. -/
inductive Src | L1 | L2 | I | I2
  deriving DecidableEq, Repr

/-- Loggers (their consecutive reports may form one transmission run). -/
def Src.isLogger : Src → Bool
  | .L1 => true | .L2 => true | _ => false

/-- Fault cost: logger 3, inspection 5. -/
def Src.cost : Src → ℕ
  | .L1 => 3 | .L2 => 3 | .I => 5 | .I2 => 5

/-- A delivered report: a source and an optional content `(day, value)`. -/
structure Report where
  src : Src
  content : Option (Fin 3 × Bool)
  deriving DecidableEq, Repr

/-- `r` is violated by `h`: it has content and `h` disagrees with it. -/
def Report.viol (r : Report) (h : H) : Bool :=
  match r.content with
  | none => false
  | some (d, v) => h d != v

/-- Withdraw the content, keep the delivery occurrence. -/
def Report.withdraw (r : Report) : Report := { r with content := none }

@[simp] lemma Report.viol_withdraw (r : Report) (h : H) : r.withdraw.viol h = false := rfl

/-- Withdraw the content of the entry at position `i` (the entry stays in the log). -/
def withdrawAt : ℕ → List Report → List Report
  | _, [] => []
  | 0, r :: rs => r.withdraw :: rs
  | n + 1, r :: rs => r :: withdrawAt n rs

/-- Delete the entry at position `i`. -/
def deleteAt : ℕ → List Report → List Report
  | _, [] => []
  | 0, _ :: rs => rs
  | n + 1, r :: rs => r :: deleteAt n rs

lemma length_withdrawAt (i : ℕ) (xs : List Report) : (withdrawAt i xs).length = xs.length := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons r rs ih => cases i <;> simp [withdrawAt, Report.withdraw, ih]

-- The reports of the brief.
def A : Report := ⟨.L1, some (0, true)⟩
def B : Report := ⟨.L1, some (1, true)⟩
def C : Report := ⟨.I, some (2, false)⟩
def A' : Report := ⟨.L2, some (0, true)⟩
def X : Report := ⟨.I2, some (2, false)⟩

-- Named histories.
def DDD : H := ![false, false, false]
def WWD : H := ![true, true, false]
def WWW : H := ![true, true, true]

/-- Number of day-to-day changes. -/
def changes (h : H) : ℕ := (if h 0 != h 1 then 1 else 0) + (if h 1 != h 2 then 1 else 0)

/-! ## The per-source rule -/

/-- Fault penalty, per source: each distinct source with a violated report is charged once. -/
def perSourcePen (xs : List Report) (h : H) : ℕ :=
  (((xs.filter (·.viol h)).map (·.src)).dedup.map Src.cost).sum

def perSource (d : ℕ) (xs : List Report) (h : H) : ℕ := d * changes h + perSourcePen xs h

/-! ## The transmission rule -/

/-- Two adjacent reports are in one run iff they come from the same logger. -/
def sameRun (a b : Report) : Bool := a.src == b.src && a.src.isLogger

/-- Maximal contiguous runs. -/
def runs (xs : List Report) : List (List Report) := xs.splitBy sameRun

/-- Cost of a run: the cost of its source. -/
def runCost (run : List Report) : ℕ := (run.head?.map (·.src.cost)).getD 0

/-- Fault penalty, per run: each run containing a violated report is charged once. -/
def transPen (xs : List Report) (h : H) : ℕ :=
  (((runs xs).filter (fun run => run.any (·.viol h))).map runCost).sum

def transmission (d : ℕ) (xs : List Report) (h : H) : ℕ := d * changes h + transPen xs h

/-- Present answer on Wednesday. -/
def wed (h : H) : Bool := h 2

/-! ## (2a) The table, under transmission -/

lemma runs_CAB : runs [C, A, B] = [[C], [A, B]] := by decide
lemma runs_ACB : runs [A, C, B] = [[A], [C], [B]] := by decide

theorem table_CAB (d : ℕ) :
    transmission d [C, A, B] DDD = 3 ∧ transmission d [C, A, B] WWD = d ∧
      transmission d [C, A, B] WWW = 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [transmission] <;>
    [rw [show changes DDD = 0 by decide, show transPen [C, A, B] DDD = 3 by decide];
     rw [show changes WWD = 1 by decide, show transPen [C, A, B] WWD = 0 by decide];
     rw [show changes WWW = 0 by decide, show transPen [C, A, B] WWW = 5 by decide]] <;> simp

theorem table_ACB (d : ℕ) :
    transmission d [A, C, B] DDD = 6 ∧ transmission d [A, C, B] WWD = d ∧
      transmission d [A, C, B] WWW = 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [transmission] <;>
    [rw [show changes DDD = 0 by decide, show transPen [A, C, B] DDD = 6 by decide];
     rw [show changes WWD = 1 by decide, show transPen [A, C, B] WWD = 0 by decide];
     rw [show changes WWW = 0 by decide, show transPen [A, C, B] WWW = 5 by decide]] <;> simp

/-- Best sets for `C, A, B` under transmission, `d = 2, …, 6`. -/
theorem best_CAB :
    bestF (transmission 2 [C, A, B]) = {WWD} ∧
    bestF (transmission 3 [C, A, B]) = {DDD, WWD} ∧
    bestF (transmission 4 [C, A, B]) = {DDD} ∧
    bestF (transmission 5 [C, A, B]) = {DDD} ∧
    bestF (transmission 6 [C, A, B]) = {DDD} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Best sets for `A, C, B` under transmission, `d = 2, …, 6`. -/
theorem best_ACB :
    bestF (transmission 2 [A, C, B]) = {WWD} ∧
    bestF (transmission 3 [A, C, B]) = {WWD} ∧
    bestF (transmission 4 [A, C, B]) = {WWD} ∧
    bestF (transmission 5 [A, C, B]) = {WWD, WWW} ∧
    bestF (transmission 6 [A, C, B]) = {WWW} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Wednesday answers: the order of delivery changes the present answer at `d = 3, 4, 5, 6`. -/
theorem wed_CAB_ACB :
    (bestF (transmission 2 [C, A, B])).image wed = {false} ∧
    (bestF (transmission 2 [A, C, B])).image wed = {false} ∧
    (bestF (transmission 3 [C, A, B])).image wed = {false} ∧
    (bestF (transmission 4 [C, A, B])).image wed = {false} ∧
    (bestF (transmission 5 [A, C, B])).image wed = {false, true} ∧
    (bestF (transmission 6 [C, A, B])).image wed = {false} ∧
    (bestF (transmission 6 [A, C, B])).image wed = {true} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- At `d = 6` the two delivery orders of the same three reports give opposite Wednesday answers
(as sets of answers of the minimisers, `ans` of Part 1). -/
theorem order_matters_d6 :
    ans wed (transmission 6 [C, A, B]) = {false} ∧ ans wed (transmission 6 [A, C, B]) = {true} := by
  rw [ans_eq_image, ans_eq_image]
  exact ⟨by rw [(wed_CAB_ACB.2.2.2.2.2.1)]; simp, by rw [(wed_CAB_ACB.2.2.2.2.2.2)]; simp⟩

/-! ## (2b) Forgetting witness, per-source rule -/

/-- `[A, C]` and `[A', C]` have the same per-source cost at every history, for every `d`. -/
theorem perSource_AC_eq (d : ℕ) : perSource d [A, C] = perSource d [A', C] := by
  funext h
  simp only [perSource]
  congr 1
  revert h
  decide

/-- After appending `B` they differ at `DDD` (for every `d`). -/
theorem perSource_ACB_ne (d : ℕ) : perSource d [A, C, B] DDD ≠ perSource d [A', C, B] DDD := by
  simp only [perSource, show perSourcePen [A, C, B] DDD = 3 by decide,
    show perSourcePen [A', C, B] DDD = 6 by decide]
  omega

/-- At `d = 6` the Wednesday answers after appending `B` differ: dry versus wet. -/
theorem wed_after_B_d6 :
    (bestF (perSource 6 [A, C, B])).image wed = {false} ∧
      (bestF (perSource 6 [A', C, B])).image wed = {true} := by
  constructor <;> decide

/-- **No exact update from costs.** There is no rule computing the per-source cost after a new
report from the cost before it and the report (any `d`). -/
theorem no_exact_update_from_costs (d : ℕ) :
    ¬ ∃ U : (H → ℕ) → Report → (H → ℕ),
      ∀ xs r, perSource d (xs ++ [r]) = U (perSource d xs) r := by
  rintro ⟨U, hU⟩
  have h1 := hU [A, C] B
  have h2 := hU [A', C] B
  rw [perSource_AC_eq d, ← h2] at h1
  exact perSource_ACB_ne d (congrFun h1 DDD)

/-- **No answer-exact update from costs.** Even asking only that the present Wednesday answers be
right: no rule from (cost before, report) to a cost whose minimisers give the right answer
(`d = 6`). -/
theorem no_answer_exact_update_from_costs :
    ¬ ∃ U : (H → ℕ) → Report → (H → ℕ),
      ∀ xs r, ans wed (perSource 6 (xs ++ [r])) = ans wed (U (perSource 6 xs) r) := by
  rintro ⟨U, hU⟩
  have h1 := hU [A, C] B
  have h2 := hU [A', C] B
  rw [perSource_AC_eq 6, ← h2, ans_eq_image, ans_eq_image] at h1
  have e1 : ([A, C] ++ [B] : List Report) = [A, C, B] := rfl
  have e2 : ([A', C] ++ [B] : List Report) = [A', C, B] := rfl
  rw [e1, e2, wed_after_B_d6.1, wed_after_B_d6.2] at h1
  simp at h1

/-! ## (2c) Withdrawal versus deletion, transmission rule -/

/-- Withdrawing `C` (position 1) in `A, C, B, X` keeps its occurrence. -/
lemma withdrawAt_ACBX : withdrawAt 1 [A, C, B, X] = [A, C.withdraw, B, X] := rfl
/-- Deleting it gives `A, B, X`. -/
lemma deleteAt_ACBX : deleteAt 1 [A, C, B, X] = [A, B, X] := rfl

lemma runs_withdrawn : runs [A, C.withdraw, B, X] = [[A], [C.withdraw], [B], [X]] := by decide
lemma runs_deleted : runs [A, B, X] = [[A, B], [X]] := by decide

theorem withdraw_costs :
    transmission 6 (withdrawAt 1 [A, C, B, X]) DDD = 6 ∧
    transmission 6 (withdrawAt 1 [A, C, B, X]) WWD = 6 ∧
    transmission 6 (withdrawAt 1 [A, C, B, X]) WWW = 5 ∧
    transmission 6 (deleteAt 1 [A, C, B, X]) DDD = 3 ∧
    transmission 6 (deleteAt 1 [A, C, B, X]) WWD = 6 ∧
    transmission 6 (deleteAt 1 [A, C, B, X]) WWW = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Withdrawal is not deletion** under the transmission rule: the Wednesday answer is wet after
withdrawing `C`'s content and dry after deleting `C`. -/
theorem withdraw_vs_delete :
    (bestF (transmission 6 (withdrawAt 1 [A, C, B, X]))).image wed = {true} ∧
      (bestF (transmission 6 (deleteAt 1 [A, C, B, X]))).image wed = {false} := by
  constructor <;> decide

/-- Under the per-source rule, withdrawal and deletion are indistinguishable (every log, every
position, every history): a contentless entry contributes nothing and separates nothing. -/
theorem perSource_withdraw_eq_delete (d i : ℕ) (xs : List Report) :
    perSource d (withdrawAt i xs) = perSource d (deleteAt i xs) := by
  funext h
  have key : ∀ i (xs : List Report), (withdrawAt i xs).filter (·.viol h) =
      (deleteAt i xs).filter (·.viol h) := by
    intro i xs
    induction xs generalizing i with
    | nil => cases i <;> rfl
    | cons r rs ih =>
      cases i with
      | zero => simp [withdrawAt, deleteAt]
      | succ n =>
        simp only [withdrawAt, deleteAt, List.filter_cons]
        rw [ih n]
  simp only [perSource, perSourcePen, key]

end B067.Wall
