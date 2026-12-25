import Cascade.Observation
import Mathlib
import CascadeMemory.Histories.Records.Retention

/-!
# Clearing reads: settling versus the value of an unperformed act

A controller state is a pair `(a, b) : Bool × Bool` (flag of pump A, flag of pump B).
`read X` returns the flag of `X` and leaves the state `(false, false)`.

1. `read B` settles `b` at every state, yet the value of `read B` is not a function of the
   record `(act, reading, post-state)` left by an actual `read A` (`settles_but_value_not_recorded`).
2. Under the ground `a = b` on the *initial* state it is (`ground_restores_value_determined`); that ground
   commutes with the step (`GroundStep.filt_step`). The same sentence admitted about the *post*-state is vacuous
   after a clearing read (`post_ground_vacuous`), and gives the opposite value after a read that sets the flag of A
   (`set_post_vs_original`).
3. A roster names A, an audit names B, and the first report to arrive triggers the one reading. The order of arrival
   decides which flag is settled, though, under any policy that gives the audit precedence, it does not change the
   reconciled answer (`order_changes_evidence_not_reconciliation`).
4. When the roster is lost, that the act followed it is refuted by the log and an accurate independent report of the
   roster exactly when the logged act differs from the report (`exists_followed_accurate_iff`). Without the accuracy no
   log and report refute it (`report_alone_untestable`).
-/

namespace Cascade.Inquiry.DisturbingTests.ClearingReads

open Observation (Resolves)

/-! ### The model -/

/-- Controller state: (flag of A, flag of B). -/
abbrev St := Bool × Bool

inductive Pump | A | B
  deriving DecidableEq, Repr

/-- The flag of a pump. -/
def flag : Pump → St → Bool
  | .A, s => s.1
  | .B, s => s.2

/-- Effect of a clearing read: both flags cleared. -/
def eff (_ : Pump) (_ : St) : St := (false, false)

/-- The record the actual inquiry leaves: performed act, reading, post-state. -/
abbrev Rec := Pump × Bool × St

def record (p : Pump) (s : St) : Rec := (p, flag p s, eff p s)

/-- The counterfactual value of `read B` at the initial state. -/
def valB (s : St) : Bool := flag .B s

theorem twins_under_readA :
    record .A (true, false) = record .A (true, true) ∧ valB (true, false) ≠ valB (true, true) := by
  decide

theorem settles_but_value_not_recorded :
    Resolves Set.univ (record .B) valB ∧ ¬ Resolves Set.univ (record .A) valB :=
  ⟨fun s _ t _ h => congrArg (·.2.1) h, fun h => twins_under_readA.2 (h _ trivial _ trivial twins_under_readA.1)⟩

/-! ### An independent ground about the initial state -/

/-- The ground `a = b`. -/
def Gab : Set St := {s | s.1 = s.2}

theorem ground_restores_value :
    ∀ s : St, s ∈ Gab → (record .A s).2.1 = valB s := by
  rintro ⟨a, b⟩ (h : a = b); subst h; rfl

theorem ground_restores_value_determined : Resolves Gab (record .A) valB := fun s hs t ht h => by
  rw [← ground_restores_value s hs, ← ground_restores_value t ht, h]

/-! #### Relations, steps and grounds

A relation `H` pairs originals with current states; admitting a ground about the original is `Histories.Records.adm`. -/

end Cascade.Inquiry.DisturbingTests.ClearingReads

namespace Cascade.Inquiry.DisturbingTests.GroundStep

variable {F X Y : Type*} (r : X → Y) (T : X → X)

/-- Perform the test with reading `r` and effect `T`, and observe `y`. -/
def step (y : Y) (H : Set (F × X)) : Set (F × X) :=
  {p | ∃ q ∈ H, r q.2 = y ∧ p = (q.1, T q.2)}

theorem filt_step (G : Set F) (y : Y) (H : Set (F × X)) :
    Histories.Records.adm G (step r T y H) = step r T y (Histories.Records.adm G H) := by
  ext p
  simp only [Histories.Records.adm, step, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨q, hq, hy, rfl⟩, hG⟩
    exact ⟨q, ⟨hq, hG⟩, hy, rfl⟩
  · rintro ⟨q, ⟨hq, hG⟩, hy, rfl⟩
    exact ⟨⟨q, hq, hy, rfl⟩, hG⟩

/-- Admit a ground about the *current* state (second coordinate). -/
def filtCur (G : Set X) (H : Set (F × X)) : Set (F × X) := {p | p ∈ H ∧ p.2 ∈ G}

end Cascade.Inquiry.DisturbingTests.GroundStep

namespace Cascade.Inquiry.DisturbingTests.ClearingReads

open GroundStep

/-- Initial knowledge: the diagonal (original = current). -/
def H0 : Set (St × St) := {p | p.1 = p.2}

/-- Knowledge after the actual `read A` with reading `y`. -/
def afterA (y : Bool) : Set (St × St) := step (flag .A) (eff .A) y H0

theorem ground_determines_b (y : Bool) : ∀ p ∈ Histories.Records.adm Gab (afterA y), p.1.2 = y := by
  rintro p ⟨⟨q, hq, hy, rfl⟩, hG⟩
  simp only [H0, Set.mem_ofPred_eq] at hq
  simp only [Gab, Set.mem_ofPred_eq] at hG
  simp only [flag] at hy
  rw [← hG, hq, hy]

theorem b_open_without_ground (y : Bool) :
    ((y, false), (false, false)) ∈ afterA y ∧ ((y, true), (false, false)) ∈ afterA y :=
  ⟨⟨((y, false), (y, false)), rfl, rfl, rfl⟩, ⟨((y, true), (y, true)), rfl, rfl, rfl⟩⟩

theorem post_ground_vacuous (y : Bool) : filtCur Gab (afterA y) = afterA y := by
  ext p
  simp only [filtCur, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  rintro ⟨q, _, _, rfl⟩
  simp [eff, Gab]

theorem post_ground_not_commute (y : Bool) :
    filtCur Gab (afterA y) ≠ step (flag .A) (eff .A) y (filtCur Gab H0) := by
  intro h
  have hmem : ((y, !y), (false, false)) ∈ filtCur Gab (afterA y) := by
    rw [post_ground_vacuous]; exact ⟨((y, !y), (y, !y)), rfl, rfl, rfl⟩
  rw [h] at hmem
  obtain ⟨q, ⟨hq, hG⟩, _, he⟩ := hmem
  simp only [H0, Set.mem_ofPred_eq] at hq
  simp only [Gab, Set.mem_ofPred_eq] at hG
  have h1 : q.1 = (y, !y) := (Prod.mk.inj he).1.symm
  rw [hq] at h1
  rw [h1] at hG
  cases y <;> exact absurd hG (by decide)

/-- A *setting* read of A: flag A latched to `true`, B untouched. -/
def effSet (s : St) : St := (true, s.2)

theorem set_post_vs_original :
    (∀ p ∈ Histories.Records.adm Gab (step (flag .A) effSet false H0), p.1.2 = false) ∧
    (∀ p ∈ filtCur Gab (step (flag .A) effSet false H0), p.1.2 = true) ∧
    ((false, false), (true, false)) ∈ Histories.Records.adm Gab (step (flag .A) effSet false H0) ∧
    ((false, true), (true, true)) ∈ filtCur Gab (step (flag .A) effSet false H0) ∧
    Histories.Records.adm Gab (step (flag .A) effSet false H0) =
      step (flag .A) effSet false (Histories.Records.adm Gab H0) := by
  refine ⟨?_, ?_, ⟨⟨((false, false), (false, false)), rfl, rfl, rfl⟩, rfl⟩,
    ⟨⟨((false, true), (false, true)), rfl, rfl, rfl⟩, rfl⟩, filt_step _ _ _ _ _⟩
  · rintro p ⟨⟨q, hq, hy, rfl⟩, hG⟩
    simp only [H0, Set.mem_ofPred_eq] at hq
    simp only [Gab, Set.mem_ofPred_eq] at hG
    simp only [flag] at hy
    rw [← hG, hq, hy]
  · rintro p ⟨⟨q, hq, _, rfl⟩, hG⟩
    simp only [H0, Set.mem_ofPred_eq] at hq
    simp only [Gab, Set.mem_ofPred_eq, effSet] at hG
    simp only [hq, ← hG]

/-! ### Order of learning with a single triggered reading -/

inductive Order | rosterFirst | auditFirst
  deriving DecidableEq, Repr

/-- The roster names A; the audit names B. -/
def rosterSays : Pump := .A
def auditSays : Pump := .B

/-- The first report to arrive triggers the one reading. -/
def triggered : Order → Pump
  | .rosterFirst => rosterSays
  | .auditFirst => auditSays

/-- What is recorded of the inquiry in order `o` from initial state `s`. -/
def evidence (o : Order) (s : St) : Rec := record (triggered o) s

/-- A reconciliation policy (possibly order-sensitive) gives audit precedence. -/
def AuditPrecedence (rec : Order → Option Pump → Option Pump → Option Pump) : Prop :=
  ∀ o r x, rec o r (some x) = some x

theorem order_changes_evidence_not_reconciliation
    (rec : Order → Option Pump → Option Pump → Option Pump) (hrec : AuditPrecedence rec) :
    rec .rosterFirst (some rosterSays) (some auditSays) = some .B ∧
    rec .auditFirst (some rosterSays) (some auditSays) = some .B ∧
    (∀ o, rec o none (some auditSays) = some .B) ∧
    (∀ s t, evidence .auditFirst s = evidence .auditFirst t → s.2 = t.2) ∧
    (∀ s t, evidence .rosterFirst s = evidence .rosterFirst t → s.1 = t.1) ∧
    (evidence .rosterFirst (true, false) = evidence .rosterFirst (true, true) ∧
      (true, false).2 ≠ (true, true).2) := by
  refine ⟨hrec _ _ _, hrec _ _ _, fun _ => hrec _ _ _, by decide, by decide, by decide⟩

/-! ### A lost roster -/

/-- A world: the roster, the act the inspector performed, the initial state, and an
independently produced report of the roster. -/
structure World where
  roster : Pump
  act : Pump
  init : St
  report : Pump

/-- The log: the record of the performed act. -/
def log (w : ClearingReads.World) : Rec := record w.act w.init

/-- "The inspector followed the rule." -/
def FollowedRule (w : ClearingReads.World) : Prop := w.act = w.roster

/-- "The independent report is accurate." -/
def ReportAccurate (w : ClearingReads.World) : Prop := w.report = w.roster

theorem exists_followed_accurate_iff (w : ClearingReads.World) :
    (∃ w' : ClearingReads.World, FollowedRule w' ∧ ReportAccurate w' ∧ (log w', w'.report) = (log w, w.report)) ↔
      (log w).1 = w.report := by
  constructor
  · rintro ⟨⟨r, a, s, p⟩, h1, h2, h⟩
    simp only [FollowedRule, ReportAccurate, log, record, Prod.mk.injEq] at *
    rw [← h.1.1, h1, ← h2, h.2]
  · exact fun h => ⟨⟨w.act, w.act, w.init, w.report⟩, rfl, h.symm, rfl⟩

theorem report_alone_untestable :
    ∀ w : ClearingReads.World, ∃ w' : ClearingReads.World, FollowedRule w' ∧ (log w', w'.report) = (log w, w.report) :=
  fun w => ⟨⟨w.act, w.act, w.init, w.report⟩, rfl, rfl⟩

theorem accuracy_alone_untestable (w : ClearingReads.World) :
    ∃ w' : ClearingReads.World, ReportAccurate w' ∧ (log w', w'.report) = (log w, w.report) :=
  ⟨⟨w.report, w.act, w.init, w.report⟩, rfl, rfl⟩

end Cascade.Inquiry.DisturbingTests.ClearingReads
