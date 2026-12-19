import Mathlib
import Research.B027.HistoryRecords

/-!
# Clearing reads: settling versus the value of an unperformed act (B049)

A controller state is a pair `(a, b) : Bool × Bool` (flag of pump A, flag of pump B).
`read X` returns the flag of `X` and leaves the state `(false, false)`.
A roster names a pump; the rule is: read the flag of the pump the roster names.

1. `read B` settles `b` at every state, yet the value of `read B` is not a function of the
   record `(act, reading, post-state)` left by the actual `read A`.
2. Under the ground `a = b` on the *initial* state it is; that ground commutes with the step
   (an instance of `GroundStep.filt_step`, first proved by B039's critic at exp:75654b7b and
   defined only here now). The same sentence
   admitted about the *post*-state is vacuous after a clearing read, and gives the opposite
   value after a setting read.
3. Order of learning with one triggered reading.
4. Lost roster: recoverable under "followed the rule", which the log alone cannot refute;
   an accurate independent record of the roster makes it refutable.
-/

namespace ClearingRead

/-! ### Determination of one function by another (general) -/

/-- `g` is a function of `f` on the family `P`. -/
def DeterminedOn {S R Z : Type*} (P : S → Prop) (f : S → R) (g : S → Z) : Prop :=
  ∃ h : R → Z, ∀ s, P s → h (f s) = g s

theorem determinedOn_iff {S R Z : Type*} [Nonempty Z] (P : S → Prop) (f : S → R) (g : S → Z) :
    DeterminedOn P f g ↔ ∀ s t, P s → P t → f s = f t → g s = g t := by
  classical
  constructor
  · rintro ⟨h, hh⟩ s t hs ht hst
    rw [← hh s hs, ← hh t ht, hst]
  · intro H
    refine ⟨fun r => if hr : ∃ s, P s ∧ f s = r then g hr.choose else Classical.arbitrary Z, ?_⟩
    intro s hs
    have hr : ∃ s', P s' ∧ f s' = f s := ⟨s, hs, rfl⟩
    simp only [hr, dite_true]
    exact H _ _ hr.choose_spec.1 hs hr.choose_spec.2

/-- Twins obstruction: two members of the family with the same `f` and different `g`. -/
theorem not_determinedOn_of_twins {S R Z : Type*} (P : S → Prop) (f : S → R) (g : S → Z)
    (s t : S) (hs : P s) (ht : P t) (hf : f s = f t) (hg : g s ≠ g t) :
    ¬ DeterminedOn P f g := by
  rintro ⟨h, hh⟩
  exact hg (by rw [← hh s hs, ← hh t ht, hf])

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

/-! ### Item 1 -/

/-- `read B` settles whether B ran: its record determines `b` at every state. -/
theorem readB_settles_b : ∀ s t : St, record .B s = record .B t → s.2 = t.2 := by decide

/-- Twins: `(true,false)` and `(true,true)` leave the same record under `read A`
(same act, same reading, same post-state) and differ on the value of `read B`. -/
theorem twins_under_readA :
    record .A (true, false) = record .A (true, true) ∧ valB (true, false) ≠ valB (true, true) := by
  decide

/-- **Item 1.** `read B` would settle `b` (its own record determines `b`, at every state), but
no function of the record actually left by `read A` equals the value of `read B`. -/
theorem settles_but_value_not_recorded :
    (∀ s t : St, record .B s = record .B t → s.2 = t.2) ∧
    DeterminedOn (fun _ => True) (record .B) valB ∧
    ¬ ∃ g : Rec → Bool, ∀ s : St, g (record .A s) = valB s := by
  refine ⟨readB_settles_b, ⟨fun r => r.2.1, fun s _ => by cases s; rfl⟩, ?_⟩
  rintro ⟨g, hg⟩
  exact not_determinedOn_of_twins (fun _ => True) (record .A) valB (true, false) (true, true)
    trivial trivial twins_under_readA.1 twins_under_readA.2 ⟨g, fun s _ => hg s⟩

/-! ### Item 2: an independent ground about the initial state -/

/-- The ground `a = b`. -/
def Gab : Set St := {s | s.1 = s.2}

/-- Under `a = b` on the initial state, the value of `read B` is a function of
(act `read A`, reading): namely the reading. -/
theorem ground_restores_value :
    ∀ s : St, s ∈ Gab → (record .A s).2.1 = valB s := by
  rintro ⟨a, b⟩ (h : a = b); subst h; rfl

theorem ground_restores_value_determined :
    DeterminedOn (· ∈ Gab) (record .A) valB :=
  ⟨fun r => r.2.1, ground_restores_value⟩

/-! #### Relations, steps and grounds

The step and its commutation with admitting a ground (`filt_step`) were first stated in
`GroundStep` of `Research/DestructiveSettlingCritique.lean` (exp:75654b7bc873f9501690e41116e6914528b55d4f,
tcfe7q6n item 1).  Their one definition is here; the critique imports this file.  Admitting a
ground is B027's `adm`. -/

namespace GroundStep

variable {F X Y : Type*} (r : X → Y) (T : X → X)

def step (y : Y) (H : Set (F × X)) : Set (F × X) :=
  {p | ∃ q ∈ H, r q.2 = y ∧ p = (q.1, T q.2)}


theorem filt_step (G : Set F) (y : Y) (H : Set (F × X)) :
    B027.HistoryRecords.adm G (step r T y H) = step r T y (B027.HistoryRecords.adm G H) := by
  ext p
  simp only [B027.HistoryRecords.adm, step, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨q, hq, hy, rfl⟩, hG⟩
    exact ⟨q, ⟨hq, hG⟩, hy, rfl⟩
  · rintro ⟨q, ⟨hq, hG⟩, hy, rfl⟩
    exact ⟨⟨q, hq, hy, rfl⟩, hG⟩

/-- New here: a ground about the *current* state (second coordinate). -/
def filtCur (G : Set X) (H : Set (F × X)) : Set (F × X) := {p | p ∈ H ∧ p.2 ∈ G}

end GroundStep

open GroundStep

/-- Initial knowledge: the diagonal (original = current). -/
def H0 : Set (St × St) := {p | p.1 = p.2}

/-- Knowledge after the actual `read A` with reading `y`. -/
def afterA (y : Bool) : Set (St × St) := step (flag .A) (eff .A) y H0

/-- **Item 2, survival.** The ground about the initial state may be admitted before or after the
clearing step with the same result (instance of `filt_step`). -/
theorem ground_survives_step (y : Bool) :
    B027.HistoryRecords.adm Gab (afterA y) = step (flag .A) (eff .A) y (B027.HistoryRecords.adm Gab H0) :=
  filt_step _ _ Gab y H0

/-- After admitting the ground, every compatible original has `b = y`: the value of `read B`
is fixed by the record. -/
theorem ground_determines_b (y : Bool) : ∀ p ∈ B027.HistoryRecords.adm Gab (afterA y), p.1.2 = y := by
  rintro p ⟨⟨q, hq, hy, rfl⟩, hG⟩
  simp only [H0, Set.mem_ofPred_eq] at hq
  simp only [Gab, Set.mem_ofPred_eq] at hG
  simp only [flag] at hy
  rw [← hG, hq, hy]

/-- Without the ground, after `read A` reading `true`, `b` is open. -/
theorem b_open_without_ground :
    ((true, false), (false, false)) ∈ afterA true ∧ ((true, true), (false, false)) ∈ afterA true :=
  ⟨⟨((true, false), (true, false)), rfl, rfl, rfl⟩, ⟨((true, true), (true, true)), rfl, rfl, rfl⟩⟩

/-- **Failure 1: the same sentence about the post-state, clearing read.** Every post-state of a
clearing read satisfies `a = b`, so admitting it is vacuous ... -/
theorem post_ground_vacuous (y : Bool) : filtCur Gab (afterA y) = afterA y := by
  ext p
  simp only [filtCur, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  rintro ⟨q, _, _, rfl⟩
  simp [eff, Gab]

/-- ... and it does not commute with the step: admitted before the step (where current =
original) it excludes `(true,false)`, admitted after it does not. -/
theorem post_ground_not_commute :
    filtCur Gab (afterA true) ≠ step (flag .A) (eff .A) true (filtCur Gab H0) := by
  intro h
  have hmem : ((true, false), (false, false)) ∈ filtCur Gab (afterA true) := by
    rw [post_ground_vacuous]; exact b_open_without_ground.1
  rw [h] at hmem
  obtain ⟨q, ⟨hq, hG⟩, _, he⟩ := hmem
  simp only [H0, Set.mem_ofPred_eq] at hq
  simp only [Gab, Set.mem_ofPred_eq] at hG
  have h1 : q.1 = (true, false) := (Prod.mk.inj he).1.symm
  rw [hq] at h1
  rw [h1] at hG
  exact absurd hG (by decide)

/-- A *setting* read of A: flag A latched to `true`, B untouched. -/
def effSet (s : St) : St := (true, s.2)

/-- The setting read changes the condition: `a = b` holds of `(false,false)` but not of its
post-state. -/
theorem set_breaks_ground : (false, false) ∈ Gab ∧ effSet (false, false) ∉ Gab := by
  simp [Gab, effSet]

/-- **Failure 2: setting read.** After `read A` (setting) reads `false`, the ground `a = b`
admitted about the original gives `b = false`; the same sentence admitted about the post-state
gives `b = true`. Both are non-empty, so the two transfers disagree on the value of `read B`. The
ground about the original still commutes with this step (`filt_step` holds for any effect). -/
theorem set_post_vs_original :
    (∀ p ∈ B027.HistoryRecords.adm Gab (step (flag .A) effSet false H0), p.1.2 = false) ∧
    (∀ p ∈ filtCur Gab (step (flag .A) effSet false H0), p.1.2 = true) ∧
    ((false, false), (true, false)) ∈ B027.HistoryRecords.adm Gab (step (flag .A) effSet false H0) ∧
    ((false, true), (true, true)) ∈ filtCur Gab (step (flag .A) effSet false H0) ∧
    B027.HistoryRecords.adm Gab (step (flag .A) effSet false H0) = step (flag .A) effSet false (B027.HistoryRecords.adm Gab H0) := by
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

/-! ### Item 3: order of learning with a single triggered reading -/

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

/-- **Item 3.** For every reconciliation policy giving the audit precedence: in both orders the
reconciled assignment is B; with the audit first the evidence settles `b`; with the roster first
the evidence settles `a` and leaves `b` open. -/
theorem order_changes_evidence_not_reconciliation
    (rec : Order → Option Pump → Option Pump → Option Pump) (hrec : AuditPrecedence rec) :
    rec .rosterFirst (some rosterSays) (some auditSays) = some .B ∧
    rec .auditFirst (some rosterSays) (some auditSays) = some .B ∧
    (∀ s t, evidence .auditFirst s = evidence .auditFirst t → s.2 = t.2) ∧
    (∀ s t, evidence .rosterFirst s = evidence .rosterFirst t → s.1 = t.1) ∧
    (evidence .rosterFirst (true, false) = evidence .rosterFirst (true, true) ∧
      (true, false).2 ≠ (true, true).2) := by
  refine ⟨hrec _ _ _, hrec _ _ _, by decide, by decide, by decide⟩

/-! ### Item 4: lost roster and the circle -/

/-- A world: the roster, the act the inspector performed, the initial state, and an
independently produced report of the roster. -/
structure World where
  roster : Pump
  act : Pump
  init : St
  report : Pump

/-- The log: the record of the performed act. -/
def log (w : World) : Rec := record w.act w.init

/-- "The inspector followed the rule." -/
def FollowedRule (w : World) : Prop := w.act = w.roster

/-- "The independent report is accurate." -/
def ReportAccurate (w : World) : Prop := w.report = w.roster

/-- Under the rule, the roster is recovered from the log. -/
theorem roster_recoverable (w : World) (h : FollowedRule w) : w.roster = (log w).1 := h.symm

/-- The log alone cannot refute the rule: every world's log is the log of a rule-following
world (indeed of one with the same initial state and report). -/
theorem rule_untestable_from_log :
    ∀ w : World, ∃ w' : World, FollowedRule w' ∧ log w' = log w :=
  fun w => ⟨⟨w.act, w.act, w.init, w.report⟩, rfl, rfl⟩

/-- With an accurate independent record of the roster, "followed the rule" becomes refutable:
the observation (log shows `read A`, report says B) is produced by no rule-following world with an
accurate report. -/
theorem rule_refutable_with_report :
    ∃ w : World, ∀ w' : World, FollowedRule w' → ReportAccurate w' →
      (log w', w'.report) ≠ (log w, w.report) := by
  refine ⟨⟨.B, .A, (false, false), .B⟩, ?_⟩
  rintro ⟨r, a, s, rep⟩ (hf : a = r) (ha : rep = r) h
  simp only [log, record, Prod.mk.injEq] at h
  obtain ⟨⟨h1, -⟩, h2⟩ := h
  subst hf ha
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- The refutation is of the conjunction: without the accuracy assumption on the report, the
pair (log, report) is again reproduced by a rule-following world. -/
theorem report_alone_untestable :
    ∀ w : World, ∃ w' : World, FollowedRule w' ∧ (log w', w'.report) = (log w, w.report) :=
  fun w => ⟨⟨w.act, w.act, w.init, w.report⟩, rfl, rfl⟩

end ClearingRead

#print axioms ClearingRead.settles_but_value_not_recorded
#print axioms ClearingRead.ground_restores_value_determined
#print axioms ClearingRead.ground_survives_step
#print axioms ClearingRead.ground_determines_b
#print axioms ClearingRead.post_ground_not_commute
#print axioms ClearingRead.set_post_vs_original
#print axioms ClearingRead.order_changes_evidence_not_reconciliation
#print axioms ClearingRead.rule_refutable_with_report
#print axioms ClearingRead.rule_untestable_from_log
#print axioms ClearingRead.determinedOn_iff
