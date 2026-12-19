import COMMISSIONS.«B3-A10».histories.Ladder
import COMMISSIONS.«B3-A10».histories.Clocks
import COMMISSIONS.«B3-A10».histories.Records
import COMMISSIONS.«B3-A10».histories.Revision

open CascadeResearch.Histories (proj_of_all)


/-!
# B3-A10 · Critic's probe

Independent critic's checks of the lead's histories modules.  Nothing here is adopted; it imports the
lead's modules (and through them locked N-r2 and Mathlib) and edits none of them.

* `Deadlock` — the "ladder" is not a ladder: blocking-equivalence in every context does not imply
  trace equivalence (`a.0` against `a.0 + a.b`).
* `ClockProbe` — the clock invariance principle needs neither closure hypothesis for "invariant ⇒
  settled", and without the identity the converse fails.
* `RecordsProbe` — the corroboration count depends on how coverage is attributed; with fallible
  sources, copy and independent report already differ in the present answer.
* `RevisionProbe` — dependence-closure withdrawal is union-distributive, so no `rests` relation can
  express alternative (disjunctive) support; an upheld objection spares its target's copy; withdrawal
  followed by re-admission does not reinstate dependents; admission and withdrawal do not commute on a
  reused token; a re-deriving correction coincides with withdraw-then-admit on the lead's example;
  `rebase` correction forgets unrelated evidence while token-wise correction keeps it; a law revision
  separates the lead's `Redundant` pair.
* `FormationProbe` — the abstract formation (`B3A08.Formation.Sys`) admits edges into inadmissible
  targets and hides per-input deadlock.
-/

set_option autoImplicit false

namespace CascadeResearch.Critic

/-! ## A. Blocking in every context does not give the same words -/

namespace Deadlock
open CascadeResearch.Histories

/-- `0 = a.0`, `1 = a.0 + a.b`, `2` dead, `3 = b.0`.  Labels `0 = a`, `1 = b`. -/
def S : LTS (Fin 4) (Fin 2) := ⟨fun x a y =>
  (x = 0 ∧ a = 0 ∧ y = 2) ∨ (x = 1 ∧ a = 0 ∧ y = 2) ∨ (x = 1 ∧ a = 0 ∧ y = 3) ∨
    (x = 3 ∧ a = 1 ∧ y = 2)⟩

theorem step2 {a : Fin 2} {y : Fin 4} : ¬ S.step 2 a y := by
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)

theorem run2 {w : List (Fin 2)} {z : Fin 4} (h : Run S 2 w z) : w = [] ∧ z = 2 := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hs _ => exact absurd hs step2

theorem run3 {w : List (Fin 2)} {z : Fin 4} (h : Run S 3 w z) :
    (w = [] ∧ z = 3) ∨ (w = [1] ∧ z = 2) := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hs hr =>
    rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · obtain ⟨rfl, rfl⟩ := run2 hr; exact Or.inr ⟨rfl, rfl⟩

theorem run0 {w : List (Fin 2)} {z : Fin 4} (h : Run S 0 w z) :
    (w = [] ∧ z = 0) ∨ (w = [0] ∧ z = 2) := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hs hr =>
    rcases hs with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨rfl, rfl⟩ := run2 hr; exact Or.inr ⟨rfl, rfl⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)

theorem run1 {w : List (Fin 2)} {z : Fin 4} (h : Run S 1 w z) :
    (w = [] ∧ z = 1) ∨ (w = [0] ∧ z = 2) ∨ (w = [0] ∧ z = 3) ∨ (w = [0, 1] ∧ z = 2) := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hs hr =>
    rcases hs with ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · obtain ⟨rfl, rfl⟩ := run2 hr; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rcases run3 hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact absurd h (by decide)

theorem sync_run {Y : Type} (E : LTS Y (Fin 2)) {x z : Fin 4} {e f : Y} {w : List (Fin 2)} :
    Run (sync S E full full) (x, e) w (z, f) ↔ Run S x w z ∧ Run E e w f := by
  rw [run_sync_iff, proj_of_all (full : Fin 2 → Prop) (w := w) (fun _ _ => trivial)]

theorem blocked_iff {Y : Type} (E : LTS Y (Fin 2)) (x : Fin 4) (f : Y) :
    Blocked S E (x, f) ↔ (∃ a g, E.step f a g) ∧ ∀ a y g, S.step x a y → ¬ E.step f a g := by
  unfold Blocked
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a y g hs he => h2 a (y, g) ((sync_full_step S E _ _ a).2 ⟨hs, he⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a q hs => by rw [sync_full_step] at hs; exact h2 a q.1 q.2 hs.1 hs.2⟩

theorem blocked01 {Y : Type} (E : LTS Y (Fin 2)) (e : Y) : Blocked S E (0, e) ↔ Blocked S E (1, e) := by
  rw [blocked_iff, blocked_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a y g hs he => ?_⟩
    rcases hs with ⟨h, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact h2 0 2 g (Or.inl ⟨rfl, rfl, rfl⟩) he
    · exact h2 0 2 g (Or.inl ⟨rfl, rfl, rfl⟩) he
    · exact absurd h (by decide)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a y g hs he => ?_⟩
    rcases hs with ⟨-, rfl, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h2 0 2 g (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) he
    all_goals exact absurd h (by decide)

/-- **`a.0` and `a.0 + a.b` can become blocked in exactly the same contexts.** -/
theorem blockEq01 : BlockEq S 0 1 := by
  intro Y E e
  constructor
  · rintro ⟨w, ⟨z, f⟩, hr, hb⟩
    obtain ⟨r1, r2⟩ := (sync_run E).1 hr
    rcases run0 r1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Run.nil_iff] at r2; subst r2
      exact ⟨[], (1, e), Run.nil _, (blocked01 E e).1 hb⟩
    · exact ⟨[0], (2, f), (sync_run E).2 ⟨Run.single (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), r2⟩, hb⟩
  · rintro ⟨w, ⟨z, f⟩, hr, hb⟩
    obtain ⟨r1, r2⟩ := (sync_run E).1 hr
    rcases run1 r1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Run.nil_iff] at r2; subst r2
      exact ⟨[], (0, e), Run.nil _, (blocked01 E e).2 hb⟩
    · exact ⟨[0], (2, f), (sync_run E).2 ⟨Run.single (Or.inl ⟨rfl, rfl, rfl⟩), r2⟩, hb⟩
    · refine ⟨[0], (2, f), (sync_run E).2 ⟨Run.single (Or.inl ⟨rfl, rfl, rfl⟩), r2⟩, ?_⟩
      rw [blocked_iff] at hb ⊢
      exact ⟨hb.1, fun a y g hs => absurd hs step2⟩
    · obtain ⟨f1, he1, hr1⟩ := Run.cons_iff.1 r2
      obtain ⟨f2, he2, hr2⟩ := Run.cons_iff.1 hr1
      rw [Run.nil_iff] at hr2; subst hr2
      refine ⟨[0], (2, f1), (sync_run E).2 ⟨Run.single (Or.inl ⟨rfl, rfl, rfl⟩), Run.single he1⟩, ?_⟩
      rw [blocked_iff]
      exact ⟨⟨1, f2, he2⟩, fun a y g hs => absurd hs step2⟩

/-- **…and they do not have the same words.**  So `BlockEq` is not above `TraceEq`; with the lead's
`Branching.trace_eq_not_block_eq` the two rungs are incomparable. -/
theorem blockEq_not_traceEq : BlockEq S 0 1 ∧ ¬ TraceEq S 0 1 := by
  refine ⟨blockEq01, fun h => ?_⟩
  have : [0, 1] ∈ Traces S 1 := ⟨2, Run.cons (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    (Run.single (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩
  rw [← h] at this
  obtain ⟨z, hz⟩ := this
  rcases run0 hz with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp at h1

end Deadlock

/-! ## B. The clock principle: what its hypotheses do -/

namespace ClockProbe
open CascadeResearch.Clocks Cascade.Sufficiency

/-- **Invariance gives settlement with no hypothesis on `G`** (neither identity nor closure). -/
theorem invariant_imp_settled {E T A : Type} (G : Set (T ≃ T)) (Q : (E → T) → A) [Nonempty A]
    (hinv : Invariant G Q) : ∃ Q' : (E → T) → A, SuffOn (cases G) (fun p => Q p.1) reading Q' := by
  classical
  refine ⟨fun c => if h : ∃ p ∈ cases G, reading p = c then Q (Classical.choose h).1
      else Classical.arbitrary A, fun p hp => ?_⟩
  have h : ∃ p' ∈ cases G, reading p' = reading p := ⟨p, hp, rfl⟩
  simp only [dif_pos h]
  obtain ⟨hp', he⟩ := Classical.choose_spec h
  have e1 : Q p.1 = Q (reading p) := (hinv p.1 p.2 hp).symm
  have e2 : Q (Classical.choose h).1 = Q (reading (Classical.choose h)) := (hinv _ _ hp').symm
  rw [e1, e2, he]

/-- A clock known to run exactly one unit ahead. -/
def ahead : Set (ℝ ≃ ℝ) := {shift 1}

/-- **Without the identity, settlement does not imply invariance**: the date is settled… -/
theorem date_settled_ahead : ∃ Q', SuffOn (cases (E := E3) ahead) (fun p => date p.1) reading Q' := by
  refine ⟨fun c => c 0 - 1, fun p hp => ?_⟩
  have h2 : p.2 = shift 1 := hp
  simp [reading, date, h2, shift]

/-- …but not invariant under the admissible re-grading. -/
theorem date_not_invariant_ahead : ¬ Invariant (E := E3) ahead date := by
  intro h
  have := h (fun _ => 0) (shift 1) rfl
  simp [date, shift] at this

end ClockProbe

/-! ## C. Records: coverage attribution and fallible corroboration -/

namespace RecordsProbe
open CascadeResearch.Records Cascade.Answer

/-- The lead's corroboration cases, but with source 2's coverage clause in **its own** names only:
"`m` was the only leak during `[0, 3]`". -/
def cases2 (rel : ℕ → ℕ → Prop) : Set Corroboration.Hist :=
  {h | ∃ a b, a ∈ h ∧ a ≤ 2 ∧ b ∈ h ∧ 1 ≤ b ∧ b ≤ 3 ∧ rel a b ∧ ∀ t ∈ h, t ≤ 3 → t = b}

/-- **With source-local coverage the alignment is forced by content**: unsupplied alignment already
gives one leak, and "different occurrences" is inconsistent. -/
theorem own_coverage_forces_alignment :
    Field (cases2 (fun _ _ => True)) Corroboration.count = {1} ∧ cases2 (· ≠ ·) = ∅ := by
  constructor
  · ext k
    simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, ⟨a, b, ha, ha2, hb, -, hb3, -, hcov⟩, rfl⟩
      have hab : a = b := hcov a ha (by omega)
      subst hab
      rw [Corroboration.count, Corroboration.count_pair ha (by omega) hb hb3
        (fun t ht ht3 => Or.inl (hcov t ht ht3))]
      simp
    · rintro rfl
      refine ⟨{1}, ⟨1, 1, by simp, by norm_num, by simp, le_rfl, by norm_num, trivial, ?_⟩, rfl⟩
      intro t ht _; simpa using ht
  · ext h
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨a, b, ha, ha2, hb, -, hb3, hne, hcov⟩
    exact hne (hcov a ha (by omega))

/-- A world: whether it leaks, whether observation process 0 is faulty, whether process 1 is. -/
abbrev FW := Bool × Bool × Bool

/-- A report "it leaks", sound unless its process is faulty. -/
def soundIf (fault : FW → Bool) (w : FW) : Prop := fault w = false → w.1 = true

/-- Policy: at most one observation process is faulty. -/
def oneFault (w : FW) : Prop := ¬ (w.2.1 = true ∧ w.2.2 = true)

/-- Two reports from independent processes. -/
def indepFam : Set FW := {w | oneFault w ∧ soundIf (fun w => w.2.1) w ∧ soundIf (fun w => w.2.2) w}

/-- A report and its copy: both tokens inherit process 0's fault. -/
def copyFam : Set FW := {w | oneFault w ∧ soundIf (fun w => w.2.1) w ∧ soundIf (fun w => w.2.1) w}

/-- **With fallible sources, corroboration and copying differ in the present answer, before any
withdrawal.**  The lead's `Copy` model takes contents as hard constraints, so there the second report is
evidentially idle until something is withdrawn. -/
theorem corroboration_changes_present_answer :
    Field indepFam Prod.fst = {true} ∧ Field copyFam Prod.fst = {true, false} := by
  constructor
  · ext b
    simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_singleton_iff, indepFam, soundIf, oneFault,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨l, f0, f1⟩, ⟨hof, h0, h1⟩, rfl⟩
      cases l <;> cases f0 <;> cases f1 <;> simp_all
    · rintro rfl; exact ⟨(true, false, false), by simp, rfl⟩
  · ext b
    simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, copyFam, soundIf,
      oneFault, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, -, rfl⟩; cases w.1 <;> simp
    · rintro (rfl | rfl)
      · exact ⟨(true, false, false), by simp, rfl⟩
      · exact ⟨(false, true, false), by simp, rfl⟩

end RecordsProbe

/-! ## D. Revision: withdrawal, objection, re-admission, correction -/

namespace RevisionProbe
open CascadeResearch.Revision Cascade.Answer Cascade.Family
open EntryLedger (runOps Fut le_fut fut_mono)

/-- **Dependence-closure withdrawal is union-distributive.** -/
theorem withdraw_union_active {M Tok : Type} (I : Inquiry M Tok) (W W' : Set Tok) :
    (I.withdraw (W ∪ W')).active = (I.withdraw W).active ∩ (I.withdraw W').active := by
  ext t
  simp only [Inquiry.withdraw, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨⟨ha, fun s hs => h s (Or.inl hs)⟩, ⟨ha, fun s hs => h s (Or.inr hs)⟩⟩
  · rintro ⟨⟨ha, h1⟩, ⟨-, h2⟩⟩
    exact ⟨ha, fun s hs => hs.elim (h1 s) (h2 s)⟩

/-- An inquiry over three tokens with a given resting relation, all active. -/
def mk3 {M : Type} (base : Set M) (content : Fin 3 → M → Prop) (rests : Fin 3 → Fin 3 → Prop) :
    Inquiry M (Fin 3) := ⟨base, content, rests, Set.univ⟩

/-- **No resting relation expresses alternative support.**  A conclusion `2` justified by `0` *or* by
`1` should survive withdrawing either alone and fall when both go; no `rests` does that. -/
theorem no_rests_for_alternative_support {M : Type} (base : Set M) (content : Fin 3 → M → Prop) :
    ¬ ∃ rests : Fin 3 → Fin 3 → Prop,
      2 ∈ ((mk3 base content rests).withdraw {0}).active ∧
      2 ∈ ((mk3 base content rests).withdraw {1}).active ∧
      2 ∉ ((mk3 base content rests).withdraw {0, 1}).active := by
  rintro ⟨rests, h0, h1, h01⟩
  apply h01
  have e : ({0, 1} : Set (Fin 3)) = {0} ∪ {1} := by ext; simp [or_comm]
  rw [e, withdraw_union_active]
  exact ⟨h0, h1⟩

/-- A justification-based alternative (JTMS / ATMS-label style): the status of the derived token `2` is
computed from its alternative justifications `{0}` and `{1}`, not by destructive filtering. -/
def inJ (asserted : Set (Fin 3)) (t : Fin 3) : Prop :=
  if t = 2 then (0 ∈ asserted ∨ 1 ∈ asserted) else t ∈ asserted

theorem jtms_alternative_support :
    inJ {1, 2} 2 ∧ inJ {0, 2} 2 ∧ ¬ inJ {2} 2 := by
  simp [inJ]

/-- **An upheld objection against the original leaves its copy in force**, whereas withdrawing the
original removes the copy: objection (§4) does not use the dependence that withdrawal (§2) uses. -/
theorem upheld_objection_spares_copy :
    famObj Copy.copied (Function.update (fun _ => Status.none) 0 Status.upheld) true = {true} ∧
      (Copy.copied.withdraw {0}).fam = Set.univ := by
  refine ⟨?_, Copy.copy_vs_independent.2.2.2.2.2⟩
  ext m
  constructor
  · rintro ⟨-, h⟩
    refine h 1 ⟨trivial, ?_⟩
    show keeps true (Function.update (fun _ : Fin 2 => Status.none) 0 Status.upheld 1)
    rw [Function.update_of_ne (by decide)]
    trivial
  · rintro (rfl : m = true)
    exact ⟨trivial, fun _ _ => rfl⟩

/-- **Withdrawal then re-admission does not reinstate dependents.**  After withdrawing the original and
admitting it again with the same content, its copy stays out. -/
theorem readmit_does_not_restore_copy :
    1 ∈ Copy.copied.active ∧
      1 ∉ ((Copy.copied.withdraw {0}).admit 0 (fun m => m = true)).active := by
  refine ⟨trivial, ?_⟩
  rintro (h | ⟨-, h⟩)
  · exact absurd h (by decide)
  · exact h 0 rfl (Relation.ReflTransGen.single ⟨rfl, rfl⟩)

/-- A chain `2 → 1 → 0` of resting. -/
def chain : Inquiry Unit (Fin 3) :=
  ⟨Set.univ, fun _ _ => True, fun t s => (t = 2 ∧ s = 1) ∨ (t = 1 ∧ s = 0), Set.univ⟩

/-- **Admission and withdrawal do not commute** (re-admitting token `1`, withdrawing `{0}`, `1 ∉ {0}`):
admitting first cuts the chain through `1` and `2` survives; withdrawing first removes `2` for good. -/
theorem admit_withdraw_not_commute :
    2 ∈ ((chain.admit 1 (fun _ => True)).withdraw {0}).active ∧
      2 ∉ ((chain.withdraw {0}).admit 1 (fun _ => True)).active := by
  constructor
  · refine ⟨Set.mem_insert_of_mem _ trivial, fun s hs hd => ?_⟩
    have hs0 : s = 0 := hs
    subst hs0
    have key : ∀ b, Relation.ReflTransGen (chain.admit 1 (fun _ => True)).rests 2 b → b ≠ 0 := by
      intro b hb
      induction hb with
      | refl => decide
      | tail _ hs _ =>
        rcases hs with ⟨⟨-, rfl⟩ | ⟨rfl, -⟩, hne⟩
        · decide
        · exact absurd rfl hne
    exact key 0 hd rfl
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (by decide)
    · exact h 0 rfl (show chain.Depends 2 0 from (Relation.ReflTransGen.single
        (show chain.rests 2 1 from Or.inl ⟨rfl, rfl⟩)).tail (show chain.rests 1 0 from Or.inr ⟨rfl, rfl⟩))

/-- The inference rule of the lead's `Correct` example, applied to whatever its premise says. -/
def rule (prem : ℕ → Prop) : ℕ → Prop := fun m => (∀ m', prem m' → 5 < m') → 5 < m

/-- The inquiry whose inference token is **re-derived** from its premise's current content. -/
def rederived (prem : ℕ → Prop) : Inquiry ℕ (Fin 2) :=
  ⟨Set.univ, fun t => if t = 0 then prem else rule prem, fun t s => t = 1 ∧ s = 0, Set.univ⟩

theorem rederived_original : (rederived (· = 7)).fam = {7} := by
  ext m
  constructor
  · rintro ⟨-, h⟩; simpa [rederived] using h 0 trivial
  · rintro (rfl : m = 7)
    refine ⟨trivial, fun t _ => ?_⟩
    fin_cases t
    · simp [rederived]
    · simp [rederived, rule]

/-- **A re-deriving correction coincides with withdraw-then-admit** on the lead's example.  The gap
in `Correct.correction_not_withdraw_admit` is produced by keeping a stale inference. -/
theorem rederive_eq_withdraw_admit : (rederived (· = 3)).fam = Correct.withdrawnReadmitted := by
  rw [Correct.correction_not_withdraw_admit.2]
  ext m
  constructor
  · rintro ⟨-, h⟩; simpa [rederived] using h 0 trivial
  · rintro (rfl : m = 3)
    refine ⟨trivial, fun t _ => ?_⟩
    fin_cases t
    · simp [rederived]
    · simp only [rederived, rule]
      intro h
      exact absurd (h 3 (by simp)) (by norm_num)

section AsOfProbe
open AsOf

/-- Evidence about time `1`, then about time `0`, then a "correction" of the time-`0` report by
`rebase`. -/
def log3 : List Act :=
  [.admit (fun h => h.2 = false), .admit (fun h => h.1 = true), .rebase (fun h => h.1 = false)]

/-- **`rebase` correction forgets unrelated evidence**: the time-`1` answer, settled before the
correction, is reopened by a correction that concerned time `0` only. -/
theorem rebase_forgets_unrelated :
    asOf act leak1 (fun _ => True) log3 2 = {false} ∧ asOf act leak1 (fun _ => True) log3 3 = Set.univ := by
  constructor
  · simp only [asOf, log3, runOps, List.take, List.foldl, act, leak1]
    exact field_pin _ _ _ (true, false) ⟨⟨trivial, rfl⟩, rfl⟩ rfl fun h hh => hh.1.2
  · ext b
    simp only [asOf, log3, runOps, List.take, List.foldl, act, leak1, fam, Cascade.Answer.Field, Set.mem_image,
      Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨(false, b), rfl, rfl⟩

/-- Token-wise correction: the inquiry keeps its entries and replaces one. -/
def famL (cs : List (H → Prop)) : Set H := fam (fun h => ∀ c ∈ cs, c h)

def entries : List (H → Prop) := [fun h => h.2 = false, fun h => h.1 = true]

/-- **Token-wise correction keeps the unrelated answer** and corrects the related one. -/
theorem tokenwise_correction_keeps :
    Field (famL (entries.set 1 (fun h => h.1 = false))) Prod.snd = {false} ∧
      Field (famL (entries.set 1 (fun h => h.1 = false))) Prod.fst = {false} := by
  have mem : ∀ h : H, (∀ c ∈ entries.set 1 (fun h => h.1 = false), c h) ↔ h.2 = false ∧ h.1 = false := by
    intro h; simp [entries]
  constructor
  · exact field_pin _ _ _ (false, false) ((mem _).2 ⟨rfl, rfl⟩) rfl fun h hh => ((mem h).1 hh).1
  · exact field_pin _ _ _ (false, false) ((mem _).2 ⟨rfl, rfl⟩) rfl fun h hh => ((mem h).1 hh).2

end AsOfProbe

/-- Revise the law: widen the base. -/
def reviseBase (K : Inquiry ℕ Unit) : Inquiry ℕ Unit := { K with base := Set.univ }

/-- **A law revision separates the lead's `Redundant` pair**, which no withdrawal sequence separates:
"retaining every original constraint is not necessary" holds for withdrawal consumers only. -/
theorem law_revision_separates :
    Fut (fun K W => Inquiry.withdraw K W) Inquiry.fam Set.univ Redundant.I Redundant.J ∧
      (reviseBase Redundant.I).fam ≠ (reviseBase Redundant.J).fam := by
  refine ⟨Redundant.profile_forgets_content.2, fun h => ?_⟩
  have h8 : (8 : ℕ) ∈ (reviseBase Redundant.J).fam := ⟨trivial, fun _ _ => Or.inr (by norm_num)⟩
  rw [← h] at h8
  exact absurd (h8.2 () trivial) (show ¬ ((8 : ℕ) < 3) by norm_num)

end RevisionProbe

/-! ## E. The abstract formation (`B3A08.Formation.Sys`) -/

namespace FormationProbe
open CascadeResearch.Histories

/-- Admissible: only `false`.  One edge, at input `true`, from `false` to the inadmissible `true`. -/
def F : B3A08.Formation.Sys Bool Bool := ⟨{false}, fun x i y => x = false ∧ i = true ∧ y = true⟩

/-- **An edge into an inadmissible configuration is "formed"** (the replay's `valid_iff` requires the
successor to be admissible too). -/
theorem formed_into_inadmissible : (false, true, true) ∈ formed F ∧ true ∉ F.adm :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, fun h => Bool.noConfusion (h : true = false)⟩

/-- **Per-input deadlock is invisible to `formed_conservative_iff`**: reading on all formed presents is
conservative, reading on the formed presents at input `false` loses the only configuration. -/
theorem per_input_deadlock :
    Cascade.Supply.Conservative F.adm (formed F) (fun e => e.1) ∧
      ¬ Cascade.Supply.Conservative F.adm {e | e ∈ formed F ∧ e.2.1 = false} (fun e => e.1) := by
  constructor
  · rw [formed_conservative_iff]
    rintro x hx ⟨-, hd⟩
    have hx' : x = false := hx
    subst hx'
    exact hd true true ⟨rfl, rfl, rfl⟩
  · intro h
    have : false ∈ (fun e : Bool × Bool × Bool => e.1) '' {e | e ∈ formed F ∧ e.2.1 = false} := by
      rw [h]; rfl
    obtain ⟨⟨x, i, y⟩, ⟨⟨-, -, hi, -⟩, hi'⟩, -⟩ := this
    simp_all

end FormationProbe

end CascadeResearch.Critic
