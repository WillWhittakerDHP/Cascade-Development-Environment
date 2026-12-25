import CascadeMemory.Histories.Equivalence.SamePresent
import CascadeMemory.Dynamics.Courses.Excursions
import Mathlib.Data.Fintype.Basic

/-!
# Equal words and equal blocking together, and either of them

Two configurations that block in the same contexts need not have the same words: `a.0` and `a.0 + a.b` are blocking
equivalent and not trace equivalent (`Counterexamples.Deadlock.blockEq_not_traceEq`).

Failures are strictly finer than equal continuation words together with equal blocking in every environment
(`traceEq_blockEq_not_failEq`), so they are not the coarsest notion that refines both.  The finest equivalence that both
refine makes two presents the same only if they enable the same labels (`enabled_iff_of_eqvGen`).  It is exactly that if
some present has no step and each present has a companion with the same steps and also, under each label it enables, a
step to that present (`eqvGen_traceEq_blockEq_iff`).  Every system is a part, closed under steps, of one with these
companions, and there its presents have equal words, or equal blocking, exactly when they had before
(`exists_embedding_companions`).  Without the companions the equivalence can be strictly finer than equality of the
enabled labels (`enabled_not_eqvGen`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Equivalence

open Dynamics.Bisimulation (LTS)
open Dynamics.Runs (Run)

variable {X L : Type} {S : LTS X L}

theorem blockEq_of_dead_steps {x x' : X}
    (h : ∀ a y, S.step a x y → ∃ d, S.step a x' d ∧ ∀ b z, ¬ S.step b d z)
    (h' : ∀ a y, S.step a x' y → ∃ d, S.step a x d ∧ ∀ b z, ¬ S.step b d z) : BlockEq S x x' := by
  have one {x x' : X} (h : ∀ a y, S.step a x y → ∃ d, S.step a x' d ∧ ∀ b z, ¬ S.step b d z)
      (h' : ∀ a y, S.step a x' y → ∃ d, S.step a x d ∧ ∀ b z, ¬ S.step b d z) (Y : Type) (E : LTS Y L) (e : Y) :
      CanBlock S E (x, e) → CanBlock S E (x', e) := by
    rintro ⟨w, ⟨z, f⟩, hr, ⟨a, g, hg⟩, hb⟩
    cases hr with
    | nil =>
      refine ⟨[], _, .nil _, ⟨a, g, hg⟩, fun b q hs => ?_⟩
      obtain ⟨hs, hE⟩ := (sync_full_step S E _ _ _).1 hs
      obtain ⟨d, hd, -⟩ := h' b _ hs
      exact hb b (d, q.2) ((sync_full_step S E _ _ _).2 ⟨hd, hE⟩)
    | @cons _ q _ b w hs hr =>
      obtain ⟨hs, hE⟩ := (sync_full_step S E _ _ _).1 hs
      obtain ⟨d, hd, hdead⟩ := h b _ hs
      refine ⟨[b], (d, q.2), .single ((sync_full_step S E _ _ _).2 ⟨hd, hE⟩), ?_,
        fun c r hc => hdead c _ ((sync_full_step S E _ _ _).1 hc).1⟩
      cases hr with
      | nil => exact ⟨a, g, hg⟩
      | cons hs _ => exact ⟨_, _, ((sync_full_step S E _ _ _).1 hs).2⟩
  exact fun Y E e => ⟨one h h' Y E e, one h' h Y E e⟩

theorem enabled_iff_of_eqvGen {x x' : X}
    (h : Relation.EqvGen (fun x x' => TraceEq S x x' ∨ BlockEq S x x') x x') :
    ∀ a, (∃ y, S.step a x y) ↔ ∃ y, S.step a x' y := by
  induction h with
  | refl => exact fun _ => .rfl
  | symm _ _ _ ih => exact fun a => (ih a).symm
  | trans _ _ _ _ _ ih ih' => exact fun a => (ih a).trans (ih' a)
  | rel x x' h =>
    intro a
    rcases h with h | h
    · simpa [Traces, Run.cons_iff, Run.nil_iff] using Set.ext_iff.1 h [a]
    · have key (x : X) : CanBlock S ⟨fun b e f => e = false ∧ b = a ∧ f = true⟩ (x, false) ↔
          ¬ ∃ y, S.step a x y := by
        constructor
        · rintro ⟨w, q, hr, ⟨b, f, hq, rfl, rfl⟩, hb⟩ ⟨y, hy⟩
          cases hr with
          | nil => exact hb b (y, true) ((sync_full_step S _ _ _ _).2 ⟨hy, rfl, rfl, rfl⟩)
          | cons hs hr =>
            have h₁ := ((sync_full_step S _ _ _ _).1 hs).2.2.2
            cases hr with
            | nil => simp_all
            | cons hs _ => have := ((sync_full_step S _ _ _ _).1 hs).2.1; simp_all
        · intro hn
          refine ⟨[], _, .nil _, ⟨a, true, rfl, rfl, rfl⟩, fun b q hs => ?_⟩
          obtain ⟨h, -, rfl, -⟩ := (sync_full_step S _ _ _ _).1 hs
          exact hn ⟨_, h⟩
      exact not_iff_not.1 ((key x).symm.trans ((h _ _ _).trans (key x')))

theorem eqvGen_traceEq_blockEq_iff {d : X} (hd : ∀ a y, ¬ S.step a d y)
    (hat : ∀ x, ∃ x₀, ∀ a y, S.step a x₀ y ↔ S.step a x y ∨ y = d ∧ ∃ z, S.step a x z) {x x' : X} :
    Relation.EqvGen (fun x x' => TraceEq S x x' ∨ BlockEq S x x') x x' ↔
      ∀ a, (∃ y, S.step a x y) ↔ ∃ y, S.step a x' y := by
  refine ⟨enabled_iff_of_eqvGen, fun h => ?_⟩
  obtain ⟨u, hu⟩ := hat x
  obtain ⟨u', hu'⟩ := hat x'
  have tr {x u : X} (hu : ∀ a y, S.step a u y ↔ S.step a x y ∨ y = d ∧ ∃ z, S.step a x z) : TraceEq S x u := by
    ext w
    cases w with
    | nil => exact iff_of_true ⟨_, .nil _⟩ ⟨_, .nil _⟩
    | cons a w =>
      simp only [Traces, Set.mem_ofPred_eq, Run.cons_iff, hu]
      constructor
      · rintro ⟨z, y, hs, hr⟩; exact ⟨z, y, .inl hs, hr⟩
      · rintro ⟨z, y, hs | ⟨rfl, y', hs⟩, hr⟩
        · exact ⟨z, y, hs, hr⟩
        · cases hr with
          | nil => exact ⟨y', y', hs, .nil _⟩
          | cons h _ => exact (hd _ _ h).elim
  have bl {x x' u u' : X} (h : ∀ a, (∃ y, S.step a x y) → ∃ y, S.step a x' y)
      (hu : ∀ a y, S.step a u y ↔ S.step a x y ∨ y = d ∧ ∃ z, S.step a x z)
      (hu' : ∀ a y, S.step a u' y ↔ S.step a x' y ∨ y = d ∧ ∃ z, S.step a x' z) (a : L) (y : X)
      (hs : S.step a u y) : ∃ d, S.step a u' d ∧ ∀ b z, ¬ S.step b d z :=
    ⟨d, (hu' a d).2 (.inr ⟨rfl, h a (((hu a y).1 hs).elim (⟨y, ·⟩) (·.2))⟩), hd⟩
  exact .trans _ _ _ (.rel _ _ (.inl (tr hu))) (.trans _ _ _
    (.rel _ _ (.inr (blockEq_of_dead_steps (bl (fun a => (h a).1) hu hu') (bl (fun a => (h a).2) hu' hu))))
    (.symm _ _ (.rel _ _ (.inl (tr hu')))))

theorem enabled_not_eqvGen :
    let S : LTS (Fin 3) Unit := ⟨fun _ x y => x = 1 ∧ y = 0 ∨ x = 2 ∧ y = 1⟩
    (∀ a, (∃ y, S.step a 1 y) ↔ ∃ y, S.step a 2 y) ∧
      ¬ Relation.EqvGen (fun x x' => TraceEq S x x' ∨ BlockEq S x x') 1 2 := by
  intro S
  refine ⟨fun a => by simp [S], fun h => ?_⟩
  have tr (x : Fin 3) : [(), ()] ∈ Traces S x ↔ x = 2 := by
    simp only [Traces, Set.mem_ofPred_eq, Run.cons_iff, Run.nil_iff, S]
    revert x; decide
  -- `S` as its own environment: from `(2, 2)` the two parts move together, and any other start can be left behind
  have run {p q : Fin 3 × Fin 3} {w : List Unit} (h : Run (JointReturns.sync S S full full) p w q) :
      p.1 = p.2 → q.1 = q.2 := by
    induction h with
    | nil => exact id
    | cons hs _ ih =>
      intro e
      have := (sync_full_step ..).1 hs
      refine ih ?_
      simp only [S, e] at this
      omega
  have bl (x : Fin 3) : CanBlock S S (x, 2) ↔ x ≠ 2 := by
    constructor
    · rintro ⟨w, ⟨y, e⟩, hr, ⟨a, f, hf⟩, hn⟩ rfl
      obtain rfl : y = e := run hr rfl
      exact hn a (f, f) ((sync_full_step ..).2 ⟨hf, hf⟩)
    · intro hx
      obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
      · exact ⟨[], (0, 2), .nil _, ⟨(), 1, by simp [S]⟩, fun a q hq => by
          have := (sync_full_step ..).1 hq; simp [S] at this⟩
      · exact ⟨[()], (0, 1), .single ((sync_full_step ..).2 (by simp [S])), ⟨(), 0, by simp [S]⟩, fun a q hq => by
          have := (sync_full_step ..).1 hq; simp [S] at this⟩
  have key : ∀ x x', Relation.EqvGen (fun x x' => TraceEq S x x' ∨ BlockEq S x x') x x' → (x = 2 ↔ x' = 2) := by
    intro x x' h
    induction h with
    | rel x x' h =>
      rcases h with h | h
      · rw [← tr, ← tr, h]
      · exact not_iff_not.1 (by rw [← ne_eq, ← ne_eq, ← bl, ← bl]; exact h _ S 2)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact absurd ((key 1 2 h).2 rfl) (by decide)

theorem exists_embedding_companions (S : LTS X L) :
    ∃ (X' : Type) (S' : LTS X' L) (d : X') (ι : X → X'), (∀ a y, ¬ S'.step a d y) ∧
      (∀ x, ∃ x₀, ∀ a y, S'.step a x₀ y ↔ S'.step a x y ∨ y = d ∧ ∃ z, S'.step a x z) ∧
      Function.Injective ι ∧ (∀ x a q, S'.step a (ι x) q ↔ ∃ y, q = ι y ∧ S.step a x y) ∧
      ∀ x x', (TraceEq S' (ι x) (ι x') ↔ TraceEq S x x') ∧ (BlockEq S' (ι x) (ι x') ↔ BlockEq S x x') := by
  let S' : LTS (Option (X × Bool)) L := ⟨fun a p q => match p, q with
    | some (x, _), some (y, c) => S.step a x y ∧ c = false
    | some (x, b), none => b = true ∧ ∃ z, S.step a x z
    | none, _ => False⟩
  let ι : X → Option (X × Bool) := fun x => some (x, false)
  have hι (x : X) (a : L) (q) : S'.step a (ι x) q ↔ ∃ y, q = ι y ∧ S.step a x y := by
    rcases q with _ | ⟨y, c⟩ <;> simp [S', ι, and_comm]
  have run (x : X) (w : List L) (q) : Run S' (ι x) w q ↔ ∃ z, q = ι z ∧ Run S x w z := by
    induction w generalizing x with
    | nil => simp [Run.nil_iff, eq_comm]
    | cons a w ih =>
      simp only [Run.cons_iff, hι]
      constructor
      · rintro ⟨_, ⟨y, rfl, h⟩, hr⟩
        obtain ⟨z, e, hr⟩ := (ih y).1 hr
        exact ⟨z, e, y, h, hr⟩
      · rintro ⟨z, e, y, h, hr⟩
        exact ⟨ι y, ⟨y, rfl, h⟩, (ih y).2 ⟨z, e, hr⟩⟩
  have bl {Y : Type} (E : LTS Y L) (x : X) (e : Y) : CanBlock S' E (ι x, e) ↔ CanBlock S E (x, e) := by
    have one (z : X) (f : Y) : Blocked S' E (ι z, f) ↔ Blocked S E (z, f) := by
      refine and_congr_right fun _ => ?_
      simp only [sync_full_step, hι, Prod.forall]
      exact ⟨fun h a y g hs => h a (ι y) g ⟨⟨y, rfl, hs.1⟩, hs.2⟩,
        fun h a _ g ⟨⟨y, _, hs⟩, hE⟩ => h a y g ⟨hs, hE⟩⟩
    constructor
    · rintro ⟨w, ⟨q, f⟩, hr, hb⟩
      obtain ⟨h, h'⟩ := (JointReturns.run_sync_iff S' E full full).1 hr
      obtain ⟨z, rfl, hz⟩ := (run _ _ _).1 h
      exact ⟨w, (z, f), (JointReturns.run_sync_iff S E full full).2 ⟨hz, h'⟩, (one z f).1 hb⟩
    · rintro ⟨w, ⟨z, f⟩, hr, hb⟩
      obtain ⟨h, h'⟩ := (JointReturns.run_sync_iff S E full full).1 hr
      exact ⟨w, (ι z, f), (JointReturns.run_sync_iff S' E full full).2 ⟨(run _ _ _).2 ⟨z, rfl, h⟩, h'⟩, (one z f).2 hb⟩
  refine ⟨_, S', none, ι, fun _ _ h => h, ?_, fun x y h => by simpa [ι] using h, hι, fun x x' => ⟨?_, ?_⟩⟩
  · rintro (_ | ⟨x, b⟩)
    · exact ⟨none, by simp [S']⟩
    · refine ⟨some (x, true), fun a y => ?_⟩
      have hz : (∃ z, S'.step a (some (x, b)) z) ↔ ∃ z, S.step a x z :=
        ⟨fun ⟨q, h⟩ => by rcases q with _ | ⟨z, c⟩; exacts [h.2, ⟨z, h.1⟩], fun ⟨z, h⟩ => ⟨some (z, false), h, rfl⟩⟩
      rw [hz]
      rcases y with _ | ⟨y, c⟩ <;> simp [S']
  · simp [TraceEq, Traces, run, Set.ext_iff]
  · simp only [BlockEq, bl]

theorem traceEq_blockEq_not_failEq :
    let S : LTS (Fin 6) Unit := ⟨fun _ x y => y ∈ (![[], [0], [1], [0, 1], [0, 2], [0, 3]] : Fin 6 → List (Fin 6)) x⟩
    TraceEq S 4 5 ∧ BlockEq S 4 5 ∧ ¬ FailEq S 4 5 := by
  intro S
  refine ⟨?_, blockEq_of_dead_steps (fun _ _ _ => ⟨0, by simp [S], by simp [S]⟩)
    fun _ _ _ => ⟨0, by simp [S], by simp [S]⟩, fun h => ?_⟩
  · have sim : Dynamics.Courses.IsSim S (fun _ => True) fun x x' =>
        x' ∈ (![[0, 1], [1], [3], [2], [5], [4]] : Fin 6 → List (Fin 6)) x :=
      ⟨fun _ _ _ => .rfl, fun x z _ => by revert x z; dsimp only [S]; decide⟩
    exact Set.ext fun w => ⟨fun ⟨_, h⟩ => (Dynamics.Courses.sim_run sim (by decide) h).imp fun _ h => h.1,
      fun ⟨_, h⟩ => (Dynamics.Courses.sim_run sim (by decide) h).imp fun _ h => h.1⟩
  · have : ([(), ()], {()}) ∈ Failures S 4 := h ▸ ⟨0, .cons (y := 3) (by decide) (.single (by decide)), by
      unfold Refuses; simp [S]⟩
    simp only [Failures, Set.mem_ofPred_eq, Run.cons_iff, Run.nil_iff, Refuses, Set.mem_singleton_iff, S] at this
    revert this
    decide

end Cascade.Histories.Equivalence

namespace Cascade.Histories.Equivalence.Counterexamples.Deadlock

open Dynamics.Bisimulation (LTS)
open Dynamics.Runs (Run)

/-- `0 = a.0`, `1 = a.0 + a.b`, `2` dead, `3 = b.0`.  Labels `0 = a`, `1 = b`. -/
def S : LTS (Fin 4) (Fin 2) := ⟨fun a x y =>
  (x = 0 ∧ a = 0 ∧ y = 2) ∨ (x = 1 ∧ a = 0 ∧ y = 2) ∨ (x = 1 ∧ a = 0 ∧ y = 3) ∨
    (x = 3 ∧ a = 1 ∧ y = 2)⟩

theorem blockEq_not_traceEq : BlockEq S 0 1 ∧ ¬ TraceEq S 0 1 := by
  refine ⟨blockEq_of_dead_steps (fun a y h => ⟨2, ?_, by simp [S]⟩) (fun a y h => ⟨2, ?_, by simp [S]⟩), fun h => ?_⟩
  · simp [S] at h ⊢; omega
  · simp [S] at h ⊢; omega
  · have : [0, 1] ∈ Traces S 0 := h ▸ ⟨2, .cons (y := 3) (by simp [S]) (.single (by simp [S]))⟩
    simp [Traces, Run.cons_iff, Run.nil_iff, S] at this

end Cascade.Histories.Equivalence.Counterexamples.Deadlock
