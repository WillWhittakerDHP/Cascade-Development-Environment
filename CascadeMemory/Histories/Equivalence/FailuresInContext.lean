import CascadeMemory.Histories.Equivalence.RefinementReadings

/-!
# Failures in synchronous contexts

A joint failure splits its refused labels between the two parts (`failures_sync_iff`), so in a synchronous composition
over fixed alphabets a part may be replaced by one with equal failures (`failEq_sync`).  No step here is internal.  If
some labels are hidden afterwards, the refusals at presents with no hidden step are still equal (`failEq_hide`).  Equal
failures do not determine whether an infinite run exists (`failEq_not_infinite_run`: chains of every finite length,
without and with a present that steps to itself).  Nor do they determine, even for finitely many presents, whether an
infinite word has a fair run (`failEq_not_fair_run`: every infinite run under `false` from `0` enables `true` infinitely
often, and one from `2` enables it only at the start).
-/

set_option autoImplicit false

namespace Cascade.Histories.Equivalence

open Dynamics.Bisimulation (LTS)
open Dynamics.Runs (Run)
open Dynamics.Bisimulation.Examples.Counter (CT St Step)
open JointReturns (sync proj run_sync_iff)
open FutureTests.Calculus (post)
open Withdrawal.Ledgers.EntryLedger (le_fut)

variable {X Y L : Type}

theorem failures_sync_iff (S : LTS X L) (T : LTS Y L) (A B : L → Prop) [DecidablePred A] [DecidablePred B]
    {x : X} {y : Y} {w : List L} {R : Set L} :
    (w, R) ∈ Failures (sync S T A B) (x, y) ↔ ∃ P Q : Set L, P ⊆ {a | A a} ∧ Q ⊆ {a | B a} ∧ R ⊆ P ∪ Q ∧
      (proj A w, P) ∈ Failures S x ∧ (proj B w, Q) ∈ Failures T y := by
  constructor
  · rintro ⟨⟨z, z'⟩, hr, hR⟩
    obtain ⟨h, h'⟩ := (run_sync_iff S T A B).1 hr
    refine ⟨{a | A a ∧ ∀ u, ¬ S.step a z u}, {a | B a ∧ ∀ u, ¬ T.step a z' u}, fun _ h => h.1, fun _ h => h.1,
      fun a ha => ?_, ⟨z, h, fun _ h => h.2⟩, ⟨z', h', fun _ h => h.2⟩⟩
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_forall, not_not] at hn
    have h₁ : ∃ u, (A a → S.step a z u) ∧ (¬ A a → u = z) := by
      by_cases hA : A a
      · exact (hn.1 hA).imp fun _ h => ⟨fun _ => h, fun h => absurd hA h⟩
      · exact ⟨z, fun h => absurd h hA, fun _ => rfl⟩
    have h₂ : ∃ u, (B a → T.step a z' u) ∧ (¬ B a → u = z') := by
      by_cases hB : B a
      · exact (hn.2 hB).imp fun _ h => ⟨fun _ => h, fun h => absurd hB h⟩
      · exact ⟨z', fun h => absurd h hB, fun _ => rfl⟩
    obtain ⟨u, hu, hu'⟩ := h₁
    obtain ⟨v, hv, hv'⟩ := h₂
    exact hR a ha (u, v) ⟨hu, hu', hv, hv'⟩
  · rintro ⟨P, Q, hP, hQ, hR, ⟨z, h, hz⟩, z', h', hz'⟩
    refine ⟨(z, z'), (run_sync_iff S T A B).2 ⟨h, h'⟩, fun a ha q hs => ?_⟩
    rcases hR ha with ha | ha
    · exact hz a ha _ (hs.1 (hP ha))
    · exact hz' a ha _ (hs.2.2.1 (hQ ha))

theorem failEq_sync {S : LTS X L} {T : LTS Y L} (A B : L → Prop) [DecidablePred A] [DecidablePred B] {x x' : X}
    {y y' : Y} (h : FailEq S x x') (h' : FailEq T y y') : FailEq (sync S T A B) (x, y) (x', y') := by
  ext ⟨w, R⟩
  rw [failures_sync_iff, failures_sync_iff, h, h']

/-- Failures seen with the labels in `H` hidden: the word without them, and labels refused at a present from which no
hidden step is possible. -/
def hiddenFailures (S : LTS X L) (H : Set L) [DecidablePred (· ∈ H)] (x : X) : Set (List L × Set L) :=
  {p | ∃ w z, proj (· ∉ H) w = p.1 ∧ Run S x w z ∧ Refuses S z (p.2 ∪ H)}

theorem failEq_hide {S : LTS X L} (H : Set L) [DecidablePred (· ∈ H)] {x x' : X} (h : FailEq S x x') :
    hiddenFailures S H x = hiddenFailures S H x' := by
  have key (x : X) : hiddenFailures S H x = {p | ∃ w, proj (· ∉ H) w = p.1 ∧ (w, p.2 ∪ H) ∈ Failures S x} := by
    ext; simp [hiddenFailures, Failures]
  rw [key, key, h]

theorem failEq_not_infinite_run :
    let S : LTS St Unit := CT
    FailEq S .s .t ∧ (∃ f : ℕ → St, f 0 = .t ∧ ∀ n, S.step () (f n) (f (n + 1))) ∧
      ¬ ∃ f : ℕ → St, f 0 = .s ∧ ∀ n, S.step () (f n) (f (n + 1)) := by
  intro S
  have chain (w : List Unit) : Run S (.node w.length) w (.node 0) := by
    induction w with
    | nil => exact .nil _
    | cons _ w ih => exact .cons (Step.node_succ _) ih
  have dead (R : Set Unit) : Refuses S (.node 0) R := fun _ _ _ h => nomatch h
  refine ⟨?_, ⟨fun n => if n = 0 then .t else .inf, rfl, fun n => ?_⟩, ?_⟩
  · ext ⟨w, R⟩
    cases w with
    | nil =>
      simp only [Failures, Set.mem_ofPred_eq, Run.nil_iff, exists_eq_left']
      exact ⟨fun h a ha => (h a ha _ (Step.s_node 0)).elim, fun h a ha => (h a ha _ (Step.t_node 0)).elim⟩
    | cons a w =>
      exact iff_of_true ⟨_, .cons (Step.s_node _) (chain w), dead R⟩ ⟨_, .cons (Step.t_node _) (chain w), dead R⟩
  · cases n
    exacts [Step.t_inf, Step.inf_inf]
  · rintro ⟨f, h₀, hf⟩
    have no (n : ℕ) : ∀ k, f k ≠ .node n := by
      induction n with
      | zero => intro k h; have := hf k; rw [h] at this; nomatch this
      | succ n ih =>
        intro k h
        have := hf k
        rw [h] at this
        generalize e : f (k + 1) = z at this
        cases this
        exact ih _ e
    have := hf 0
    rw [h₀] at this
    generalize e : f 1 = z at this
    cases this
    exact no _ _ e

theorem failEq_not_fair_run :
    let S : LTS (Fin 4) Bool := ⟨fun a x y => (x, a, y) ∈ [(0, false, 0), (0, false, 1), (1, false, 0), (2, false, 0),
      (2, false, 1), (2, false, 3), (3, false, 3), (0, true, 0), (2, true, 0)]⟩
    FailEq S 0 2 ∧
      (∀ f : ℕ → Fin 4, f 0 = 0 → (∀ n, S.step false (f n) (f (n + 1))) → ∀ n, ∃ m ≥ n, ∃ y, S.step true (f m) y) ∧
      ∃ f : ℕ → Fin 4, f 0 = 2 ∧ (∀ n, S.step false (f n) (f (n + 1))) ∧ ∀ m > 0, ¬ ∃ y, S.step true (f m) y := by
  intro S
  refine ⟨?_, fun f h₀ hf n => ?_, fun n => if n = 0 then 2 else 3, rfl, fun n => ?_, fun m hm => ?_⟩
  · refine (failEq_iff_fut S 0 2).2 (le_fut (fun D D' => D = D' ∨ D = {0} ∧ D' = {2} ∨ D = {0, 1} ∧ D' = {0, 1, 3})
      ?_ ?_ (.inr (.inl ⟨rfl, rfl⟩)))
    · rintro _ _ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [Refuses, S, Fin.forall_fin_succ]
    · rintro _ _ o - (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl rfl
      all_goals cases o
      · right; right; constructor <;> ext z <;> fin_cases z <;> simp [post, S]
      · left; ext z; fin_cases z <;> simp [post, S]
      · right; right; constructor <;> ext z <;> fin_cases z <;> simp [post, S]
      · left; ext z; fin_cases z <;> simp [post, S]
  · have h (n) : f n = 0 ∨ f n = 1 := by
      induction n with
      | zero => exact .inl h₀
      | succ n ih => have := hf n; rcases ih with h | h <;> simp_all [S]
    rcases h n with e | e
    · exact ⟨n, le_rfl, 0, by rw [e]; decide⟩
    · have := hf n
      have e' : f (n + 1) = 0 := by simp_all [S]
      exact ⟨n + 1, by omega, 0, by rw [e']; decide⟩
  · cases n <;> simp [S]
  · simp [S, Nat.pos_iff_ne_zero.1 hm]

end Cascade.Histories.Equivalence
