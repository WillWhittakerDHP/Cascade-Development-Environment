import CascadeMemory.Observation.Retention.DeclaredQuestions
import CascadeMemory.FutureTests.Calculus.Basic

/-!
# Relational operations and infinite histories

For total deterministic operations, the readings along every infinite sequence of operations separate the same
states as the readings after every finite word (`fut_iff_infinite_readings`).

A relational operation acts as a total deterministic one on sets of possible states, by post-image.  So for any
question about the set of possible states the future answers are the least record that answers it and updates itself
(`relational_record`).  Two sets of states can remain nonempty after the same finite words while an infinite run starts
from one and not from the other (`finite_words_miss_infinite_runs`); the first set there holds a state with infinitely
many successors.  When every state has finitely many, see
`Cascade.ChoiceSystem.Viability.viab_eq_iInter_of_finiteSucc`.
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention

open Withdrawal.Ledgers.EntryLedger (runOps Fut le_fut)
open FutureTests.Calculus (post)

theorem fut_iff_infinite_readings {S Op O : Type} [Nonempty Op] {act : S → Op → S} {obs : S → O} {s s' : S} :
    Fut act obs Set.univ s s' ↔ ∀ w : ℕ → Op,
      (fun n => obs (runOps act s ((List.range n).map w))) =
        fun n => obs (runOps act s' ((List.range n).map w)) := by
  refine ⟨fun h w => funext fun n => h _ fun _ _ => trivial, fun h w _ => ?_⟩
  have hw : (List.range w.length).map (fun i => w.getD i (Classical.arbitrary Op)) = w :=
    List.ext_getElem (by simp) fun i _ h => by simp [h]
  simpa only [hw] using congrFun (h fun i => w.getD i (Classical.arbitrary Op)) w.length

theorem relational_record {S Op O : Type} (R : Op → S → S → Prop) (obs : Set S → O) (Ω : Set Op) :
    let ρ := futMap (fun X o => post R o X) obs Ω
    Resolves Set.univ ρ obs ∧ (∀ o ∈ Ω, Resolves Set.univ ρ (ρ ∘ post R o)) ∧
      ∀ (T : Type) (σ : Set S → T), Resolves Set.univ σ obs →
        (∀ o ∈ Ω, Resolves Set.univ σ (σ ∘ post R o)) → Resolves Set.univ σ ρ :=
  ⟨futMap_resolves_obs _ _, fun _ ho => futMap_succ _ ho, fun _ _ hq hs =>
    refines_futMap (fun _ _ _ _ => trivial) hq hs⟩

/-- A state that steps to itself, a root that steps to every number, and numbers that step down by one. -/
def countdownOrLoop (_ : Unit) : Option (Option ℕ) → Option (Option ℕ) → Prop
  | none, none => True
  | some none, some (some _) => True
  | some (some n), some (some m) => n = m + 1
  | _, _ => False

theorem finite_words_miss_infinite_runs :
    Fut (fun X o => post countdownOrLoop o X) Set.Nonempty Set.univ {some none} {none} ∧
      (∃ f : ℕ → Option (Option ℕ), f 0 = none ∧ ∀ n, countdownOrLoop () (f n) (f (n + 1))) ∧
      ¬ ∃ f : ℕ → Option (Option ℕ), f 0 = some none ∧ ∀ n, countdownOrLoop () (f n) (f (n + 1)) := by
  refine ⟨le_fut (fun X Y => (X = {some none} ∨ ∀ n, some (some n) ∈ X) ∧ Y = {none}) ?_ ?_ ⟨.inl rfl, rfl⟩,
    ⟨fun _ => none, rfl, fun _ => trivial⟩, ?_⟩
  · rintro X _ ⟨hX, rfl⟩
    refine propext ⟨fun _ => ⟨none, rfl⟩, fun _ => ?_⟩
    rcases hX with rfl | h
    · exact ⟨_, rfl⟩
    · exact ⟨_, h 0⟩
  · rintro X _ o - ⟨hX, rfl⟩
    refine ⟨.inr fun n => ?_, ?_⟩
    · rcases hX with rfl | h
      · exact ⟨_, rfl, trivial⟩
      · exact ⟨_, h (n + 1), rfl⟩
    · ext y
      constructor
      · rintro ⟨x, rfl, h⟩
        match y, h with
        | none, _ => rfl
      · rintro rfl
        exact ⟨none, rfl, trivial⟩
  · rintro ⟨f, h0, hf⟩
    have down : ∀ n i, f i ≠ some (some n) := by
      intro n
      induction n with
      | zero =>
        intro i h
        have := hf i
        rw [h] at this
        match hy : f (i + 1) with
        | none => rw [hy] at this; exact this
        | some none => rw [hy] at this; exact this
        | some (some m) => rw [hy] at this; exact absurd this (by simp [countdownOrLoop])
      | succ n ih =>
        intro i h
        have := hf i
        rw [h] at this
        match hy : f (i + 1) with
        | none => rw [hy] at this; exact this
        | some none => rw [hy] at this; exact this
        | some (some m) =>
          rw [hy] at this
          obtain rfl : n = m := Nat.succ.inj this
          exact ih _ hy
    have := hf 0
    rw [h0] at this
    match hy : f (0 + 1) with
    | none => rw [hy] at this; exact this
    | some none => rw [hy] at this; exact this
    | some (some m) => exact down m _ hy

end Cascade.Observation.Retention
