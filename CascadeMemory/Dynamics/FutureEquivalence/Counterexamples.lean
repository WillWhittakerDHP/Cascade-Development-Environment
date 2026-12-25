import CascadeMemory.Dynamics.FutureEquivalence.Recurrence
import CascadeMemory.Dynamics.Courses.Excursions

open Cascade.Dynamics.Bisimulation (LTS)
open Cascade.Dynamics.Runs (Run Run.cons Run.nil)

/-!
# Limits of the tests for repetition and passage

* A description whose returns all warrant repetition need not be finer than `FutEq`, so it need not be a congruence
  (`Kappa.every_return_repeats`, `Kappa.kernel_not_le_futEq`), and a return can repeat though the laws in force differ
  at the matching occasions (`repeat_without_law_match`).
* One present can permit every passage another permits without simulating it (`NoSimulation.permits_incl`,
  `NoSimulation.no_sim`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence.Counterexamples

open FutureEquivalence

/-! ## A description that is not a congruence and whose returns all repeat -/

namespace Kappa

/-- Two chains `0 → 1 ↺` and `2 → 3 ↺`. -/
def f : Fin 4 → Fin 4 := ![1, 1, 3, 3]
/-- `κ` conflates `0` and `2` (different orbits) but not their successors. -/
def κ : Fin 4 → Bool := ![false, false, false, true]

theorem f_idem (x : Fin 4) : f (f x) = f x := by fin_cases x <;> rfl

theorem iter_succ (n : ℕ) (x : Fin 4) : f^[n + 1] x = f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, f_idem]

theorem every_return_repeats (x₀ : Fin 4) (i j : ℕ) (hret : κ (f^[i] x₀) = κ (f^[j] x₀)) :
    ∀ k, κ (f^[i + k] x₀) = κ (f^[j + k] x₀) := by
  intro k
  cases k with
  | zero => simpa using hret
  | succ k =>
    rw [show i + (k + 1) = (i + k) + 1 by omega, show j + (k + 1) = (j + k) + 1 by omega,
      iter_succ, iter_succ]

theorem kernel_not_le_futEq : κ 0 = κ 2 ∧ ¬ FutEq f κ 0 2 := by
  refine ⟨rfl, fun H => ?_⟩
  have := H 1
  exact absurd this (by decide)

end Kappa

/-! ## A return that repeats under laws that differ at the matching occasions -/

theorem repeat_without_law_match :
    ∃ (F : ℕ → Bool → Bool) (x : ℕ → Bool), (∀ n, x (n + 1) = F n (x n)) ∧ x 0 = x 2 ∧
      F 0 ≠ F 2 ∧ ∀ k, x (0 + k) = x (2 + k) := by
  refine ⟨fun n b => if n = 2 then false else b, fun _ => false, fun n => ?_, rfl, ?_,
    fun _ => rfl⟩
  · by_cases h : n = 2 <;> simp [h]
  · intro H
    have := congrFun H true
    simp at this

/-! ## Permission inclusion without any `C`-respecting simulation

States: `0` closed, `1` open, `2` closed (dead), `3` open (dead); `4` closed, `5` open. -/

namespace NoSimulation

open Courses

def S : LTS (Fin 6) Unit := ⟨fun _ x y =>
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 2)⟩
def C : Fin 6 → Prop := fun x => x = 0 ∨ x = 2 ∨ x = 4

theorem step0 {a : Unit} {y : Fin 6} (h : S.step a 0 y) : y = 1 := by
  revert h; fin_cases y <;> simp [S]
theorem step1 {a : Unit} {y : Fin 6} (h : S.step a 1 y) : y = 2 ∨ y = 3 := by
  revert h; fin_cases y <;> simp [S]
theorem step4 {a : Unit} {y : Fin 6} (h : S.step a 4 y) : y = 5 := by
  revert h; fin_cases y <;> simp [S]
theorem step5 {a : Unit} {y : Fin 6} (h : S.step a 5 y) : y = 2 := by
  revert h; fin_cases y <;> simp [S]

theorem run_dead {d : Fin 6} (hd : ∀ a y, ¬ S.step a d y) {w : List Unit} {z : Fin 6}
    (h : Run S d w z) : w = [] ∧ z = d := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hs _ => exact absurd hs (hd _ _)

theorem dead2 : ∀ a y, ¬ S.step a 2 y := by intro a y; fin_cases y <;> simp [S]
theorem dead3 : ∀ a y, ¬ S.step a 3 y := by intro a y; fin_cases y <;> simp [S]

theorem perm0 {w : List Unit} (h : Permits S NoSimulation.C 0 w) : w = [(), ()] := by
  obtain ⟨u, v, y, z, rfl, hu, hy, hv, hz⟩ := h
  cases hu with
  | nil => exact absurd (Or.inl rfl) hy
  | cons hs hr =>
    obtain rfl := step0 hs
    cases hr with
    | nil =>
      cases hv with
      | nil => exact absurd hz (by simp [NoSimulation.C])
      | cons hs2 hr2 =>
        rcases step1 hs2 with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := run_dead dead2 hr2; rfl
        · obtain ⟨rfl, rfl⟩ := run_dead dead3 hr2; exact absurd hz (by simp [NoSimulation.C])
    | cons hs2 hr2 =>
      rcases step1 hs2 with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := run_dead dead2 hr2; exact absurd (Or.inr (Or.inl rfl)) hy
      · obtain ⟨rfl, rfl⟩ := run_dead dead3 hr2
        obtain ⟨rfl, rfl⟩ := run_dead dead3 hv
        exact absurd hz (by simp [NoSimulation.C])

theorem permits0 : Permits S NoSimulation.C 0 [(), ()] :=
  ⟨[()], [()], 1, 2, rfl, Run.cons (by simp [S]) (Run.nil _), by simp [NoSimulation.C],
    Run.cons (by simp [S]) (Run.nil _), by simp [NoSimulation.C]⟩

theorem permits_incl : ∀ w, Permits S NoSimulation.C 0 w → Permits S NoSimulation.C 4 w := by
  intro w h
  rw [perm0 h]
  exact ⟨[()], [()], 5, 2, rfl, Run.cons (by simp [S]) (Run.nil _), by simp [NoSimulation.C],
    Run.cons (by simp [S]) (Run.nil _), by simp [NoSimulation.C]⟩

theorem no_sim : ¬ ∃ r, IsSim S NoSimulation.C r ∧ r 0 4 := by
  rintro ⟨r, hr, h04⟩
  obtain ⟨z1, hs1, hr1⟩ := hr.2 0 4 () 1 h04 (by simp [S])
  obtain rfl := step4 hs1
  obtain ⟨z2, hs2, hr2⟩ := hr.2 1 5 () 3 hr1 (by simp [S])
  obtain rfl := step5 hs2
  have := hr.1 3 2 hr2
  simp [NoSimulation.C] at this

end NoSimulation

end Cascade.Dynamics.FutureEquivalence.Counterexamples
