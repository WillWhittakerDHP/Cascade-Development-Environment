import CascadeMemory.Dynamics.Courses.Excursions

/-!
# Runs and courses of known length

A run of a labelled system is a course of its unlabelled steps with the elapsed time forgotten
(`reach_iff_exists_reachIn`).  A condition holds throughout every run from `x` to `z` iff, for every `n`, it holds
throughout every course of `n` steps from `x` to `z` (`between_iff_forall_timed`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Courses

open Cascade.Dynamics.Runs
open Bisimulation (LTS)

variable {X L : Type} (S : LTS X L)

theorem reach_iff_exists_reachIn (x z : X) :
    Reach S x z ↔ ∃ n, ReachIn (fun x y => ∃ a, S.step a x y) n x z := by
  constructor
  · rintro ⟨w, h⟩
    induction h with
    | nil x => exact ⟨0, fun _ => x, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | @cons x _ _ a _ hs _ ih =>
      obtain ⟨n, s, rfl, hn, hp⟩ := ih
      exact ⟨n + 1, fun | 0 => x | k + 1 => s k, rfl, hn, fun
        | 0, _ => ⟨a, hs⟩
        | k + 1, hk => hp k (Nat.lt_of_succ_lt_succ hk)⟩
  · rintro ⟨n, s, rfl, rfl, hp⟩
    induction n with
    | zero => exact Reach.refl S _
    | succ n ih =>
      obtain ⟨a, ha⟩ := hp n n.lt_succ_self
      exact (ih fun k hk => hp k (hk.trans n.lt_succ_self)).trans ⟨[a], Run.single ha⟩

theorem between_iff_forall_timed (C : X → Prop) (x z : X) :
    (∀ w y, Visits S x w z y → C y) ↔ ∀ n (s : ℕ → X), s 0 = x → s n = z →
      PathIn (fun x y => ∃ a, S.step a x y) n s → ∀ k ≤ n, C (s k) := by
  simp only [between_iff, timed_between_iff, reach_iff_exists_reachIn]
  constructor
  · rintro h n ⟨k, y, -, hy, h₁, h₂⟩
    exact h ⟨y, hy, ⟨_, h₁⟩, ⟨_, h₂⟩⟩
  · rintro h ⟨y, hy, ⟨k, h₁⟩, ⟨m, h₂⟩⟩
    exact h (k + m) ⟨k, y, Nat.le_add_right k m, hy, h₁, by rwa [Nat.add_sub_cancel_left]⟩

end Cascade.Dynamics.Courses
