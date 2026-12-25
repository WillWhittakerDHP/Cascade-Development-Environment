import CascadeMemory.Histories.JointReturns.JointCourses
import CascadeMemory.Histories.JointReturns.BlockReturns

/-!
# Joint returns of parts that need not be deterministic

A part that is not deterministic may take several courses along its word.  By `follows_sync_iff` the joint courses along
a joint word are the pairs of courses of the parts, so some joint course returns exactly when some pair of courses of
the parts has a possible joint return in the sense of state sequences (`exists_course_return_iff`), for which
`joint_return_iff` and `joint_return_iff_blocks` give conditions.  With no shared letters a return of one part gives a
return of the whole (`exists_course_return_of_disjoint`).  With shared letters it need not:
`Dynamics.Composition.Examples.ComponentsReturnWholeNever.each_returns_whole_never`.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.OrderedCuts

open Dynamics.Bisimulation (LTS)
open UnavoidableCuts (PossibleReturn)

variable {X Y L : Type} (A B : L → Prop) [DecidablePred A] [DecidablePred B]

theorem exists_course_return_iff (S : LTS X L) (T : LTS Y L) (u v : List L) :
    (∃ w p, Realizes A B w u v ∧ Follows (sync S T A B) w p ∧ ∃ k₁ k₂, k₁ < k₂ ∧ k₂ ≤ w.length ∧ p k₁ = p k₂) ↔
      ∃ sA sB, Follows S u sA ∧ Follows T v sB ∧ PossibleReturn A B u v sA sB := by
  constructor
  · rintro ⟨w, p, hw, hp, k₁, k₂, h, hk, e⟩
    obtain ⟨sA, sB, hA, hB, hp⟩ := (follows_sync_iff A B).1 hp
    rw [hw.2.1] at hA
    rw [hw.2.2] at hB
    exact ⟨sA, sB, hA, hB, w, hw, k₁, k₂, h, hk, by rw [← hp k₁ (by omega), ← hp k₂ hk, e]⟩
  · rintro ⟨sA, sB, hA, hB, w, hw, k₁, k₂, h, hk, e⟩
    refine ⟨w, _, hw, (follows_sync_iff A B).2 ⟨sA, sB, hw.2.1 ▸ hA, hw.2.2 ▸ hB, fun _ _ => rfl⟩, k₁, k₂, h, hk, e⟩

theorem exists_course_return_of_disjoint {S : LTS X L} {T : LTS Y L} (hd : ∀ a, A a → ¬ B a) {u v : List L}
    (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b) {sA : ℕ → X} {sB : ℕ → Y} (hS : Follows S u sA) (hT : Follows T v sB)
    {i j : ℕ} (hij : i < j) (hj : j ≤ u.length) (he : sA i = sA j) :
    ∃ w p, Realizes A B w u v ∧ Follows (sync S T A B) w p ∧ ∃ k₁ k₂, k₁ < k₂ ∧ k₂ ≤ w.length ∧ p k₁ = p k₂ := by
  have h0 : ∀ x : List L, proj (fun a => A a ∧ B a) x = [] := fun x =>
    (JointReturns.proj_eq_nil_iff _).2 fun a _ h => hd a h.1 h.2
  refine (exists_course_return_iff A B S T u v).2 ⟨sA, sB, hS, hT, (joint_return_iff A B hu hv (by simp [h0]) sA sB).2
    ⟨(i, 0), (j, 0), ⟨hij.le, le_rfl⟩, by simp [hij.ne], ⟨⟨by omega, by simp⟩, by simp [h0]⟩,
      ⟨⟨hj, by simp⟩, by simp [h0]⟩, he, rfl⟩⟩

end Cascade.Histories.JointReturns.OrderedCuts
