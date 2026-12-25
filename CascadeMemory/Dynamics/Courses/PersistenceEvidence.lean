import CascadeMemory.Dynamics.Courses.Excursions
import Cascade.Answer.Field

/-!
# Persistence between inspections, over a family of laws and with reports on the way

A case is a law of the family together with a course of `n` steps it allows from `x` to `z`, agreeing with the reports
that hold under that law.  An excursion is possible iff under some law one such course reaches a present outside the
condition and another returns from it (`excursion_possible_iff`); persistence is warranted iff some case exists and
under no law is there such a pair (`persistence_determined_iff`).  A report about the law alone is a `P R k` that is
everything or empty.  Each report reads one occasion.

A question that adds up along the course, such as the number of excursions (weight 1 on each step that leaves the
condition) or the outside presents entered (their multiset), is answered by step-indexed reachability in the law that
carries the running total (`reachIn_total_iff`).

Persistence is relative to the grain of the steps (`coarse_step_hides`): the alternating law taken two steps at a time
keeps the condition at every occasion, while every course of the alternating law itself leaves it at once.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Courses
open Cascade.Answer

variable {X : Type}

/-- The laws of the family with their courses from `x` to `z` in `n` steps.  `P R k` holds the presents that the
reports allow at occasion `k` if the law is `R`. -/
def Cases (F : Set (X → X → Prop)) (P : (X → X → Prop) → ℕ → Set X) (n : ℕ) (x z : X) :
    Set ((X → X → Prop) × (ℕ → X)) :=
  {c | c.1 ∈ F ∧ c.2 0 = x ∧ c.2 n = z ∧ PathIn c.1 n c.2 ∧ ∀ k ≤ n, c.2 k ∈ P c.1 k}

variable {F : Set (X → X → Prop)} {P : (X → X → Prop) → ℕ → Set X} {C : X → Prop} {n : ℕ} {x z : X}

theorem excursion_possible_iff :
    (∃ c ∈ Cases F P n x z, ¬ ∀ k ≤ n, C (c.2 k)) ↔ ∃ R ∈ F, ∃ k ≤ n, ∃ y, ¬ C y ∧
      ReachWithin R (P R) k x y ∧ ReachWithin R (fun j => P R (k + j)) (n - k) y z := by
  constructor
  · rintro ⟨⟨R, s⟩, ⟨hR, h0, hn, hp, hP⟩, h⟩
    push Not at h
    obtain ⟨k, hk, hC⟩ := h
    exact ⟨R, hR, k, hk, s k, hC, (reachWithin_through_iff hk).1 ⟨s, h0, rfl, hn, hp, hP⟩⟩
  · rintro ⟨R, hR, k, hk, y, hC, h⟩
    obtain ⟨s, h0, rfl, hn, hp, hP⟩ := (reachWithin_through_iff hk).2 h
    exact ⟨(R, s), ⟨hR, h0, hn, hp, hP⟩, fun H => hC (H k hk)⟩

theorem persistence_determined_iff :
    Field.Determined (Cases F P n x z) (fun c => ∀ k ≤ n, C (c.2 k)) True ↔
      (∃ R ∈ F, ReachWithin R (P R) n x z) ∧ ¬ ∃ R ∈ F, ∃ k ≤ n, ∃ y, ¬ C y ∧
        ReachWithin R (P R) k x y ∧ ReachWithin R (fun j => P R (k + j)) (n - k) y z := by
  rw [← excursion_possible_iff]
  refine and_congr ⟨fun ⟨c, hR, h⟩ => ⟨c.1, hR, c.2, h⟩, fun ⟨R, hR, s, h⟩ => ⟨(R, s), hR, h⟩⟩ ?_
  simp only [eq_iff_iff, iff_true, not_exists, not_and, not_not]

theorem reachIn_total_iff {M : Type} [AddCommMonoid M] (R : X → X → Prop) (c : X → X → M) {m : M} :
    ReachIn (fun p q : X × M => R p.1 q.1 ∧ q.2 = p.2 + c p.1 q.1) n (x, 0) (z, m) ↔
      ∃ s : ℕ → X, s 0 = x ∧ s n = z ∧ PathIn R n s ∧ ∑ k ∈ Finset.range n, c (s k) (s (k + 1)) = m := by
  constructor
  · rintro ⟨s, h0, hn, hp⟩
    refine ⟨fun k => (s k).1, by simp [h0], by simp [hn], fun k hk => (hp k hk).1, ?_⟩
    have : ∀ k ≤ n, ∑ j ∈ Finset.range k, c (s j).1 (s (j + 1)).1 = (s k).2 := by
      intro k hk
      induction k with
      | zero => simp [h0]
      | succ k ih => rw [Finset.sum_range_succ, ih (by omega), (hp k hk).2]
    rw [this n le_rfl, hn]
  · rintro ⟨s, h0, hn, hp, rfl⟩
    exact ⟨fun k => (s k, ∑ j ∈ Finset.range k, c (s j) (s (j + 1))), by simp [h0], by simp [hn],
      fun k hk => ⟨hp k hk, Finset.sum_range_succ _ _⟩⟩

/-- A mechanism that must change at every tick. -/
def Examples.AlternatingLaw.R : Bool → Bool → Prop := fun x y => y = !x

open Examples.AlternatingLaw in
theorem coarse_step_hides :
    (∀ m (s : ℕ → Bool), s 0 = false → PathIn (Relation.Comp R R) m s → ∀ k ≤ m, s k = false) ∧
    ∀ n ≥ 1, (∃ s : ℕ → Bool, s 0 = false ∧ s (2 * n) = false ∧ PathIn R (2 * n) s) ∧
      ∀ s : ℕ → Bool, s 0 = false → PathIn R (2 * n) s → s 1 = true := by
  refine ⟨fun m s h0 hp k hk => ?_, fun n hn => ⟨⟨fun k => Nat.bodd k, rfl, by simp, fun k _ => Nat.bodd_succ k⟩,
    fun s h0 hp => by simpa [R, h0] using hp 0 (by omega)⟩⟩
  induction k with
  | zero => exact h0
  | succ k ih =>
    obtain ⟨b, h, h'⟩ := hp k hk
    simp only [R, ih (by omega)] at h h'
    simpa [h] using h'

end Cascade.Dynamics.Courses
