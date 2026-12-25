import CascadeMemory.Dynamics.Courses.Excursions
import Cascade.Assembly

/-!
# Timed joint histories

Two parts keep their own time, and a clock map `φ` says which time of the second is simultaneous with each time of
the first.  Their joint histories over a segment are the pairs of lawful histories that satisfy the interface
condition at every time of it (`timedJoint`).

The interface condition can hold at both ends of a segment for the only lawful histories while there is no joint history
over the whole segment (`Examples.InteriorDisagreement`).  When each part moves by steps, the ends are enough for all
lawful histories exactly when no violating pair of states can be reached from a permitted pair, and a permitted pair
from it, by both parts in the times the clocks allow (`ends_suffice_iff`).  For one part alone this is
`timed_between_iff`.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns

open Dynamics.Courses (PathIn ReachIn exists_pathIn_through_iff)

variable {S T X Y : Type}

/-- The pairs of a history in `HA` and one in `HB` whose states at simultaneous times satisfy `K` throughout `I`.
The laws `HA` and `HB` concern whole histories, each in the time of its own part. -/
def timedJoint (HA : Set (S → X)) (HB : Set (T → Y)) (φ : S → T) (K : X → Y → Prop) (I : Set S) :
    Set ((S → X) × (T → Y)) :=
  Assembly.join HA HB fun x y => ∀ t ∈ I, K (x t) (y (φ t))

theorem ends_suffice_iff {R : X → X → Prop} {R' : Y → Y → Prop} {φ : ℕ → ℕ} (hφ : Monotone φ) (h0 : φ 0 = 0)
    {K : X → Y → Prop} {n : ℕ} :
    timedJoint {x | PathIn R n x} {y | PathIn R' (φ n) y} φ K {0, n} ⊆
        timedJoint {x | PathIn R n x} {y | PathIn R' (φ n) y} φ K (Set.Iic n) ↔
      ¬ ∃ k ≤ n, ∃ x₀ x₁ x₂ y₀ y₁ y₂, K x₀ y₀ ∧ ¬ K x₁ y₁ ∧ K x₂ y₂ ∧
        (ReachIn R k x₀ x₁ ∧ ReachIn R (n - k) x₁ x₂) ∧
        ReachIn R' (φ k) y₀ y₁ ∧ ReachIn R' (φ n - φ k) y₁ y₂ := by
  constructor
  · rintro H ⟨k, hk, x₀, x₁, x₂, y₀, y₁, y₂, k0, k1, k2, hx, hy⟩
    obtain ⟨x, px, rfl, rfl, rfl⟩ := (exists_pathIn_through_iff hk).2 hx
    obtain ⟨y, py, rfl, rfl, rfl⟩ := (exists_pathIn_through_iff (hφ hk)).2 hy
    exact k1 ((@H (x, y) ⟨px, py, by simp [h0, k0, k2]⟩).2.2 k hk)
  · rintro H ⟨x, y⟩ ⟨px, py, hK⟩
    refine ⟨px, py, fun k hk => by_contra fun k1 => H ⟨k, hk, x 0, x k, x n, y 0, y (φ k), y (φ n), ?_, k1, ?_,
      (exists_pathIn_through_iff hk).1 ⟨x, px, rfl, rfl, rfl⟩,
      (exists_pathIn_through_iff (hφ hk)).1 ⟨y, py, rfl, rfl, rfl⟩⟩⟩
    · simpa [h0] using hK 0 (by simp)
    · exact hK n (by simp)

/-! The first part flips at each of its two steps; the second never changes, and its clock runs twice as fast.
They are to be in equal states. -/

namespace Examples.InteriorDisagreement

/-- The histories of the first part, from `false`. -/
def flipping : Set (ℕ → Bool) := {x | x 0 = false ∧ PathIn (fun a b => b = !a) 2 x}

/-- The histories of the second part, from `false`. -/
def constant : Set (ℕ → Bool) := {y | y 0 = false ∧ PathIn (fun a b => b = a) 4 y}

theorem ends_agree : (timedJoint flipping constant (2 * ·) Eq {0, 2}).Nonempty :=
  ⟨(fun n => n == 1, fun _ => false), ⟨rfl, fun k hk => by interval_cases k <;> rfl⟩, ⟨rfl, fun _ _ => rfl⟩,
    by simp⟩

theorem no_joint_history : timedJoint flipping constant (2 * ·) Eq (Set.Iic 2) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ⟨x, y⟩ ⟨⟨x0, hx⟩, ⟨y0, hy⟩, hK⟩ => ?_
  have h1 := hx 0 (by omega)
  have h2 := hy 0 (by omega)
  have h3 := hy 1 (by omega)
  have h4 := hK 1 (by simp)
  simp_all

end Examples.InteriorDisagreement

end Cascade.Histories.JointReturns
