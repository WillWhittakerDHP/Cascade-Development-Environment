import Cascade.Observation
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Tactic.Abel

/-!
# Relative positions and units

A quantity `p` borne by each bearer gives the relative positions `p b - p a`. These answer exactly the questions that do
not change when every bearer's quantity is shifted by the same amount (`relativePosition_resolves_iff`).

A unit is the map from numbers to the values they report. When distinct numbers name distinct values in one of two
reports, equality of numbers stands for equality of values, whatever the numbers, exactly when both reports use one map
(`numbers_compare_iff_same_unit`).
-/

set_option autoImplicit false

namespace Cascade.Quantities

theorem relativePosition_resolves_iff {B G A : Type} [Nonempty B] [AddCommGroup G] (q : (B → G) → A) :
    Observation.Resolves Set.univ (fun (p : B → G) a b => p b - p a) q ↔ ∀ p c, q (fun a => p a + c) = q p := by
  refine ⟨fun h p c => h _ trivial _ trivial (by funext a b; simp), fun h p _ p' _ e => ?_⟩
  obtain ⟨o⟩ := ‹Nonempty B›
  rw [← h p' (p o - p' o)]
  congr 1
  funext b
  have : p b - p o = p' b - p' o := congrFun (congrFun e o) b
  rw [← sub_add_cancel (p b) (p o), this]
  abel

theorem relativePosition_resolves_between {B G : Type} [Nonempty B] [AddCommGroup G] [LE G] [AddRightMono G]
    [AddRightReflectLE G] (a b c : B) : Observation.Resolves Set.univ (fun (p : B → G) a b => p b - p a)
      fun p => p a ≤ p b ∧ p b ≤ p c :=
  (relativePosition_resolves_iff _).2 fun p d => by simp

theorem relativePosition_not_resolves_level {B G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [Nontrivial G] (a : B) (l : G) :
    ¬ Observation.Resolves Set.univ (fun (p : B → G) a b => p b - p a) fun p => l ≤ p a := by
  have : Nonempty B := ⟨a⟩
  obtain ⟨d, hd⟩ := exists_zero_lt (α := G)
  rw [relativePosition_resolves_iff]
  intro h
  have := h (fun _ => l) (-d)
  simp only [le_refl, eq_iff_iff, iff_true] at this
  exact absurd this (by simpa using hd)

theorem numbers_compare_iff_same_unit {N V : Type*} {u v : N → V} (hu : Function.Injective u) :
    (∀ a b, u a = v b ↔ a = b) ↔ u = v :=
  ⟨fun h => funext fun a => (h a a).2 rfl, fun h _ _ => h ▸ hu.eq_iff⟩

end Cascade.Quantities
