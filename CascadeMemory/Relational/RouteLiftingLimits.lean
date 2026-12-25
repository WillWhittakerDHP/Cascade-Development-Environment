import CascadeMemory.Relational.QuotientRealizations
import Mathlib.Data.Fin.VecNotation

/-!
# Two limits on lifting coarse routes

A coarse route can fail to lift although its two ends are joined in every relation with the given image
(`route_not_lifted_ends_entailed`): another route, through classes of one member, joins them.

Whether every coarse route has a fine route between its end classes is not a condition on the classes one at a time.
No condition that reads, for each class, only the image relation and the steps into, out of and inside that class is
equivalent to it (`exchange_not_classwise`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1000

namespace Cascade.Relational.Realizations

open Relation

theorem route_not_lifted_ends_entailed :
    let r : Fin 5 → Fin 4 := ![0, 1, 1, 2, 3]
    let T : Fin 4 → Fin 4 → Prop := fun y z => (y, z) ∈ [(0, 1), (1, 3), (0, 2), (2, 3)]
    (∀ R, push r R = T → push r (ReflTransGen R) 0 3) ∧
      ∃ R, push r R = T ∧ ¬ ∃ a b c, r a = 0 ∧ r b = 1 ∧ r c = 3 ∧ R a b ∧ R b c := by
  intro r T
  refine ⟨fun R hR => push_rtc_of_forced (.inr ⟨2, ?_, .single ⟨?_, ?_⟩⟩),
    fun a b => (a, b) ∈ [(0, 1), (2, 4), (0, 3), (3, 4)], ?_, by decide⟩
  · rw [hR]; decide
  · rintro ⟨a, ha, b, hb, h⟩
    exact h ((by decide : ∀ a b, r a = 2 → r b = 2 → a = b) a b ha hb)
  · rw [hR]; decide
  · ext y z; simp only [push, r, T]; revert y z; decide

theorem exchange_of_section {X Y : Type} {f : X → Y} {R : X → X → Prop} (s : Y → X) (hs : ∀ y, f (s y) = y)
    (h : ∀ x y, push f R x y → R (s x) (s y)) :
    ExchangeInto (coR f (TransGen R)) f (Rco f R) (push f (TransGen R)) :=
  (push_tc_exact_iff f R).1 fun x y t => ⟨s x, s y, hs x, hs y, t.lift s h⟩

theorem exchange_not_classwise :
    let f : Fin 6 → Fin 4 := ![0, 1, 1, 2, 2, 3]
    ¬ ∃ P : (Fin 4 → Fin 4 → Prop) → Fin 4 → (Fin 6 → Fin 6 → Prop) → Prop, ∀ R,
      ExchangeInto (coR f (TransGen R)) f (Rco f R) (push f (TransGen R)) ↔
        ∀ y, P (push f R) y fun a b => R a b ∧ (f a = y ∨ f b = y) := by
  -- the classes are `{0}`, `{1, 2}`, `{3, 4}` and `{5}`; in `0 → 1 → 3`, `2 → 4 → 5` nothing joins the first to the
  -- last, and adding `3 → 5` or `0 → 2` joins them without a new coarse step
  rintro f ⟨P, hP⟩
  let R (l : List (Fin 6 × Fin 6)) (a b : Fin 6) : Prop := (a, b) ∈ [(0, 1), (1, 3), (2, 4), (4, 5)] ++ l
  have h1 := (hP (R [(3, 5)])).1 (exchange_of_section ![0, 1, 3, 5] (by decide) (by unfold push; decide))
  have h2 := (hP (R [(0, 2)])).1 (exchange_of_section ![0, 2, 4, 5] (by decide) (by unfold push; decide))
  have e1 : push f (R [(3, 5)]) = push f (R []) := by ext y z; simp only [push]; revert y z; decide
  have e2 : push f (R [(0, 2)]) = push f (R []) := by ext y z; simp only [push]; revert y z; decide
  have h : ∀ y, P (push f (R [])) y fun a b => R [] a b ∧ (f a = y ∨ f b = y) := by
    intro y
    by_cases hy : y < 2
    · convert e1 ▸ h1 y using 3 with a b
      revert y a b; decide
    · convert e2 ▸ h2 y using 3 with a b
      revert y a b; decide
  have step : ∀ x y, push f (R []) x y ↔ y.val = x.val + 1 := by unfold push; decide
  obtain ⟨a, c, ha, hc, t⟩ := (push_tc_exact_iff f (R [])).2 ((hP _).2 h) 0 3
    (((TransGen.single ((step 0 1).2 rfl)).tail ((step 1 2).2 rfl)).tail ((step 2 3).2 rfl))
  have : c = 1 ∨ c = 3 := by
    clear hc
    obtain rfl := (by decide : ∀ a, f a = 0 → a = 0) a ha
    induction t with
    | single h => revert h; rename_i b; revert b; decide
    | tail _ h ih => clear * - h ih; rename_i b c; revert b c; decide
  rcases this with rfl | rfl <;> exact absurd hc (by decide)

end Cascade.Relational.Realizations
