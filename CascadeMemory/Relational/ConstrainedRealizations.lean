import CascadeMemory.Relational.QuotientRealizations

/-!
# Extreme realizations under a constraint

Among all relations with a given image along `r`, the largest is `pull r T`, and one with the fewest routes keeps the
points of arrival and departure apart in every class of several members.  A constraint on the relations admitted can
exclude either while some realization meets it.  In one example, admitting no cycles, at most one step out of a point,
or only steps inside given parts excludes the largest, and symmetry excludes every relation that keeps the points apart
(`constraints_exclude_extremes`).
-/

set_option autoImplicit false

namespace Cascade.Relational.Realizations

open Relation

theorem constraints_exclude_extremes :
    let r : Fin 3 → Bool := (· == 2)
    let T : Bool → Bool → Prop := (· ≠ ·)
    let Acyclic := fun R : Fin 3 → Fin 3 → Prop => ∀ a, ¬ TransGen R a a
    let OneOut := fun R : Fin 3 → Fin 3 → Prop => ∀ a b c, R a b → R a c → b = c
    let InParts := fun R : Fin 3 → Fin 3 → Prop => ∀ a b, R a b → (a = 1 ↔ b = 1)
    (∃ R, push r R = T ∧ Acyclic R) ∧ (∃ R, push r R = T ∧ Symmetric R ∧ OneOut R ∧ InParts R) ∧
      ¬ Acyclic (pull r T) ∧ ¬ OneOut (pull r T) ∧ ¬ InParts (pull r T) ∧
      ∀ R, push r R = T → (∀ a b c, (r ⁻¹' {r a}).Nontrivial → R b a → ¬ R a c) → ¬ Symmetric R := by
  intro r T Acyclic OneOut InParts
  refine ⟨⟨fun a b => a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 1, ?_, fun a h => ?_⟩,
    ⟨fun a b => a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0, ?_, ?_, ?_, ?_⟩,
    fun h => ?_, fun h => ?_, fun h => ?_, fun R hR hp hs => ?_⟩
  · ext y z; simp only [push, r, T]; revert y z; decide
  · have step : ∀ a b c : Fin 3, (a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 1) → c = b ∨ b = 2 ∧ c = 1 → a ≠ c := by decide
    obtain ⟨b, h, h'⟩ := TransGen.head'_iff.1 h
    rcases reflTransGen_iff_eq_or_transGen.1 h' with rfl | h'
    · exact step _ _ _ h (.inl rfl) rfl
    · suffices ∀ c, TransGen (fun a b : Fin 3 => a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 1) b c → b = 0 ∨ b = 2 ∧ c = 1 by
        rcases this _ h' with rfl | h'
        · exact absurd h (by simp)
        · exact step _ _ _ h (.inr h') rfl
      intro c h
      induction h with
      | single h => revert h; clear * -; revert b; rename_i c; revert c; decide
      | tail _ h ih => clear * - h ih; rename_i c d; revert b c d; decide
  · ext y z; simp only [push, r, T]; revert y z; decide
  · intro a b; revert a b; decide
  · intro a b c; revert a b c; decide
  · intro a b; revert a b; decide
  · exact h 0 (.tail (b := 2) (.single (by simp [pull, r, T])) (by simp [pull, r, T]))
  · exact absurd (h 2 0 1 (by simp [pull, r, T]) (by simp [pull, r, T])) (by decide)
  · exact absurd (h 1 2 (by simp [pull, r, T])) (by decide)
  · obtain ⟨a, b, ha, -, h⟩ : push r R false true := hR ▸ Bool.false_ne_true
    exact hp a b b ⟨0, by simp [ha, r], 1, by simp [ha, r], by decide⟩ (hs h) h

end Cascade.Relational.Realizations
