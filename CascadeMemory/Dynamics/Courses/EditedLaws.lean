import CascadeMemory.Dynamics.Courses.Excursions

/-!
# An edit of the law: available, permitted and active routes

An intervention replaces the law `R` by `R'`, which agrees with it at presents outside the edited region `E`.  A route
`r` of `n` steps is *available* under a law when each step is lawful (`PathIn R n r`), *permitted* when each step
satisfies a separately given permission (`PathIn P n r`), and *active* in a history `s` when `s` runs along it from
some occasion.  A route that avoids `E` is available after the edit iff it was before (`available_off_edit`).
If `R'` is deterministic, a history repeats under it for as long as it has avoided `E` (`history_off_edit`); a route
that avoids `E` can still cease to be active (`available_permitted_active`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Courses

theorem available_off_edit {X : Type} {R R' : X → X → Prop} {E : Set X} (hE : ∀ x ∉ E, ∀ y, R x y ↔ R' x y) {n : ℕ}
    {r : ℕ → X} (hr : ∀ k < n, r k ∉ E) : PathIn R n r ↔ PathIn R' n r :=
  forall₂_congr fun k hk => hE _ (hr k hk) _

theorem history_off_edit {X : Type} {R R' : X → X → Prop} {E : Set X} (hE : ∀ x ∉ E, ∀ y, R x y ↔ R' x y)
    (hdet : ∀ x y y', R' x y → R' x y' → y = y') {n : ℕ} {s s' : ℕ → X} (hs : PathIn R n s) (hs' : PathIn R' n s')
    (h0 : s' 0 = s 0) (hn : ∀ k < n, s k ∉ E) : ∀ k ≤ n, s' k = s k := by
  intro k hk
  induction k with
  | zero => exact h0
  | succ k ih =>
    have h := hs' k hk
    rw [ih (by omega)] at h
    exact hdet _ _ _ h ((available_off_edit hE hn).1 hs k hk)

theorem available_permitted_active :
    ∃ R R' P : Fin 3 → Fin 3 → Prop, (∀ x ≠ 0, ∀ y, R x y ↔ R' x y) ∧ (R 1 2 ∧ R' 1 2 ∧ P 1 2) ∧
      (∀ s : ℕ → Fin 3, s 0 = 0 → (∀ k, R (s k) (s (k + 1))) → s 1 = 1 ∧ s 2 = 2) ∧
      (∀ s : ℕ → Fin 3, s 0 = 0 → (∀ k, R' (s k) (s (k + 1))) → ∀ k, s k ≠ 1) ∧
      (R 0 1 ∧ ¬ P 0 1) ∧ P 0 2 ∧ ¬ R 0 2 ∧ ¬ R' 0 2 := by
  refine ⟨fun x y => y = (![1, 2, 2] : Fin 3 → Fin 3) x, fun x y => y = (![0, 2, 2] : Fin 3 → Fin 3) x,
    fun _ y => y = 2, by decide, by decide, fun s h0 hs => ?_, fun s h0 hs k => ?_, by decide, by decide, by decide,
    by decide⟩
  · have h1 : s 1 = 1 := by simpa [h0] using hs 0
    exact ⟨h1, by simpa [h1] using hs 1⟩
  · have : s k = 0 := by
      induction k with
      | zero => exact h0
      | succ k ih => simpa [ih] using hs k
    simp [this]

end Cascade.Dynamics.Courses
