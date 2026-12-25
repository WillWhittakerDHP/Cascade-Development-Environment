import Mathlib
import Cascade.Assembly

/-!
# An invertible mixing of coordinates turns a nonrectangular criterion into a unary one

On two bits, `A = {x ≠ y}` is not rectangular (`Cascade.Assembly.Rect`: not a conjunction of unary
conditions); the involution `(x, y) ↦ (x xor y, y)` carries it to `{u = true}`, which is unary.  Flipping
`y` alone changes both new coordinates (`local_change_not_local`).
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cascade.Form.Splits.Recoding.XorRecoding

open Cascade.Assembly (Rect)

def A : Set (Bool × Bool) := {p | p.1 ≠ p.2}

/-- The recoding `u = x xor y`, `v = y`. -/
def φ (p : Bool × Bool) : Bool × Bool := (xor p.1 p.2, p.2)

theorem φ_involutive : Function.Involutive φ := by
  rintro ⟨x, y⟩; cases x <;> cases y <;> rfl

theorem not_rect : ¬ Rect A := by
  intro h
  have := h (true, false) (by simp [A]) (false, true) (by simp [A])
  simp [A] at this

theorem image_eq : φ '' A = {q | q.1 = true} := by
  ext ⟨u, v⟩
  simp only [Set.mem_image, A, Set.mem_setOf_eq, Prod.exists, φ, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, hxy, rfl, rfl⟩
    cases x <;> cases y <;> simp_all
  · intro hu
    subst hu
    exact ⟨!v, v, by cases v <;> simp, by cases v <;> simp, rfl⟩

theorem rect_image : Rect (φ '' A) := by
  rw [image_eq]
  intro p hp q _
  exact hp

theorem local_change_not_local (x y : Bool) :
    (φ (x, !y)).1 ≠ (φ (x, y)).1 ∧ (φ (x, !y)).2 ≠ (φ (x, y)).2 := by
  cases x <;> cases y <;> simp [φ]

end Cascade.Form.Splits.Recoding.XorRecoding
