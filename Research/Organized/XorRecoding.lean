import Mathlib

/-!
# An invertible mixing of coordinates turns a nonrectangular criterion into a unary one

Card j6fbh7z7 (B3-A08).  On two bits, `A = {x ≠ y}` is not rectangular (not a conjunction of unary
conditions); the involution `(x, y) ↦ (x xor y, y)` carries it to `{u = true}`, which is unary.  Flipping
`y` alone (a single-coordinate intervention in the original presentation) changes both new coordinates.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.XorRecoding

/-- Rectangularity on two coordinates (two-group splitting). -/
def Rect (A : Set (Bool × Bool)) : Prop := ∀ p ∈ A, ∀ q ∈ A, (p.1, q.2) ∈ A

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

/-- **In the new coordinates the criterion is unary** (`u = true`, any `v`), hence rectangular. -/
theorem rect_image : Rect (φ '' A) := by
  rw [image_eq]
  intro p hp q _
  exact hp

/-- Flipping `y` alone changes both recoded coordinates. -/
theorem local_change_not_local (x y : Bool) :
    (φ (x, !y)).1 ≠ (φ (x, y)).1 ∧ (φ (x, !y)).2 ≠ (φ (x, y)).2 := by
  cases x <;> cases y <;> simp [φ]

end RR18.XorRecoding
