import Mathlib

/-!
# Point separation, joint images and marginal fields are distinct demands

Card c77a2tfr (B3-A12/A13).  On two bits, with candidate families `P = {00, 11}` and `Q = {01, 10}`:

* `coords_separate_points`: the two singleton coordinate views jointly distinguish every state.
* `marginals_equal`: each coordinate's field (image) is the same on `P` and on `Q`.
* `joint_images_differ`: the images under the one joint ordered-pair map differ.
* `parity_fields`: the single parity view answers `false` on all of `P` and `true` on all of `Q`;
  `parity_not_injective`: it does not separate points.
* `separation_not_marginal`: hence point separation by coordinates does not make the pair of separate
  marginal fields distinguish families, while a joint image (or a single non-separating view) can.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.JointImageMarginals

abbrev St := Bool × Bool

def P : Set St := {(false, false), (true, true)}
def Q : Set St := {(false, true), (true, false)}

def parity (x : St) : Bool := xor x.1 x.2

theorem coords_separate_points : Function.Injective (fun x : St => (x.1, x.2)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h; simpa using h

theorem marginals_equal : Prod.fst '' P = Prod.fst '' Q ∧ Prod.snd '' P = Prod.snd '' Q := by
  constructor <;> ext b <;> cases b <;> simp [P, Q]

theorem joint_images_differ : (fun x : St => (x.1, x.2)) '' P ≠ (fun x : St => (x.1, x.2)) '' Q := by
  intro h
  have : ((false, false) : St) ∈ (fun x : St => (x.1, x.2)) '' Q := h ▸ ⟨(false, false), by simp [P], rfl⟩
  simp [Q] at this

theorem parity_fields : parity '' P = {false} ∧ parity '' Q = {true} := by
  constructor <;> ext b <;> cases b <;> simp [P, Q, parity]

theorem parity_not_injective : ¬ Function.Injective parity := by
  intro h
  have := h (show parity (false, false) = parity (true, true) from rfl)
  simp at this

/-- **The combined contrast.** -/
theorem separation_not_marginal :
    Function.Injective (fun x : St => (x.1, x.2)) ∧
      (Prod.fst '' P = Prod.fst '' Q ∧ Prod.snd '' P = Prod.snd '' Q) ∧
      (fun x : St => (x.1, x.2)) '' P ≠ (fun x : St => (x.1, x.2)) '' Q ∧
      parity '' P ≠ parity '' Q ∧ ¬ Function.Injective parity := by
  refine ⟨coords_separate_points, marginals_equal, joint_images_differ, ?_, parity_not_injective⟩
  rw [parity_fields.1, parity_fields.2]
  simp

end RR18.JointImageMarginals
