import CascadeMemory.Observation.Calibration.Accounts

/-!
# Same reading from two observers, same condition of the item

`r` is sameness of condition, for instance future equivalence (`Dynamics.FutureEquivalence.FutEq f h`).

* Where readings are value plus offset and `D` is the set of admitted pairs of offsets, equal readings warrant sameness
  iff `D` excludes every difference of the two offsets that equals a difference of value between two conditions that are
  not the same (`equal_readings_warrant_iff`).
* Let `r` be an equivalence and let both observers read one item, in condition `z`.  Findings with these two readings
  warrant the same condition iff each observer's reading does so by itself (`common_item_warrants_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Calibration

variable {X : Type*} {r : X → X → Prop}

theorem equal_readings_warrant_iff {G : Type*} [AddCommGroup G] {v : X → G} {D : Set (G × G)} :
    (∀ e ∈ D, ∀ x y, v x + e.1 = v y + e.2 → r x y) ↔ ∀ x y, ¬ r x y → ∀ e ∈ D, e.2 - e.1 ≠ v x - v y := by
  have h (x y) (e : G × G) : e.2 - e.1 = v x - v y ↔ v x + e.1 = v y + e.2 := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm e.2, eq_comm]
  simp only [ne_eq, h]
  exact ⟨fun H x y hr e he hv => hr (H e he x y hv), fun H e he x y hv => by_contra fun hr => H x y hr e he hv⟩

theorem common_item_warrants_iff (hr : Equivalence r) {O O' : Type*} (g : X → O) (g' : X → O') (z : X) :
    (∀ x y, g x = g z → g' y = g' z → r x y) ↔ (∀ x, g x = g z → r x z) ∧ ∀ y, g' y = g' z → r y z :=
  ⟨fun h => ⟨fun x hx => h x z hx rfl, fun y hy => hr.symm (h z y rfl hy)⟩,
    fun h x y hx hy => hr.trans (h.1 x hx) (hr.symm (h.2 y hy))⟩

end Cascade.Observation.Calibration
