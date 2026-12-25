import Mathlib.Combinatorics.SimpleGraph.Circulant
import CascadeMemory.Agreement.CommonQuestion.ComponentFeasibility

/-!
# What the selector's reports join and what its output law decides

Links between equal counts, with their images under one common press, join the six tagged cases into one cycle
(`countLinks_iso_cycle`).  A positive output says "not off" under both wirings exactly for the output laws that are
zero with both switches open and positive with exactly one closed (`output_pos_iff_ne_off`).
-/

set_option autoImplicit false

namespace Cascade.Agreement.CommonQuestion

instance : Fintype Wiring := ⟨{.A, .B}, fun w => by cases w <;> decide⟩

instance : Fintype Pos := ⟨{.off, .one, .two}, fun s => by cases s <;> decide⟩

/-- Cases with the same count, and the images of such cases under one common press. -/
def CountLink (a b : Wiring × Pos) : Prop :=
  count a.1 a.2 = count b.1 b.2 ∨
    ∃ s t, count a.1 s = count b.1 t ∧ press s = a.2 ∧ press t = b.2

instance : DecidableRel CountLink := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem countLinks_iso_cycle :
    Nonempty (SimpleGraph.cycleGraph 6 ≃g SimpleGraph.fromRel CountLink) := by
  let c : Fin 6 → Wiring × Pos :=
    ![(.A, .off), (.B, .off), (.A, .two), (.B, .one), (.A, .one), (.B, .two)]
  refine ⟨⟨Equiv.ofBijective c (by decide), fun {i j} => ?_⟩⟩
  revert i j
  simp only [Equiv.ofBijective_apply, SimpleGraph.fromRel_adj]
  decide

theorem output_pos_iff_ne_off (n : Bool × Bool → ℕ) :
    (∀ w s, 0 < n (switches w s) ↔ s ≠ .off) ↔
      n (false, false) = 0 ∧ 0 < n (true, false) ∧ 0 < n (false, true) := by
  constructor
  · intro h
    exact ⟨by simpa [switches] using h .A .off, by simpa [switches] using h .A .one,
      by simpa [switches] using h .A .two⟩
  · rintro ⟨h0, h1, h2⟩ w s
    cases w <;> cases s <;> simp [switches, *]

end Cascade.Agreement.CommonQuestion
