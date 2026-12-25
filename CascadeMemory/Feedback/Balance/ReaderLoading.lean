import Mathlib
import CascadeMemory.Assembly.Ports.AffineWriterReader
import CascadeMemory.Assembly.Ports.Junctions

/-!
# The feedback balance is a junction with zero total flow

A writer at drive `u` whose value falls by `h` per unit of flow, `v = u - h i`, is read by a reader that draws the
flow `j` with `p j = t v`.  Joined with `i = j`, their states are the balances of the loop `p s = t (u - h s)`
(`conserving_iff_balance`).  Counting both flows as drawn from the shared value, the writer's is `-i`, and the same
balances are the states of the two-member `Assembly.Ports.Junction` whose supply admits only zero total flow
(`mem_junction_iff_balance`).  Both hold for any `p` and `t`.  For a linear reader the conserving assembly `Cons` of
`Assembly.Ports` is therefore a linear loop (`mem_Cons_iff_balance`).
-/

set_option autoImplicit false

namespace Cascade.Feedback.Balance

open Assembly.Ports Assembly.Ports.AffineWriterReader

theorem conserving_iff_balance {p t : ℝ → ℝ} {h u : ℝ} (m : St ℝ) :
    wport m ∈ W u h ∧ p m.2.2 = t m.1 ∧ m.2.1 = m.2.2 ↔ ∃ s, p s = t (u - h * s) ∧ m = (u - h * s, s, s) := by
  obtain ⟨v, i, j⟩ := m
  constructor
  · rintro ⟨rfl : v = u - h * i, e, rfl : i = j⟩
    exact ⟨i, e, rfl⟩
  · rintro ⟨s, e, he⟩
    obtain ⟨rfl, rfl, rfl⟩ : v = u - h * s ∧ i = s ∧ j = s := by simpa using he
    exact ⟨rfl, e, rfl⟩

theorem mem_Cons_iff_balance {g h u : ℝ} (m : St ℝ) :
    m ∈ Cons u h g ↔ ∃ s, s = g * (u - h * s) ∧ m = (u - h * s, s, s) :=
  conserving_iff_balance (p := id) (t := (g * ·)) m

theorem mem_junction_iff_balance {p t : ℝ → ℝ} {h u : ℝ} (m : ℝ × (Fin 2 → ℝ)) :
    m ∈ Junction {q : ℝ × ℝ | q.2 = 0} ![{q | q.1 = u + h * q.2}, {q | p q.2 = t q.1}] ↔
      ∃ s, p s = t (u - h * s) ∧ m = (u - h * s, ![-s, s]) := by
  obtain ⟨v, j⟩ := m
  simp only [Junction, Set.mem_setOf_eq, Fin.sum_univ_two, Fin.forall_fin_two]
  constructor
  · rintro ⟨h0, h1, h2⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_setOf_eq] at h1 h2
    have e : j 0 = -j 1 := by linarith
    have hv : v = u - h * j 1 := by rw [h1, e]; ring
    refine ⟨j 1, hv ▸ h2, Prod.ext hv ?_⟩
    ext i; fin_cases i <;> simp [e]
  · rintro ⟨s, e, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨by simp, by simp [sub_eq_add_neg], by simpa using e⟩

end Cascade.Feedback.Balance
