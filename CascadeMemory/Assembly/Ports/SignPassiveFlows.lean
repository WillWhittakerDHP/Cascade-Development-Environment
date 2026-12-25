import CascadeMemory.Answer.Coarse.CoarseRecordFields
import CascadeMemory.Observation.Recovery.PotentialReadings

/-!
# The sign of drop times flow on a graph and over a step

On a finite directed graph with node potentials, if the flows balance at every node, and drop times flow is positive in
each part that carries flow, no part carries any (`flow_eq_zero_of_balanced`).

In a conserving step a difference `d` between two stores falls by the amount transferred times `x + y`, their level
changes per unit.  Under a sign-passive law, a step that takes no more than the stored difference does not reverse it,
and lowers it exactly when something flows (`step_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

open Answer.Coarse Observation.Recovery.PotentialReadings

theorem flow_eq_zero_of_balanced {R V E : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] [Fintype V] [Fintype E]
    [DecidableEq V] {src tgt : E → V} {σ : V → R} {i : E → R} (hb : ∀ x, div src tgt i x = 0)
    (hi : ∀ e, i e ≠ 0 → 0 < (σ (src e) - σ (tgt e)) * i e) (e : E) : i e = 0 := by
  have h0 := val_eq_sum_div src tgt i σ
  simp only [hb, zero_mul, Finset.sum_const_zero, val, mul_comm (i _)] at h0
  by_contra h
  refine (hi e h).ne' ((Finset.sum_eq_zero_iff_of_nonneg fun e _ => ?_).1 h0 e (Finset.mem_univ e))
  by_cases h : i e = 0
  · simp [h]
  · exact (hi e h).le

theorem step_iff {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {L : K → K → Prop} (hL : SignPassive L)
    {d i x y : K} (hd : 0 < d) (h : L d i) (hx : 0 < x) (hy : 0 < y) (hstep : i * (x + y) ≤ d) :
    0 ≤ d - i * (x + y) ∧ d - i * (x + y) ≤ d ∧ (d - i * (x + y) < d ↔ i ≠ 0) := by
  have hi : 0 ≤ i := nonneg_of_mul_nonneg_right (hL.2 d i h) hd
  have hxy := add_pos hx hy
  refine ⟨sub_nonneg.2 hstep, sub_le_self _ (mul_nonneg hi hxy.le), ?_⟩
  rw [sub_lt_self_iff, mul_pos_iff_of_pos_right hxy, hi.lt_iff_ne']

end Cascade.Assembly.Ports
