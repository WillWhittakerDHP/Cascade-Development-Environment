import CascadeMemory.Assembly.Ports.SignPassiveFlows

/-!
# Retained flow can reverse the difference between two stores

Two stores differ by `d`, and a conserving step lowers the difference by the flow times `x + y`, their level changes per
unit, as in `step_iff`.  Here `x + y = 1`.

If the flow keeps its last value and changes by the present difference, then from rest at `d > 0` the first step brings
the difference to `0` with the flow still `d`, and the second carries it to `-d`.  The course has period `6`, and its
flow is not a function of the present difference.  With no retained flow, the law that the flow equals the present
difference is sign-passive, takes no more than the stored difference from any `e > 0`, and leaves `0`
(`retained_flow_reverses`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

open Answer.Coarse

theorem retained_flow_reverses {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {d x y : K} (hd : 0 < d)
    (hxy : x + y = 1) :
    let step : K × K → K × K := fun p => (p.1 - (p.2 + p.1) * (x + y), p.2 + p.1)
    step (d, 0) = (0, d) ∧ step^[2] (d, 0) = (-d, d) ∧ step^[6] (d, 0) = (d, 0) ∧
      (¬ ∃ f : K → K, ∀ n, (step^[n + 1] (d, 0)).2 = f (step^[n] (d, 0)).1) ∧
      SignPassive (fun e i : K => i = e) ∧ ∀ e : K, 0 < e → e * (x + y) ≤ e ∧ e - e * (x + y) = 0 := by
  simp only [hxy, mul_one]
  refine ⟨by simp, by simp, by simp, fun ⟨f, h⟩ => ?_, ⟨rfl, ?_⟩, fun e _ => ⟨le_rfl, sub_self e⟩⟩
  · have h0 := h 0
    have h5 := h 5
    simp at h0 h5
    exact hd.ne' (h0.trans h5.symm)
  · rintro e _ rfl
    exact mul_self_nonneg _

end Cascade.Assembly.Ports
