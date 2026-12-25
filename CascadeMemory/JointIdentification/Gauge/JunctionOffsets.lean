import CascadeMemory.JointIdentification.Gauge.TraceOffsets

/-!
# Aligning two records by a junction law

Two members meet at a junction: they have one potential `v` there and their signed flows `i` sum to zero
(`Assembly.Ports.Junction` with a closed supply).  Their records are kept by separate clocks.  From one offset at which
the law holds at all times, the others differ by the common periods of potential and flow (`junction_aligns_iff`).
-/

set_option autoImplicit false

namespace Cascade.JointIdentification.Gauge

theorem junction_aligns_iff {G V I : Type*} [AddCommGroup G] [AddGroup I] {v v' : G → V} {i i' : G → I} {d₀ : G}
    (h : ∀ t, v (t + d₀) = v' t ∧ i (t + d₀) + i' t = 0) (d : G) :
    (∀ t, v (t + d) = v' t ∧ i (t + d) + i' t = 0) ↔
      Function.Periodic v (d - d₀) ∧ Function.Periodic i (d - d₀) := by
  have := aligns_iff (g := fun t => (v t, i t)) (f := fun t => (v' t, -i' t)) (d₀ := d₀)
    (fun t => Prod.ext (h t).1.symm (eq_neg_of_add_eq_zero_left (h t).2).symm) d
  simpa [Function.Periodic, Prod.ext_iff, forall_and, add_eq_zero_iff_eq_neg] using this

end Cascade.JointIdentification.Gauge
