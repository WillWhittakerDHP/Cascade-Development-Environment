import CascadeMemory.Inquiry.Resolution.LinearTargets

/-!
# What a supplied bound on the initial state adds to a full reading history

Over `ℝ` a history alone leaves a single target value or an unbounded set of them
(`consistentValues_singleton_or_unbounded`).  With the initial state known to lie within `r` of an estimate, the
target values the history leaves at date `t` have diameter at most `2 r M`, for `M` a bound of the target at `t` on
the unseen states (`ediam_values_le_of_initial_bound`).  In finite dimension, if the target tends to `0` along every
unseen state, it does so uniformly on bounded sets of unseen states (`eventually_norm_le_of_initial_bound`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Resolution.LinearTargets

open Filter Topology
open Cascade.Observation.Recovery (neverSeen mem_neverSeen)

variable {V W Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem ediam_values_le_of_initial_bound {A : V →ₗ[ℝ] V} {C : V →ₗ[ℝ] W} {F : V →ₗ[ℝ] Y} {t : ℕ} {r M : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ u ∈ neverSeen A C, ‖u‖ ≤ 2 * r → ‖F ((A ^ t) u)‖ ≤ M * ‖u‖) (x₀ xh : V) :
    Metric.ediam ((fun x => F ((A ^ t) x)) ''
      {x | (∀ k, C ((A ^ k) x) = C ((A ^ k) x₀)) ∧ ‖x - xh‖ ≤ r}) ≤ ENNReal.ofReal (2 * r * M) := by
  refine Metric.ediam_le_of_forall_dist_le ?_
  rintro _ ⟨x, ⟨hx, hxr⟩, rfl⟩ _ ⟨x', ⟨hx', hxr'⟩, rfl⟩
  have hn : ‖x - x'‖ ≤ 2 * r := by
    have := norm_sub_le (x - xh) (x' - xh)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  have := hM (x - x') (mem_neverSeen.2 fun k => by rw [map_sub, map_sub, hx, hx', sub_self]) hn
  rw [dist_eq_norm, ← map_sub, ← map_sub]
  nlinarith

theorem eventually_norm_le_of_initial_bound [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} {C : V →ₗ[ℝ] W}
    {F : V →ₗ[ℝ] Y} (h : ∀ u ∈ neverSeen A C, Tendsto (fun t => F ((A ^ t) u)) atTop (𝓝 0)) (r : ℝ) {τ : ℝ}
    (hτ : 0 < τ) : ∀ᶠ t in atTop, ∀ u ∈ neverSeen A C, ‖u‖ ≤ r → ‖F ((A ^ t) u)‖ ≤ τ := by
  let b := Module.finBasis ℝ (neverSeen A C)
  let e := LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
  have hs : Tendsto (fun t => ‖e‖ * r * ∑ i, ‖F ((A ^ t) (b i))‖) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun i _ => (h _ (b i).2).norm).const_mul (‖e‖ * r)
  filter_upwards [hs.eventually_le_const hτ] with t ht u hu hr
  refine le_trans ?_ ht
  have hu' : u = ∑ i, e ⟨u, hu⟩ i • (b i : V) := by
    have := congrArg (neverSeen A C).subtype (b.sum_equivFun ⟨u, hu⟩)
    rw [map_sum] at this
    exact this.symm
  conv_lhs => rw [hu']
  rw [map_sum, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, map_smul, norm_smul]
  gcongr
  exact (norm_le_pi_norm _ i).trans (e.le_opNorm_of_le hr)

end Cascade.Inquiry.Resolution.LinearTargets
