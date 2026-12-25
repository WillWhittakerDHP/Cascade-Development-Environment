import CascadeMemory.Observation.ReadingVerdicts.Settlement
import CascadeMemory.Observation.Recovery.DecoderGains

/-!
# Accuracy of an estimate and settlement of a criterion

An estimate within `r` of every compatible value settles `x ≤ c` at the readings where it lies more than `r` from `c`
(`settledAt_of_accurate`).  The condition is not necessary (`settled_within_radius`), and accuracy at every reading does
not settle every reading (`accurate_everywhere_open_at_zero`).

A guard `R w + κ ε` is the exact supremum of the compatible values exactly when some compatible condition `x` has
`R (O x - w) = κ ε`, for a linear reading of a finite-dimensional space and a linear decoder `R` of gain at most `κ`
(`guard_exact_iff`).  For a linear reading into a real normed space, if the target is bounded above on the compatible
conditions and some condition reads strictly within `ε` of `w`, there is a decoder of the target whose guard, with its
norm for `κ`, is exact at `w` (`exists_guard_isLUB`); without such a condition there may be none
(`Recovery.not_exists_guard_le_of_boundary`).
-/

set_option autoImplicit false

namespace Cascade.Observation.ReadingVerdicts.Accuracy

open Set

theorem settledAt_of_accurate {X W : Type*} {Γ : Set X} {P : X → W → Prop} {f : X → ℝ} {w : W} {e r c : ℝ}
    (h : ∀ v ∈ values Γ P f w, |v - e| ≤ r) (hc : r < |e - c|) : SettledAt Γ P f (Iic c) w := by
  rcases lt_abs.1 hc with hc | hc
  · exact .inr fun v hv => not_le.2 (by linarith [(abs_le.1 (h v hv)).1] : c < v)
  · exact .inl fun v hv => show v ≤ c by linarith [(abs_le.1 (h v hv)).2]

theorem accurate_everywhere_open_at_zero :
    (∀ w, ∀ v ∈ values (Icc (-1) 1) (fun x w : ℝ => |w - x| ≤ 1 / 2) id w, |v - w| ≤ 1 / 2) ∧
      ReadingVerdicts.IsOpen (values (Icc (-1) 1) (fun x w : ℝ => |w - x| ≤ 1 / 2) id 0) (Iic 0) := by
  refine ⟨?_, ⟨0, ⟨0, ⟨by simp, by norm_num⟩, rfl⟩, self_mem_Iic⟩,
    ⟨1 / 2, ⟨1 / 2, ⟨by norm_num, by norm_num [abs_of_pos]⟩, rfl⟩, by norm_num⟩⟩
  rintro w _ ⟨x, hx, rfl⟩
  exact abs_sub_comm w x ▸ hx.2

theorem settled_within_radius :
    (∀ w, SettledAt {0, 1} (fun x w : ℝ => x = w) id (Iic (1 / 2)) w) ∧
      (∀ w, ∀ v ∈ values {0, 1} (fun x w : ℝ => x = w) id w, |v - w| ≤ 10) ∧
      ∀ w ∈ ({0, 1} : Set ℝ), |w - 1 / 2| < 10 := by
  refine ⟨settled_exact_of_factor id fun _ _ => rfl, ?_, ?_⟩
  · rintro _ _ ⟨x, ⟨_, rfl⟩, rfl⟩; simp
  · rintro w (rfl | rfl) <;> norm_num [abs_lt]

theorem guard_exact_iff {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {O : V →ₗ[ℝ] W} {R : W →ₗ[ℝ] ℝ} {κ ε : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ z, ‖R z‖ ≤ κ * ‖z‖) (w : W) :
    IsLUB (values univ (fun x w => ‖O x - w‖ ≤ ε) (R ∘ O) w) (R w + κ * ε) ↔
      ∃ x, ‖O x - w‖ ≤ ε ∧ R (O x - w) = κ * ε := by
  constructor
  · intro h
    have hne : (values univ (fun x w => ‖O x - w‖ ≤ ε) (R ∘ O) w).Nonempty := h.nonempty
    have hcomp : IsCompact (values univ (fun x w => ‖O x - w‖ ≤ ε) (R ∘ O) w) := by
      have hK : IsCompact ((↑) ⁻¹' Metric.closedBall w ε : Set (LinearMap.range O)) :=
        Metric.isCompact_of_isClosed_isBounded (Metric.isClosed_closedBall.preimage continuous_subtype_val)
          (isometry_subtype_coe.antilipschitz.isBounded_preimage Metric.isBounded_closedBall)
      convert hK.image (R.comp (LinearMap.range O).subtype).continuous_of_finiteDimensional using 1
      ext v; simp [values, compat, dist_eq_norm]
    obtain ⟨x, ⟨_, hx⟩, he⟩ := h.mem_of_isClosed hne hcomp.isClosed
    exact ⟨x, hx, by rw [map_sub]; simp only [Function.comp] at he; linarith⟩
  · rintro ⟨x, hx, he⟩
    refine ⟨?_, fun u hu => ?_⟩
    · rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
      have := (le_abs_self _).trans ((hκ (O y - w)).trans (mul_le_mul_of_nonneg_left hy hκ0))
      rw [map_sub] at this
      simp only [Function.comp]; linarith
    · have := hu ⟨x, ⟨trivial, hx⟩, rfl⟩
      rw [map_sub] at he
      simp only [Function.comp] at this; linarith

theorem exists_guard_isLUB {V W : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (O : V →ₗ[ℝ] W) (f : V →ₗ[ℝ] ℝ) {w : W} {ε : ℝ} (hw : ∃ x, ‖O x - w‖ < ε)
    (hb : BddAbove (values univ (fun x w => ‖O x - w‖ ≤ ε) f w)) :
    ∃ R : W →L[ℝ] ℝ, R.toLinearMap ∘ₗ O = f ∧
      IsLUB (values univ (fun x w => ‖O x - w‖ ≤ ε) f w) (R w + ‖R‖ * ε) := by
  obtain ⟨R, rfl, h⟩ := Recovery.exists_guard_le O f hw fun x hx => le_csSup hb ⟨x, ⟨trivial, hx⟩, rfl⟩
  refine ⟨R, rfl, ?_, fun u hu => h.trans (csSup_le ?_ hu)⟩
  · rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
    have := (le_abs_self _).trans (R.le_opNorm_of_le hx)
    rwa [map_sub, sub_le_iff_le_add'] at this
  · obtain ⟨x, hx⟩ := hw
    exact ⟨_, x, ⟨trivial, hx.le⟩, rfl⟩

end Cascade.Observation.ReadingVerdicts.Accuracy
