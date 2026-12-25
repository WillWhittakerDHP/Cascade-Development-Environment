import CascadeMemory.Inquiry.DisturbingTests.ExperimentPlans
import CascadeMemory.Observation.Recovery.LinearRecovery

/-!
# Observers

**1. The error of a Luenberger observer.**  It obeys `e_{k+1} = (A - LC) e_k` whatever the input and the state
(`observer_error`).  If `(A - LC) ^ n = 0` the estimate is exact from step `n` on (`deadbeat_exact`).  If the error map
contracts by `ρ`, the error after `n` steps is at most `ρ ^ n` times the initial one (`contraction_bound`).  An estimate
can converge although no record resolves the current state (`ToleranceAndDecay.Decay.tolerance_settled`).

**2. Hidden modes.**  If `A v = μ v`, `C v = 0` and `|μ| ≥ 1`, then for every gain the error that starts at `v` never
drops below `‖v‖` (`no_gain_defeats_unstable_hidden_mode`).

**3. Functional observers.**  If `F A = N F + J C` and `H = F B`, the observer `z_{k+1} = N z_k + J y_k + H u_k` has
error `z_k - F x_k = N^k (z_0 - F x_0)` (`functional_observer_error`).  Such `N, J` exist iff
`ker F ⊓ ker C ≤ ker (F A)` (`functional_closure_iff`), that is, iff `(F x, C x)` resolves `F (A x)`.  With the next
reading `C A x` as well this is the kernel form of Darouach's existence condition (`darouach_closure_iff`):
`Cascade.Observation.Recovery.Observers.darouach_closure_iff` is Eq. 4 of Montanari, Duan, Aguirre and Motter, PNAS 119
(2022) e2113750119 (SRC-0331, arXiv 2201.07256v1, p. 3), credited there to Darouach; with a detectability
condition like Eq. 5 it is `FunctionalObservers.exists_stable_functional_observer_iff`.  The history of length
`dim V` satisfies the closure condition (`history_closure`); a target that two readings recover need not
(`shift_target_recoverable`, `closure_needs_augmentation`).
-/

namespace Cascade.Observation.Recovery.Observers

open Cascade.Observation Recovery Inquiry.DisturbingTests

section Algebra

variable {K V W U Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z]

/-- Luenberger observer `xh_{k+1} = A xh_k + B u_k + L (y_k - C xh_k)` driven by the true readings. -/
def est (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W) (L : W →ₗ[K] V) (u : ℕ → U)
    (x₀ xh₀ : V) : ℕ → V
  | 0 => xh₀
  | n + 1 => A (est A B C L u x₀ xh₀ n) + B (u n) +
      L (C (traj A B u x₀ n) - C (est A B C L u x₀ xh₀ n))

theorem observer_error (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W) (L : W →ₗ[K] V)
    (u : ℕ → U) (x₀ xh₀ : V) (n : ℕ) :
    traj A B u x₀ n - est A B C L u x₀ xh₀ n = ((A - L.comp C) ^ n) (x₀ - xh₀) := by
  induction n with
  | zero => simp [traj, est]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ← ih]
    simp only [traj, est, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    abel

theorem deadbeat_exact (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W) (L : W →ₗ[K] V)
    {n : ℕ} (hnil : (A - L.comp C) ^ n = 0) (u : ℕ → U) (x₀ xh₀ : V) {k : ℕ} (hk : n ≤ k) :
    est A B C L u x₀ xh₀ k = traj A B u x₀ k := by
  have h := observer_error A B C L u x₀ xh₀ k
  rw [show k = n + (k - n) by omega, pow_add, hnil, zero_mul, LinearMap.zero_apply] at h
  rw [show k = n + (k - n) by omega]
  exact (sub_eq_zero.1 h).symm

/-- The target observer `z_{k+1} = N z_k + J y_k + H u_k` driven by the true readings. -/
def zObs (N : Module.End K Z) (J : W →ₗ[K] Z) (H : U →ₗ[K] Z) (A : Module.End K V)
    (B : U →ₗ[K] V) (C : V →ₗ[K] W) (u : ℕ → U) (x₀ : V) (z₀ : Z) : ℕ → Z
  | 0 => z₀
  | n + 1 => N (zObs N J H A B C u x₀ z₀ n) + J (C (traj A B u x₀ n)) + H (u n)

theorem functional_observer_error (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W)
    (F : V →ₗ[K] Z) (N : Module.End K Z) (J : W →ₗ[K] Z) (H : U →ₗ[K] Z)
    (hclose : F.comp A = N.comp F + J.comp C) (hH : H = F.comp B) (u : ℕ → U) (x₀ : V) (z₀ : Z)
    (n : ℕ) : zObs N J H A B C u x₀ z₀ n - F (traj A B u x₀ n) = (N ^ n) (z₀ - F x₀) := by
  induction n with
  | zero => simp [zObs, traj]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ← ih]
    have hc := LinearMap.congr_fun hclose (traj A B u x₀ n)
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at hc
    simp only [zObs, traj, map_add, map_sub, hc, hH, LinearMap.comp_apply]
    abel

theorem functional_closure_iff (A : Module.End K V) (C : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    (∃ (N : Module.End K Z) (J : W →ₗ[K] Z), F.comp A = N.comp F + J.comp C) ↔
      LinearMap.ker F ⊓ LinearMap.ker C ≤ LinearMap.ker (F.comp A) :=
  exists_two_term_recovery_iff F C (F ∘ₗ A)

theorem darouach_closure_iff (A : Module.End K V) (C : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    (∃ (N : Module.End K Z) (J₁ J₂ : W →ₗ[K] Z),
        F.comp A = N.comp F + J₁.comp C + J₂.comp (C.comp A)) ↔
      LinearMap.ker F ⊓ LinearMap.ker C ⊓ LinearMap.ker (C.comp A) ≤ LinearMap.ker (F.comp A) := by
  rw [← LinearMap.ker_prod, ← exists_two_term_recovery_iff]
  refine ⟨fun ⟨N, J, J', h⟩ => ⟨N.coprod J, J', by rw [h, LinearMap.coprod_comp_prod]⟩,
    fun ⟨R, J', h⟩ => ⟨R ∘ₗ .inl K Z W, R ∘ₗ .inr K Z W, J', ?_⟩⟩
  rw [h, ← LinearMap.coprod_comp_prod (R ∘ₗ .inl K Z W) (R ∘ₗ .inr K Z W) F C, ← LinearMap.comp_coprod,
    LinearMap.coprod_inl_inr, LinearMap.comp_id]

theorem history_closure [FiniteDimensional K V] (A : Module.End K V) (C : V →ₗ[K] W) :
    LinearMap.ker (histMap A C (Module.finrank K V)) ⊓ LinearMap.ker C ≤
      LinearMap.ker ((histMap A C (Module.finrank K V)).comp A) := by
  rintro x ⟨hx, -⟩
  rw [ker_histMap] at hx
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker, ker_histMap]
  exact ((unobSub_succ_iff A C _ x).1 (unob_stable_at_finrank A C hx)).2

end Algebra

/-! ### Functional observability does not give closure for the target itself

`A(x₁,x₂,x₃) = (x₂,x₃,0)`, `C x = x₁`: fully observable, so `F x = x₂` is recoverable, but
`(F, C)` does not determine `F A`.  The target `F₀ = (x₂, x₃)` satisfies the closure condition. -/

section Augment

/-- The shift dynamics. -/
def Ash : Module.End ℚ (ℚ × ℚ × ℚ) where
  toFun x := (x.2.1, x.2.2, 0)
  map_add' x y := by simp
  map_smul' c x := by simp

def Csh : ℚ × ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ (ℚ × ℚ)
def Fsh : ℚ × ℚ × ℚ →ₗ[ℚ] ℚ := (LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))
def F0sh : ℚ × ℚ × ℚ →ₗ[ℚ] ℚ × ℚ := LinearMap.snd ℚ ℚ (ℚ × ℚ)

theorem shift_target_recoverable : Resolves Set.univ (histMap Ash Csh 2) Fsh := by
  intro x _ x' _ h
  have := congrFun h ⟨1, by norm_num⟩
  simpa [histMap, Ash, Csh, Fsh] using this

theorem closure_needs_augmentation :
    ¬ (LinearMap.ker Fsh ⊓ LinearMap.ker Csh ≤ LinearMap.ker (Fsh.comp Ash)) ∧
      LinearMap.ker F0sh ⊓ LinearMap.ker Csh ≤ LinearMap.ker (F0sh.comp Ash) := by
  refine ⟨fun h => ?_, ?_⟩
  · have hx : ((0, 0, 1) : ℚ × ℚ × ℚ) ∈ LinearMap.ker Fsh ⊓ LinearMap.ker Csh := by
      refine ⟨?_, ?_⟩ <;> simp [Fsh, Csh]
    have := h hx
    simp [Fsh, Ash] at this
  · intro x hx
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
    obtain ⟨a, b, c⟩ := x
    rw [LinearMap.mem_ker] at h1 h2 ⊢
    simp [F0sh, Csh, Ash] at h1 h2 ⊢
    exact h1.2

end Augment

/-! ## Convergence and hidden modes in real normed spaces -/

section Normed

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem contraction_bound (T : V →ₗ[ℝ] V) {ρ : ℝ} (hρ : 0 ≤ ρ) (hT : ∀ v, ‖T v‖ ≤ ρ * ‖v‖)
    (e₀ : V) (n : ℕ) : ‖(T ^ n) e₀‖ ≤ ρ ^ n * ‖e₀‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    calc ‖T ((T ^ n) e₀)‖ ≤ ρ * ‖(T ^ n) e₀‖ := hT _
      _ ≤ ρ * (ρ ^ n * ‖e₀‖) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (n + 1) * ‖e₀‖ := by ring

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem no_gain_defeats_unstable_hidden_mode (A : V →ₗ[ℝ] V) (C : V →ₗ[ℝ] W) {μ : ℝ} {v : V}
    (hv : A v = μ • v) (hC : C v = 0) (hμ : 1 ≤ |μ|) (L : W →ₗ[ℝ] V) (n : ℕ) :
    ((A - L.comp C) ^ n) v = μ ^ n • v ∧ ‖v‖ ≤ ‖((A - L.comp C) ^ n) v‖ := by
  have hstep : (A - L.comp C) v = μ • v := by simp [hv, hC]
  have hpow : ∀ n, ((A - L.comp C) ^ n) v = μ ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hstep, smul_smul, ← pow_succ]
  refine ⟨hpow n, ?_⟩
  rw [hpow, norm_smul, Real.norm_eq_abs, abs_pow]
  have : 1 ≤ |μ| ^ n := one_le_pow₀ hμ
  nlinarith [norm_nonneg v]

end Normed

end Cascade.Observation.Recovery.Observers
