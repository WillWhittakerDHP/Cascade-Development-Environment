import COMMISSIONS.«B3-A09».inquiry.LinearRecovery

/-!
# Observers: reconstruction as a dynamical process (B3-A09, on locked N-r2)

Nothing here is adopted.  Åström–Murray motivate observers by the fragility of reconstruction
through output derivatives: an observable system *can* be reconstructed, but a practical
reconstruction runs a copy of the model corrected by the reading.  The observer answers a
different question from `Resolves`: not "is the target a function of the record?" but "does a
recursive estimate converge to it, and how fast?"

**1. The error forgets the input and the state** (`observer_error`): with a known input, the
estimation error obeys `e_{k+1} = (A - LC) e_k` whatever the input and the true trajectory.
This is why observer design separates from control design.

**2. Three things the error dynamics can earn.**  A nilpotent error map gives *exact* recovery of
the current state after finitely many steps (`deadbeat_exact`).  A contraction gives geometric
convergence (`contraction_bound`).  Convergence alone earns a bound *relative to the unknown initial
error*, not a settled answer: a decaying unobserved system is "estimated" by ignoring the reading
while its current state is never resolved by the record (`asymptotic_without_resolution`).

**3. Detectability is necessary.**  A real unobserved mode that does not decay defeats every
observer gain (`no_gain_defeats_unstable_hidden_mode`).  The critic's `gain_invisible_on_neverSeen`
generalizes this to every mode, over any field: on the never-seen subspace `(A − LC)ⁿ = Aⁿ` for
every gain.

**4. Functional observers are resolution one step up.**  A target observer `z_{k+1} = N z_k +
J y_k + H u_k` with error `z_k - F x_k = N^k (z_0 - F x_0)` exists in *algebraic* form exactly when
`F A = N F + J C` (`functional_observer_error`), and such `N, J` exist iff
`ker F ⊓ ker C ≤ ker (F A)` (`functional_closure_iff`) — i.e. iff `(F x, C x)` *resolves* `F (A x)`.
Darouach's existence condition (PNAS 2022, Eq. 4, in kernel form; the row-rank/kernel duality is
not formalized), which also uses the next reading, is the same statement with `(F x, C x, C A x)`
(`darouach_closure_iff`); the critic's `darouach_iff_feedthrough` and
`feedthrough_observer_error` connect it to PNAS's observer with output feedthrough `ẑ = w + E y`.
There is an *analogy* with the A06 critic's observation-conditioned lumpability, but not an
identity: a point observer presupposes a consistent record, whereas the set filter tracks
consistency (the critic's `darouach_not_view_lumpable`).  Functional observability of `F` does not
imply the closure for `F` itself (`closure_needs_augmentation`); the full observable history always
closes (`history_closure`).  Eq. 5 and the parametrization `N = N₁ − Z N₂` of PNAS are not
formalized; stability is a separate requirement not decided by these kernel conditions.
-/

namespace B3A09.Observers

open Cascade.Observation B3A09.LinearRecovery

section Algebra

variable {K V W U Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z]

/-- True trajectory `x_{k+1} = A x_k + B u_k`. -/
def traj (A : Module.End K V) (B : U →ₗ[K] V) (u : ℕ → U) (x₀ : V) : ℕ → V
  | 0 => x₀
  | n + 1 => A (traj A B u x₀ n) + B (u n)

/-- Luenberger observer `xh_{k+1} = A xh_k + B u_k + L (y_k - C xh_k)` driven by the true readings. -/
def est (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W) (L : W →ₗ[K] V) (u : ℕ → U)
    (x₀ xh₀ : V) : ℕ → V
  | 0 => xh₀
  | n + 1 => A (est A B C L u x₀ xh₀ n) + B (u n) +
      L (C (traj A B u x₀ n) - C (est A B C L u x₀ xh₀ n))

/-- **The error forgets the input and the trajectory.** -/
theorem observer_error (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W) (L : W →ₗ[K] V)
    (u : ℕ → U) (x₀ xh₀ : V) (n : ℕ) :
    traj A B u x₀ n - est A B C L u x₀ xh₀ n = ((A - L.comp C) ^ n) (x₀ - xh₀) := by
  induction n with
  | zero => simp [traj, est]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ← ih]
    simp only [traj, est, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    abel

/-- **Deadbeat observer: exact recovery of the current state in finitely many steps.** -/
theorem deadbeat_exact (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W) (L : W →ₗ[K] V)
    {n : ℕ} (hnil : (A - L.comp C) ^ n = 0) (u : ℕ → U) (x₀ xh₀ : V) {k : ℕ} (hk : n ≤ k) :
    est A B C L u x₀ xh₀ k = traj A B u x₀ k := by
  have h := observer_error A B C L u x₀ xh₀ k
  rw [show k = n + (k - n) by omega, pow_add, hnil, zero_mul, LinearMap.zero_apply] at h
  rw [show k = n + (k - n) by omega]
  exact (sub_eq_zero.1 h).symm

/-- A one-dimensional deadbeat example: `x_{k+1} = x_k`, reading `y = x`, gain `L = 1`. -/
theorem deadbeat_scalar :
    ((LinearMap.id : ℚ →ₗ[ℚ] ℚ) - (LinearMap.id : ℚ →ₗ[ℚ] ℚ).comp LinearMap.id) ^ 1 = 0 := by
  ext; simp

/-- **Functional (target) observer error.**  Under the closure `F A = N F + J C` and `H = F B`,
the observer `z_{k+1} = N z_k + J y_k + H u_k` tracks `F x_k` with error `N^k (z₀ - F x₀)`. -/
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

/-- **The closure condition is a resolution condition.**  `N, J` with `F A = N F + J C` exist
iff `(F x, C x)` resolves `F (A x)`: iff `ker F ⊓ ker C ≤ ker (F A)`. -/
theorem functional_closure_iff (A : Module.End K V) (C : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    (∃ (N : Module.End K Z) (J : W →ₗ[K] Z), F.comp A = N.comp F + J.comp C) ↔
      LinearMap.ker F ⊓ LinearMap.ker C ≤ LinearMap.ker (F.comp A) := by
  rw [← LinearMap.ker_prod]
  have h := exists_linear_recovery_on_iff ⊤ (F.prod C) (F.comp A)
  simp only [top_inf_eq, Submodule.mem_top, true_implies] at h
  rw [← h]
  constructor
  · rintro ⟨N, J, hNJ⟩
    refine ⟨N.coprod J, fun x => ?_⟩
    have := LinearMap.congr_fun hNJ x
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at this
    simp [this]
  · rintro ⟨R, hR⟩
    refine ⟨R.comp (LinearMap.inl K Z W), R.comp (LinearMap.inr K Z W), LinearMap.ext fun x => ?_⟩
    rw [← hR x]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.prod_apply, LinearMap.inl_apply,
      LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rfl

/-- **Darouach's condition (PNAS 2022 Eq. 4, kernel form) is resolution of the next target value
by the current target value and two consecutive readings.** -/
theorem darouach_closure_iff (A : Module.End K V) (C : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    (∃ (N : Module.End K Z) (J₁ J₂ : W →ₗ[K] Z),
        F.comp A = N.comp F + J₁.comp C + J₂.comp (C.comp A)) ↔
      LinearMap.ker F ⊓ LinearMap.ker C ⊓ LinearMap.ker (C.comp A) ≤ LinearMap.ker (F.comp A) := by
  have hker : LinearMap.ker (F.prod (C.prod (C.comp A))) =
      LinearMap.ker F ⊓ LinearMap.ker C ⊓ LinearMap.ker (C.comp A) := by
    rw [LinearMap.ker_prod, LinearMap.ker_prod, inf_assoc]
  rw [← hker]
  have h := exists_linear_recovery_on_iff ⊤ (F.prod (C.prod (C.comp A))) (F.comp A)
  simp only [top_inf_eq, Submodule.mem_top, true_implies] at h
  rw [← h]
  constructor
  · rintro ⟨N, J₁, J₂, hNJ⟩
    refine ⟨N.coprod (J₁.coprod J₂), fun x => ?_⟩
    have := LinearMap.congr_fun hNJ x
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at this
    simp [this, add_assoc]
  · rintro ⟨R, hR⟩
    refine ⟨R.comp (LinearMap.inl K Z (W × W)),
      R.comp ((LinearMap.inr K Z (W × W)).comp (LinearMap.inl K W W)),
      R.comp ((LinearMap.inr K Z (W × W)).comp (LinearMap.inr K W W)), LinearMap.ext fun x => ?_⟩
    rw [← hR x]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.prod_apply, LinearMap.inl_apply,
      LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rfl

/-- **The full observable history always closes**: with `F` the history of length `dim V`, the
closure condition holds (whatever `C` contributes). -/
theorem history_closure [FiniteDimensional K V] (A : Module.End K V) (C : V →ₗ[K] W) :
    LinearMap.ker (histMap A C (Module.finrank K V)) ⊓ LinearMap.ker C ≤
      LinearMap.ker ((histMap A C (Module.finrank K V)).comp A) := by
  rintro x ⟨hx, -⟩
  rw [ker_histMap] at hx
  rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker, ker_histMap]
  exact unobSub_finrank_invariant A C x hx

end Algebra

/-! ### Functional observability does not give closure for the target itself

`A(x₁,x₂,x₃) = (x₂,x₃,0)`, `C x = x₁`: fully observable, so `F x = x₂` is recoverable, but
`(F, C)` does not determine `F A`.  Augmenting to `F₀ = (x₂, x₃)` restores closure — the
augmentation step of PNAS 2022 Algorithm 2. -/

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

/-! ## Convergence, detectability and its limits (real normed spaces) -/

section Normed

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A contraction gives geometric convergence of the error.** -/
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

/-- **Detectability is necessary (real modes).**  A hidden mode (`A v = μ v`, `C v = 0`) with `|μ| ≥ 1`
survives every gain: from initial error `v` the error never drops below `‖v‖`. -/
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

/-- **Convergence without resolution.**  For `x_{k+1} = x_k / 2` read through `C = 0`, the trivial
estimate `0` has error `|x₀| / 2^n → 0`, yet at no time does the record resolve the current
state. -/
theorem asymptotic_without_resolution (n : ℕ) :
    (∀ x₀ : ℝ, |(1 / 2 : ℝ) ^ n * x₀ - 0| = (1 / 2 : ℝ) ^ n * |x₀|) ∧
      ¬ Resolves Set.univ (fun (_ : ℝ) (_ : Fin n) => (0 : ℝ)) (fun x₀ => (1 / 2 : ℝ) ^ n * x₀) := by
  refine ⟨fun x₀ => ?_, fun h => ?_⟩
  · rw [sub_zero, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (1 / 2) ^ n)]
  · have := h 0 trivial 1 trivial rfl
    have hpos : (0 : ℝ) < (1 / 2) ^ n := by positivity
    simp only [mul_zero, mul_one] at this
    linarith

end B3A09.Observers
