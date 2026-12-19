import Cascade.Sufficiency
import Cascade.Observation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Linear recovery as a theory of capabilities (B3-A09, on locked N-r2)

Nothing here is adopted.  A06 proved `Resolves univ O F ↔ ker O ≤ ker F` and that a linear
recovery then exists.  This module develops what that criterion leaves open.

**1. Model restrictions that are themselves linear.**  On a linear subspace `P` of admitted
conditions (a known conservation law, a fixed parameter), recovery is exact iff
`P ⊓ ker O ≤ ker F`, and a *linear* recovery then exists on `P` (`resolves_submodule_iff`,
`exists_linear_recovery_on_iff`).  A06's restricted-family example needed a finite, non-linear
family to escape the kernel test; a linear model restriction never does.

Either a recovery map or a single unobserved, target-moving direction exists, never both
(`recovery_dichotomy`): both certificate *shapes* exist and are exactly checkable.  The recovery map
here comes from classical extension; an algorithm returning certificates (exact elimination, as in
`check.py`) is not verified in Lean.

**2. A finite horizon suffices.**  In dimension `n` the unobservable sets stabilize by length `n`
(`unob_stable_at_finrank`), so recovery from *some* finite history is recovery from the history of
length `n` (`resolves_some_iff_finrank`).  This is the content of the Cayley–Hamilton remark that
A06 left unproved; the proof here is the descending-chain argument.

**3. The PBH test: necessity, and Corollary 1's diagonalizable case.**  The eigenvector (kernel)
form of the generalized PBH condition is *necessary* for functional observability (`pbh_necessary`).
It is *sufficient* when the dynamics are diagonalizable over `K` — the eigenspaces span everything
(`pbh_sufficient_of_diagonalizable`, using Mathlib's `Submodule.inf_iSup_genEigenspace` for the
invariant never-seen subspace).  This is Corollary 1 of Montanari–Duan–Motter (2025); their Theorem 1
under the weaker lead-column condition is not formalized.  The eigenvalue quantifier ranges over `K`:
the source quantifies over `ℂ`, so for real matrices take `K` with all eigenvalues present (the
critic's `rot_pbh_vacuous_not_fo` shows a real test passing vacuously for a hidden rotation).  The
critic's `pbh_exact_for_all_targets_iff` gives the exact target-uniform criterion.  A06's Jordan
example shows the hypothesis cannot be dropped.

**4. Realization-dependence: why "structural" needs a quantifier.**  For a static reading
`c₁x₁ + c₂x₂` and target `f₁x₁ + f₂x₂`, recovery holds exactly on the proper algebraic set
`f₁c₂ = f₂c₁` (`static_pair_resolves_iff`): some realizations of the all-nonzero pattern recover the
target and almost all do not (`structural_split`).  This is the mechanism by which "a good
realization exists" and "almost all realizations are good" come apart.  It is **not** an instance
of the PNAS definition, whose structured class requires single-entry rows of `C` and `F`; the
critic's `zfd_realization_*` formalize Zhang–Fernando–Darouach's own Example 1 (multi-entry rows).
The two papers' definitions therefore differ over different structure classes as well as in their
quantifiers.

**5. Recoverable is not the same as reliably estimable.**  In finite dimension, exact linear
recovery is equivalent to a Lipschitz bound `‖F x‖ ≤ κ‖O x‖` (`exists_stability_iff`), which turns
bounded reading error into bounded target error (`target_error_bound`) and supports a guarded
tolerance decision (`guarded_decision`).  The constant can be arbitrarily bad within exactly
recoverable families (`conditioning_unbounded`), and outside the linear class exact recovery can
hold with no Lipschitz constant (`cube_resolves_not_stable`) — though `x³` is still Hölder-stable,
and the critic's `exp_resolves_no_modulus` gives exact recovery with no modulus of continuity at
all.  A modulus is meaningful only together with an error model stated in the same units.
-/

namespace B3A09.LinearRecovery

open Cascade.Observation

/-! ## 1. Linear model restrictions -/

section Restricted

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

/-- **Kernel criterion on a linear model restriction.** -/
theorem resolves_submodule_iff (P : Submodule K V) (O : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    Resolves (P : Set V) O F ↔ P ⊓ LinearMap.ker O ≤ LinearMap.ker F := by
  constructor
  · intro h x hx
    obtain ⟨hxP, hxO⟩ := Submodule.mem_inf.1 hx
    rw [LinearMap.mem_ker] at hxO ⊢
    have := h x hxP 0 P.zero_mem (by rw [hxO, map_zero])
    rwa [map_zero] at this
  · intro h x hx x' hx' hxx
    have hk : x - x' ∈ P ⊓ LinearMap.ker O :=
      Submodule.mem_inf.2 ⟨P.sub_mem hx hx', by rw [LinearMap.mem_ker, map_sub, hxx, sub_self]⟩
    have := h hk
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
    exact this

/-- **On a linear restriction, exact recovery can always be chosen linear.** -/
theorem exists_linear_recovery_on_iff (P : Submodule K V) (O : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    (∃ R : W →ₗ[K] Z, ∀ x ∈ P, R (O x) = F x) ↔ P ⊓ LinearMap.ker O ≤ LinearMap.ker F := by
  constructor
  · rintro ⟨R, hR⟩ x hx
    obtain ⟨hxP, hxO⟩ := Submodule.mem_inf.1 hx
    rw [LinearMap.mem_ker] at hxO ⊢
    rw [← hR x hxP, hxO, map_zero]
  · intro h
    -- Work on the subspace itself.
    let O' := O.comp P.subtype
    let F' := F.comp P.subtype
    have hker : LinearMap.ker O' ≤ LinearMap.ker F' := by
      intro x hx
      have : (x : V) ∈ P ⊓ LinearMap.ker O := Submodule.mem_inf.2 ⟨x.2, hx⟩
      exact h this
    let f : LinearMap.range O' →ₗ[K] Z :=
      ((LinearMap.ker O').liftQ F' hker).comp O'.quotKerEquivRange.symm.toLinearMap
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    refine ⟨g, fun x hx => ?_⟩
    have hx' : O'.quotKerEquivRange.symm ⟨O' ⟨x, hx⟩, LinearMap.mem_range_self O' _⟩ =
        (LinearMap.ker O').mkQ ⟨x, hx⟩ := LinearMap.quotKerEquivRange_symm_apply_image O' _ _
    have := LinearMap.congr_fun hg ⟨O' ⟨x, hx⟩, LinearMap.mem_range_self O' _⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    have e : O x = O' ⟨x, hx⟩ := rfl
    rw [e, this]
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, hx', Submodule.mkQ_apply,
      Submodule.liftQ_apply]
    rfl

/-- **Certificates.**  Either a linear recovery map exists or a single unobserved direction moves
the target — never both.  Each side is an exactly checkable certificate (a matrix identity, or one
vector), which is what a finite algorithm should output. -/
theorem recovery_dichotomy (O : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    ((∃ R : W →ₗ[K] Z, R.comp O = F) ∨ (∃ v, O v = 0 ∧ F v ≠ 0)) ∧
      ¬ ((∃ R : W →ₗ[K] Z, R.comp O = F) ∧ (∃ v, O v = 0 ∧ F v ≠ 0)) := by
  have key : (∃ R : W →ₗ[K] Z, R.comp O = F) ↔ LinearMap.ker O ≤ LinearMap.ker F := by
    rw [← (by simpa using exists_linear_recovery_on_iff ⊤ O F :
      (∃ R : W →ₗ[K] Z, ∀ x, R (O x) = F x) ↔ LinearMap.ker O ≤ LinearMap.ker F)]
    exact ⟨fun ⟨R, hR⟩ => ⟨R, fun x => LinearMap.congr_fun hR x⟩,
      fun ⟨R, hR⟩ => ⟨R, LinearMap.ext hR⟩⟩
  constructor
  · by_cases h : LinearMap.ker O ≤ LinearMap.ker F
    · exact Or.inl (key.2 h)
    · right
      obtain ⟨v, hv, hvF⟩ := Set.not_subset.1 h
      exact ⟨v, hv, hvF⟩
  · rintro ⟨hR, v, hv, hvF⟩
    exact hvF (key.1 hR hv)

end Restricted

/-! ## 2. Finite horizon: stabilization by the dimension -/

section Horizon

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

/-- Initial conditions whose first `N` readings vanish, as a subspace. -/
def unobSub (A : Module.End K V) (C : V →ₗ[K] W) (N : ℕ) : Submodule K V where
  carrier := {x | ∀ k < N, C ((A ^ k) x) = 0}
  add_mem' hx hy k hk := by rw [map_add, map_add, hx k hk, hy k hk, add_zero]
  zero_mem' k _ := by rw [map_zero, map_zero]
  smul_mem' c x hx k hk := by rw [map_smul, map_smul, hx k hk, smul_zero]

theorem mem_unobSub {A : Module.End K V} {C : V →ₗ[K] W} {N : ℕ} {x : V} :
    x ∈ unobSub A C N ↔ ∀ k < N, C ((A ^ k) x) = 0 := Iff.rfl

theorem unobSub_anti (A : Module.End K V) (C : V →ₗ[K] W) {N N' : ℕ} (h : N ≤ N') :
    unobSub A C N' ≤ unobSub A C N := fun _ hx k hk => hx k (lt_of_lt_of_le hk h)

theorem unobSub_succ_iff (A : Module.End K V) (C : V →ₗ[K] W) (N : ℕ) (x : V) :
    x ∈ unobSub A C (N + 1) ↔ C x = 0 ∧ A x ∈ unobSub A C N := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (Nat.succ_pos N), fun k hk => ?_⟩
    have := h (k + 1) (Nat.succ_lt_succ hk)
    rwa [pow_succ, Module.End.mul_apply] at this
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => simpa using h0
    | succ k =>
      rw [pow_succ, Module.End.mul_apply]
      exact h k (Nat.lt_of_succ_lt_succ hk)

/-- Once two consecutive unobservable subspaces agree they agree forever. -/
theorem unobSub_stable (A : Module.End K V) (C : V →ₗ[K] W) (N : ℕ)
    (hst : unobSub A C N ≤ unobSub A C (N + 1)) : ∀ M, unobSub A C N ≤ unobSub A C (N + M) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    intro x hx
    have h1 := (unobSub_succ_iff A C N x).1 (hst hx)
    rw [← Nat.add_assoc, unobSub_succ_iff]
    exact ⟨h1.1, ih h1.2⟩

/-- Strict descent costs dimension. -/
theorem finrank_unobSub_add [FiniteDimensional K V] (A : Module.End K V) (C : V →ₗ[K] W) :
    ∀ N, (∀ j < N, unobSub A C (j + 1) ≠ unobSub A C j) →
      Module.finrank K (unobSub A C N) + N ≤ Module.finrank K V := by
  intro N
  induction N with
  | zero => intro _; simpa using Submodule.finrank_le (unobSub A C 0)
  | succ N ih =>
    intro h
    have hN := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hlt : unobSub A C (N + 1) < unobSub A C N :=
      lt_of_le_of_ne (unobSub_anti A C (Nat.le_succ N)) (h N (Nat.lt_succ_self N))
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega

/-- **Stabilization by the dimension** (the Cayley–Hamilton bound, by a chain argument). -/
theorem unob_stable_at_finrank [FiniteDimensional K V] (A : Module.End K V) (C : V →ₗ[K] W) :
    unobSub A C (Module.finrank K V) ≤ unobSub A C (Module.finrank K V + 1) := by
  set n := Module.finrank K V
  by_contra hne
  -- No equality can have occurred up to `n`.
  have hall : ∀ j < n + 1, unobSub A C (j + 1) ≠ unobSub A C j := by
    intro j hj heq
    apply hne
    have hst := unobSub_stable A C j (le_of_eq heq.symm)
    calc unobSub A C n ≤ unobSub A C j := unobSub_anti A C (Nat.lt_succ_iff.1 hj)
      _ ≤ unobSub A C (j + (n + 1 - j)) := hst _
      _ = unobSub A C (n + 1) := by congr 1; omega
  have := finrank_unobSub_add A C (n + 1) hall
  omega

/-- From the stabilization point on, the unobservable subspace never shrinks. -/
theorem unobSub_eq_of_ge [FiniteDimensional K V] (A : Module.End K V) (C : V →ₗ[K] W) {N : ℕ}
    (hN : Module.finrank K V ≤ N) : unobSub A C N = unobSub A C (Module.finrank K V) := by
  apply le_antisymm (unobSub_anti A C hN)
  have := unobSub_stable A C _ (unob_stable_at_finrank A C) (N - Module.finrank K V)
  rwa [Nat.add_sub_cancel' hN] at this

/-- The output history of length `N` as a linear map. -/
def histMap (A : Module.End K V) (C : V →ₗ[K] W) (N : ℕ) : V →ₗ[K] (Fin N → W) :=
  LinearMap.pi fun k => C.comp (A ^ (k : ℕ))

theorem ker_histMap (A : Module.End K V) (C : V →ₗ[K] W) (N : ℕ) :
    LinearMap.ker (histMap A C N) = unobSub A C N := by
  ext x
  simp only [LinearMap.mem_ker, histMap, mem_unobSub]
  constructor
  · intro h k hk
    have := congrFun h ⟨k, hk⟩
    simpa using this
  · intro h
    funext k
    simpa using h k k.2

/-- **A finite horizon suffices.**  Some finite history resolves a linear target iff the history
of length `dim V` does.  (Discrete time; the continuous-time interval bridge is not proved.) -/
theorem resolves_some_iff_finrank [FiniteDimensional K V] (A : Module.End K V) (C : V →ₗ[K] W)
    (F : V →ₗ[K] Z) :
    (∃ N, Resolves Set.univ (histMap A C N) F) ↔
      Resolves Set.univ (histMap A C (Module.finrank K V)) F := by
  have key : ∀ N, Resolves Set.univ (histMap A C N) F ↔ unobSub A C N ≤ LinearMap.ker F := by
    intro N
    have := resolves_submodule_iff ⊤ (histMap A C N) F
    simp only [Submodule.top_coe, top_inf_eq, ker_histMap] at this
    exact this
  constructor
  · rintro ⟨N, hN⟩
    rw [key] at hN ⊢
    rcases le_total N (Module.finrank K V) with h | h
    · exact (unobSub_anti A C h).trans hN
    · rwa [← unobSub_eq_of_ge A C h]
  · exact fun h => ⟨_, h⟩

/-- The full observable history is closed under the dynamics: the unobservable subspace of the
stabilized history is invariant.  (Used for the functional-observer closure in `Observers`.) -/
theorem unobSub_finrank_invariant [FiniteDimensional K V] (A : Module.End K V) (C : V →ₗ[K] W)
    (x : V) (hx : x ∈ unobSub A C (Module.finrank K V)) :
    A x ∈ unobSub A C (Module.finrank K V) :=
  ((unobSub_succ_iff A C _ x).1 (unob_stable_at_finrank A C hx)).2

end Horizon

/-! ## 3. The PBH test at its hypotheses -/

section PBH

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

/-- Conditions never seen by any reading. -/
def neverSeen (A : Module.End K V) (C : V →ₗ[K] W) : Submodule K V := ⨅ N, unobSub A C N

theorem mem_neverSeen {A : Module.End K V} {C : V →ₗ[K] W} {x : V} :
    x ∈ neverSeen A C ↔ ∀ k, C ((A ^ k) x) = 0 := by
  simp only [neverSeen, Submodule.mem_iInf, mem_unobSub]
  exact ⟨fun h k => h (k + 1) k (Nat.lt_succ_self k), fun h _ k _ => h k⟩

/-- **PBH (eigenvector form) is necessary.**  If the target vanishes on every never-seen
condition, it vanishes on every eigenvector that the reading misses. -/
theorem pbh_necessary (A : Module.End K V) (C : V →ₗ[K] W) (F : V →ₗ[K] Z)
    (hF : neverSeen A C ≤ LinearMap.ker F) (μ : K) (v : V) (hv : A v = μ • v) (hC : C v = 0) :
    F v = 0 := by
  have hpow : ∀ k, (A ^ k) v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, ← pow_succ]
  exact hF (mem_neverSeen.2 fun k => by rw [hpow, map_smul, hC, smul_zero])

theorem neverSeen_invariant (A : Module.End K V) (C : V →ₗ[K] W) (x : V)
    (hx : x ∈ neverSeen A C) : A x ∈ neverSeen A C := by
  rw [mem_neverSeen] at hx ⊢
  intro k
  have := hx (k + 1)
  rwa [pow_succ, Module.End.mul_apply] at this

/-- **PBH (eigenvector form) is sufficient for diagonalizable dynamics.** -/
theorem pbh_sufficient_of_diagonalizable [FiniteDimensional K V] (A : Module.End K V)
    (C : V →ₗ[K] W) (F : V →ₗ[K] Z) (hdiag : ⨆ μ, A.eigenspace μ = ⊤)
    (hpbh : ∀ (μ : K) (v : V), A v = μ • v → C v = 0 → F v = 0) : neverSeen A C ≤ LinearMap.ker F := by
  have hinv : ∀ x ∈ neverSeen A C, A x ∈ neverSeen A C := neverSeen_invariant A C
  have hsplit := Submodule.inf_iSup_genEigenspace (p := neverSeen A C) (f := A) hinv 1
  have htop : ⨆ μ, A.genEigenspace μ 1 = ⊤ := hdiag
  rw [htop, inf_top_eq] at hsplit
  rw [hsplit]
  refine iSup_le fun μ => ?_
  rintro v ⟨hvU, hvE⟩
  have hAv : A v = μ • v := Module.End.mem_eigenspace_iff.1 hvE
  have hC : C v = 0 := by simpa using (mem_neverSeen.1 hvU) 0
  exact hpbh μ v hAv hC

end PBH

/-! ## 4. Structural definitions disagree on the same pattern -/

section Structural

/-- **A static reading recovers a static target exactly on a proper algebraic set.** -/
theorem static_pair_resolves_iff (c₁ c₂ f₁ f₂ : ℚ) (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    Resolves Set.univ (fun x : ℚ × ℚ => c₁ * x.1 + c₂ * x.2) (fun x => f₁ * x.1 + f₂ * x.2) ↔
      f₁ * c₂ = f₂ * c₁ := by
  constructor
  · intro h
    have := h (c₂, -c₁) trivial (0, 0) trivial (by ring)
    linarith
  · intro h x _ x' _ hxx
    simp only at hxx ⊢
    rcases hc with h1 | h2
    · have e : f₂ = f₁ * c₂ / c₁ := by field_simp; linarith
      rw [e]
      have : f₁ * x.1 + f₁ * c₂ / c₁ * x.2 = f₁ / c₁ * (c₁ * x.1 + c₂ * x.2) := by
        field_simp
      have h' : f₁ * x'.1 + f₁ * c₂ / c₁ * x'.2 = f₁ / c₁ * (c₁ * x'.1 + c₂ * x'.2) := by
        field_simp
      rw [this, h', hxx]
    · have e : f₁ = f₂ * c₁ / c₂ := by field_simp; linarith
      rw [e]
      have : f₂ * c₁ / c₂ * x.1 + f₂ * x.2 = f₂ / c₂ * (c₁ * x.1 + c₂ * x.2) := by
        field_simp
      have h' : f₂ * c₁ / c₂ * x'.1 + f₂ * x'.2 = f₂ / c₂ * (c₁ * x'.1 + c₂ * x'.2) := by
        field_simp
      rw [this, h', hxx]

/-- **The all-nonzero pattern has a recovering realization and a non-recovering one.**  The
recovering realizations satisfy one nontrivial polynomial equation. -/
theorem structural_split :
    Resolves Set.univ (fun x : ℚ × ℚ => 1 * x.1 + 1 * x.2) (fun x => 1 * x.1 + 1 * x.2) ∧
      ¬ Resolves Set.univ (fun x : ℚ × ℚ => 1 * x.1 + 1 * x.2) (fun x => 1 * x.1 + 2 * x.2) := by
  refine ⟨(static_pair_resolves_iff 1 1 1 1 (Or.inl one_ne_zero)).2 (by norm_num), ?_⟩
  rw [static_pair_resolves_iff 1 1 1 2 (Or.inl one_ne_zero)]
  norm_num

end Structural

/-! ## 5. Conditioning: recoverable is not reliably estimable -/

section Conditioning

section
variable {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **In finite dimension, exact linear recovery is a Lipschitz bound.** -/
theorem exists_stability_iff [FiniteDimensional ℝ W] (O : V →ₗ[ℝ] W) (F : V →ₗ[ℝ] Z) :
    (∃ κ : ℝ, ∀ x, ‖F x‖ ≤ κ * ‖O x‖) ↔ LinearMap.ker O ≤ LinearMap.ker F := by
  constructor
  · rintro ⟨κ, hκ⟩ x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have := hκ x
    rw [hx, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  · intro h
    obtain ⟨R, hR⟩ : ∃ R : W →ₗ[ℝ] Z, R.comp O = F := by
      -- the abstract recovery map (A06's construction, repeated on `⊤`)
      obtain ⟨R, hR⟩ := (exists_linear_recovery_on_iff ⊤ O F).2 (by simpa using h)
      exact ⟨R, LinearMap.ext fun x => hR x trivial⟩
    let Rc := LinearMap.toContinuousLinearMap R
    refine ⟨‖Rc‖, fun x => ?_⟩
    have : F x = Rc (O x) := by rw [← hR]; rfl
    rw [this]
    exact Rc.le_opNorm _

end

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Bounded reading error gives bounded target error.** -/
theorem target_error_bound {O : V →ₗ[ℝ] W} {F : V →ₗ[ℝ] Z} {κ : ℝ}
    (hκ : ∀ x, ‖F x‖ ≤ κ * ‖O x‖) (hκ0 : 0 ≤ κ) {w : W} {ε : ℝ} {x x' : V}
    (hx : ‖O x - w‖ ≤ ε) (hx' : ‖O x' - w‖ ≤ ε) : ‖F x - F x'‖ ≤ 2 * κ * ε := by
  have h1 : ‖O (x - x')‖ ≤ 2 * ε := by
    rw [map_sub]
    calc ‖O x - O x'‖ = ‖(O x - w) - (O x' - w)‖ := by congr 1; abel
      _ ≤ ‖O x - w‖ + ‖O x' - w‖ := norm_sub_le _ _
      _ ≤ 2 * ε := by linarith
  calc ‖F x - F x'‖ = ‖F (x - x')‖ := by rw [map_sub]
    _ ≤ κ * ‖O (x - x')‖ := hκ _
    _ ≤ κ * (2 * ε) := mul_le_mul_of_nonneg_left h1 hκ0
    _ = 2 * κ * ε := by ring

/-- **A guarded tolerance decision.**  If a recovery map with gain `κ` puts the estimate at least
`κ ε` inside the tolerance, every condition whose reading lies within `ε` of the observed value
meets the tolerance.  The actual condition is among them only if the supplied model and error
bound are right. -/
theorem guarded_decision {O : V →ₗ[ℝ] W} {f : V →ₗ[ℝ] ℝ} {R : W →ₗ[ℝ] ℝ} (hR : R.comp O = f)
    {κ : ℝ} (hκ : ∀ z, ‖R z‖ ≤ κ * ‖z‖) (hκ0 : 0 ≤ κ) {w : W} {ε c : ℝ}
    (hmargin : R w + κ * ε ≤ c) {x : V} (hx : ‖O x - w‖ ≤ ε) : f x ≤ c := by
  have e : f x - R w = R (O x - w) := by rw [map_sub, ← hR]; rfl
  have h1 : |f x - R w| ≤ κ * ε := by
    rw [e, ← Real.norm_eq_abs]
    exact (hκ _).trans (mul_le_mul_of_nonneg_left hx hκ0)
  have := (abs_le.1 h1).2
  linarith

/-- **Exactly recoverable, arbitrarily badly conditioned.**  The reading `(x, t y)` recovers `y`
for every `t ≠ 0`, but any stability constant must be at least `1/|t|`. -/
theorem conditioning_unbounded (t : ℝ) (κ : ℝ)
    (hκ : ∀ v : ℝ × ℝ, ‖v.2‖ ≤ κ * ‖((v.1, t * v.2) : ℝ × ℝ)‖) : 1 ≤ κ * |t| := by
  have := hκ (0, 1)
  simpa [Prod.norm_def] using this

theorem conditioning_resolves (t : ℝ) (ht : t ≠ 0) :
    Resolves Set.univ (fun v : ℝ × ℝ => ((v.1, t * v.2) : ℝ × ℝ)) Prod.snd := by
  intro v _ v' _ h
  have := congrArg Prod.snd h
  simp only at this
  exact mul_left_cancel₀ ht this

/-- **Exact recovery with no Lipschitz constant.**  The reading `x³` resolves `x` on the whole
line, but no `κ` bounds `|x - x'|` by `κ |x³ - x'³|`.  (It is Hölder-stable: the critic's
`cube_holder` gives `|x - x'|³ ≤ 4 |x³ - x'³|`.) -/
theorem cube_resolves_not_stable :
    Resolves Set.univ (fun x : ℝ => x ^ 3) id ∧
      ¬ ∃ κ : ℝ, ∀ x x' : ℝ, |x - x'| ≤ κ * |x ^ 3 - x' ^ 3| := by
  refine ⟨fun x _ x' _ h => ?_, ?_⟩
  · exact (Odd.strictMono_pow (by decide : Odd 3)).injective h
  · rintro ⟨κ, hκ⟩
    have hk1 : 0 < κ + 1 := by
      have := hκ 1 0
      norm_num at this
      linarith
    set δ := 1 / (κ + 1) with hδ
    have hδpos : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := by
      rw [hδ, div_le_one hk1]
      have := hκ 1 0; norm_num at this; linarith
    have := hκ δ 0
    simp only [sub_zero, abs_of_pos hδpos, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, abs_pow] at this
    -- δ ≤ κ δ³ forces 1 ≤ κ δ², impossible since κ δ² < 1.
    have h2 : 1 ≤ κ * δ ^ 2 := by
      have : δ * 1 ≤ δ * (κ * δ ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this hδpos
    have h3 : κ * δ ^ 2 < 1 := by
      have hκnn : 0 ≤ κ := by
        have := hκ 1 0; norm_num at this; linarith
      have : κ * δ ^ 2 ≤ κ * δ := by
        apply mul_le_mul_of_nonneg_left _ hκnn
        nlinarith
      have : κ * δ < 1 := by
        rw [hδ, mul_one_div, div_lt_one hk1]; linarith
      linarith
    linarith

end Conditioning

end B3A09.LinearRecovery
