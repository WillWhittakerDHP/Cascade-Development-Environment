import Cascade.Sufficiency
import Cascade.Observation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Linear recovery

For linear `O : V → W` and `F : V → Z` over a field, `O` resolves `F` on the whole space iff `ker O ≤ ker F`, and
then some linear map recovers `F` from `O`.

**1. Linear model restrictions.**  On a linear subspace `P` recovery is exact iff `P ⊓ ker O ≤ ker F`, and a linear
recovery then exists on `P` (`resolves_submodule_iff`, `exists_linear_recovery_on_iff`); the case of the whole space is
`LinearCriterion.exists_linear_recovery_iff`.  Over a ring, `ker O ⊓ P ≤ ker F` iff `F` on `P` is a linear function of
`O` on the image of `P` (`ker_inf_le_ker_iff_exists`).  A target is the sum of a linear function of
one reading and a linear function of another iff the common kernel of the two readings lies in its kernel
(`exists_two_term_recovery_iff`).

**2. Finite horizon.**  In dimension `n` the unobservable subspaces are constant from length `n` on
(`unobSub_eq_of_ge`), so some finite history resolves a linear target iff the history of length `n` does
(`resolves_some_iff_finrank`).

**3. The PBH test.**  The eigenvector form of the generalized PBH condition is necessary for functional observability
(`pbh_necessary`), and sufficient when the dynamics are diagonalizable over `K` (`pbh_sufficient_of_diagonalizable`).
Together `Cascade.Observation.Recovery.pbh_necessary` and
`Cascade.Observation.Recovery.pbh_sufficient_of_diagonalizable` are Corollary 1 of SRC-0196 (Montanari, Duan and Motter
2025, arXiv 2402.03245v2, p. 4), there over `ℂ`.  Diagonalizability cannot be dropped
(`LinearCriterion.jordan_not_recoverable`).  The eigenvalues range over `K`: over `ℝ` the test holds vacuously for a
hidden rotation (`Exactness.rot_pbh_vacuous_not_fo`).

**4. Conditioning.**  When the reading space is finite-dimensional, exact linear recovery is equivalent to a bound
`‖F x‖ ≤ κ‖O x‖` (`exists_stability_iff`).  Such a bound turns bounded reading error into bounded target error
(`target_error_bound`).  A recovery map `R` with `‖R z‖ ≤ κ‖z‖`, applied to a reading within `ε`, gives the target
within `κ ε` (`linear_recovery_bound`), so an estimate at least `κ ε` inside a tolerance puts every state whose reading
is within `ε` inside it (`guarded_decision`).  No one constant serves the recoverable family `(x, t y)`, `t ≠ 0`
(`conditioning_unbounded`, `conditioning_resolves`).  A nonlinear reading can resolve the state with no Lipschitz
constant (`cube_resolves_not_stable`).
-/

namespace Cascade.Observation.Recovery

open Cascade.Observation

/-! ## 1. Linear model restrictions -/

section Restricted

theorem resolves_submodule_iff {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] (P : Submodule K V) (O : V →ₗ[K] W) (F : V →ₗ[K] Z) :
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

theorem ker_inf_le_ker_iff_exists {S M M' N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup M']
    [Module S M'] [AddCommGroup N] [Module S N] (A : M →ₗ[S] M') (g : M →ₗ[S] N) (P : Submodule S M) :
    LinearMap.ker A ⊓ P ≤ LinearMap.ker g ↔
      ∃ h : P.map A →ₗ[S] N, ∀ p : P, h ⟨A p, Submodule.mem_map_of_mem p.2⟩ = g p := by
  constructor
  · intro h
    have hk : LinearMap.ker (A.submoduleMap P) ≤ LinearMap.ker (g.domRestrict P) := fun p hp =>
      h ⟨congrArg Subtype.val hp, p.2⟩
    let e := (A.submoduleMap P).quotKerEquivOfSurjective (A.submoduleMap_surjective P)
    refine ⟨(Submodule.liftQ _ _ hk) ∘ₗ e.symm.toLinearMap, fun p => ?_⟩
    have : e.symm ⟨A p, Submodule.mem_map_of_mem p.2⟩ = Submodule.Quotient.mk p := e.symm_apply_eq.2 rfl
    simp [this]
  · rintro ⟨h, hh⟩ x ⟨hx, hP⟩
    have e : (⟨A x, Submodule.mem_map_of_mem hP⟩ : P.map A) = 0 := Subtype.ext hx
    exact (hh ⟨x, hP⟩).symm.trans (by rw [e, map_zero])

variable {K V W Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

theorem exists_linear_recovery_on_iff (P : Submodule K V) (O : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    (∃ R : W →ₗ[K] Z, ∀ x ∈ P, R (O x) = F x) ↔ P ⊓ LinearMap.ker O ≤ LinearMap.ker F := by
  rw [inf_comm, ker_inf_le_ker_iff_exists]
  refine ⟨fun ⟨R, h⟩ => ⟨R.domRestrict _, fun p => h p p.2⟩, fun ⟨h, hh⟩ => ?_⟩
  obtain ⟨R, hR⟩ := h.exists_extend
  exact ⟨R, fun x hx => (LinearMap.congr_fun hR ⟨O x, Submodule.mem_map_of_mem hx⟩).trans (hh ⟨x, hx⟩)⟩

theorem LinearCriterion.exists_linear_recovery_iff (O : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    (∃ R : W →ₗ[K] Z, R.comp O = F) ↔ LinearMap.ker O ≤ LinearMap.ker F := by
  simpa [LinearMap.ext_iff] using exists_linear_recovery_on_iff ⊤ O F

theorem exists_two_term_recovery_iff {W' : Type*} [AddCommGroup W'] [Module K W'] (G : V →ₗ[K] W) (C : V →ₗ[K] W')
    (F : V →ₗ[K] Z) : (∃ (N : W →ₗ[K] Z) (J : W' →ₗ[K] Z), F = N ∘ₗ G + J ∘ₗ C) ↔
      LinearMap.ker G ⊓ LinearMap.ker C ≤ LinearMap.ker F := by
  rw [← LinearMap.ker_prod, ← LinearCriterion.exists_linear_recovery_iff]
  refine ⟨fun ⟨N, J, h⟩ => ⟨N.coprod J, by rw [h, LinearMap.coprod_comp_prod]⟩, fun ⟨R, h⟩ =>
    ⟨R ∘ₗ .inl K W W', R ∘ₗ .inr K W W', ?_⟩⟩
  rw [← LinearMap.coprod_comp_prod, ← LinearMap.comp_coprod, LinearMap.coprod_inl_inr, LinearMap.comp_id, h]

end Restricted

/-! ## 2. Finite horizon: stabilization by the dimension -/

section Horizon

section

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Initial conditions whose first `N` readings vanish, as a subspace. -/
def unobSub (A : Module.End K V) (C : V →ₗ[K] W) (N : ℕ) : Submodule K V where
  carrier := {x | ∀ k < N, C ((A ^ k) x) = 0}
  add_mem' hx hy k hk := by rw [map_add, map_add, hx k hk, hy k hk, add_zero]
  zero_mem' k _ := by rw [map_zero, map_zero]
  smul_mem' c x hx k hk := by rw [map_smul, map_smul, hx k hk, smul_zero]

theorem mem_unobSub {A : Module.End K V} {C : V →ₗ[K] W} {N : ℕ} {x : V} :
    x ∈ unobSub A C N ↔ ∀ k < N, C ((A ^ k) x) = 0 := Iff.rfl

end

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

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

end Horizon

/-! ## 3. The PBH test -/

section PBH

variable {K V W Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

/-- Conditions never seen by any reading. -/
def neverSeen (A : Module.End K V) (C : V →ₗ[K] W) : Submodule K V := ⨅ N, unobSub A C N

theorem mem_neverSeen {A : Module.End K V} {C : V →ₗ[K] W} {x : V} :
    x ∈ neverSeen A C ↔ ∀ k, C ((A ^ k) x) = 0 := by
  simp only [neverSeen, Submodule.mem_iInf, mem_unobSub]
  exact ⟨fun h k => h (k + 1) k (Nat.lt_succ_self k), fun h _ k _ => h k⟩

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

/-! ## 4. Conditioning -/

section Conditioning

section
variable {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem exists_stability_iff [FiniteDimensional ℝ W] (O : V →ₗ[ℝ] W) (F : V →ₗ[ℝ] Z) :
    (∃ κ : ℝ, ∀ x, ‖F x‖ ≤ κ * ‖O x‖) ↔ LinearMap.ker O ≤ LinearMap.ker F := by
  constructor
  · rintro ⟨κ, hκ⟩ x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have := hκ x
    rw [hx, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  · intro h
    obtain ⟨R, hR⟩ := (LinearCriterion.exists_linear_recovery_iff O F).2 h
    let Rc := LinearMap.toContinuousLinearMap R
    refine ⟨‖Rc‖, fun x => ?_⟩
    have : F x = Rc (O x) := by rw [← hR]; rfl
    rw [this]
    exact Rc.le_opNorm _

end

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem target_error_bound {O : V →ₗ[ℝ] W} {F : V →ₗ[ℝ] Z} {κ : ℝ}
    (hκ : ∀ x, ‖F x‖ ≤ κ * ‖O x‖) (hκ0 : 0 ≤ κ) {w : W} {ε : ℝ} {x x' : V}
    (hx : ‖O x - w‖ ≤ ε) (hx' : ‖O x' - w‖ ≤ ε) : ‖F x - F x'‖ ≤ 2 * κ * ε := by
  have h := (norm_sub_le_norm_sub_add_norm_sub (O x) w (O x')).trans (add_le_add hx (norm_sub_rev w _ ▸ hx'))
  rw [← map_sub] at h ⊢
  linarith [(hκ (x - x')).trans (mul_le_mul_of_nonneg_left h hκ0)]

theorem linear_recovery_bound {O : V →ₗ[ℝ] W} {f : V →ₗ[ℝ] Z} {R : W →ₗ[ℝ] Z} (hR : R.comp O = f) {κ : ℝ}
    (hκ : ∀ z, ‖R z‖ ≤ κ * ‖z‖) (hκ0 : 0 ≤ κ) {w : W} {ε : ℝ} {x : V}
    (hx : ‖O x - w‖ ≤ ε) : ‖f x - R w‖ ≤ κ * ε := by
  have e : f x - R w = R (O x - w) := by rw [map_sub, ← hR]; rfl
  rw [e]; exact (hκ _).trans (mul_le_mul_of_nonneg_left hx hκ0)

theorem guarded_decision {O : V →ₗ[ℝ] W} {f : V →ₗ[ℝ] ℝ} {R : W →ₗ[ℝ] ℝ} (hR : R.comp O = f)
    {κ : ℝ} (hκ : ∀ z, ‖R z‖ ≤ κ * ‖z‖) (hκ0 : 0 ≤ κ) {w : W} {ε c : ℝ}
    (hmargin : R w + κ * ε ≤ c) {x : V} (hx : ‖O x - w‖ ≤ ε) : f x ≤ c := by
  linarith [(abs_le.1 (linear_recovery_bound hR hκ hκ0 hx)).2]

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

end Cascade.Observation.Recovery
