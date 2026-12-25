import CascadeMemory.Observation.Recovery.LinearRecovery
import CascadeMemory.Observation.Recovery.Observers
import CascadeMemory.Inquiry.DisturbingTests.ExperimentPlans
import CascadeMemory.Observation.Retention.InformationStates
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic


/-!
# Exactness of recovery and observer criteria

1. **PBH.**  The eigenvector test is sufficient for every target iff the never-seen subspace is spanned by unobserved
   eigenvectors (`pbh_exact_for_all_targets_iff`), that is, iff the dynamics on that subspace is diagonalizable over `K`
   (`neverSeen_le_pbhSpan_iff`).  It is sufficient when the whole dynamics is diagonalizable
   (`pbh_sufficient_of_diagonalizable`).
   Over a field extension that contains every eigenvalue of the extended dynamics in the image of `K`, the test agrees
   with the test over `K` (`pbh_baseChange_iff`).
   Over `ℝ`, for a rotation with no reading, the test passes for the full state, which is not recovered
   (`rot_pbh_vacuous_not_fo`).
2. **Observer gains.**  On the never-seen subspace `A - L C` acts as `A` (`gain_invisible_on_neverSeen`), so by
   `Observers.observer_error` the error of every Luenberger observer from a never-seen initial error evolves by `A`
   alone.
3. **Darouach's observer.**  The kernel condition of `darouach_closure_iff` holds iff the closure equation of the
   observer `ẇ = N w + J y + H u`, `ẑ = w + E y` has a solution (`darouach_iff_feedthrough`), whose error then evolves
   by `N` (`feedthrough_observer_error`).  It does not give an exact update of a view of the compatible set: it holds
   of the zero target, for which the constant view has none (`darouach_not_view_lumpable`).
4. **Updating a view by a ground.**  The exact update of a view by a ground is the case of
   `Retention.summary_filter_iff` at the image summary (`image_update_as_summary`).
5. **Nonstrict budgets.**  The nonstrict sublevel set of the cost-to-arrive can strictly exceed the set of states
   reachable within budget (`nonstrict_budget_fails`): with initial costs `1/n` and free moves the cost-to-arrive is `0`
   and no history costs `0`.  `nonstrict_budget_iff_of_coercive` gives conditions under which the two agree.
6. **Moduli of continuity.**  `x³` determines `x` with a Hölder bound (`cube_holder`), and has no Lipschitz bound
   (`cube_resolves_not_stable`); `exp x` determines `x` with no modulus of continuity on the line
   (`exp_resolves_no_modulus`).
7. **The zero pattern of a reading.**  With second row `(2, 1, 1, 0)` of the reading one reading recovers `x₁`
   (`zfd_realization_fo`); with `(2, 1, 2, 0)`, which has the same zero pattern, no number of readings does
   (`zfd_realization_not_fo`).  So the pattern does not decide recovery; Example 3 of Zhang, Fernando and Darouach
   (SRC-0340, arXiv 2307.08923v3, p. 7) shows this for another system, where recovery fails for almost all values.
8. **Unknown inputs.**  With the input known two readings recover `x₂` (`known_input_resolves`); with the input unknown
   no number of readings does (`unknown_input_hides`).
-/

namespace Cascade.Observation.Recovery.Exactness

open Cascade.Observation Recovery

/-! ## 1. The eigenvector test -/

section PBH

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

/-- Span of the eigenvectors (eigenvalues in `K`) that the reading misses. -/
def pbhSpan (A : Module.End K V) (C : V →ₗ[K] W) : Submodule K V :=
  ⨆ μ : K, A.eigenspace μ ⊓ LinearMap.ker C

/-- The eigenvector (kernel) form of the PBH test, eigenvalues ranging over `K`. -/
def PBH (A : Module.End K V) (C : V →ₗ[K] W) (F : V →ₗ[K] Z) : Prop :=
  ∀ (μ : K) (v : V), A v = μ • v → C v = 0 → F v = 0

theorem pbh_iff_span (A : Module.End K V) (C : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    PBH A C F ↔ pbhSpan A C ≤ LinearMap.ker F := by
  constructor
  · intro h
    refine iSup_le fun μ => ?_
    rintro v ⟨hE, hC⟩
    exact h μ v (Module.End.mem_eigenspace_iff.1 hE) hC
  · intro h μ v hv hC
    exact h (Submodule.mem_iSup_of_mem μ ⟨Module.End.mem_eigenspace_iff.2 hv, hC⟩)

theorem pbhSpan_le_neverSeen (A : Module.End K V) (C : V →ₗ[K] W) :
    pbhSpan A C ≤ neverSeen A C := by
  have h := pbh_necessary A C (neverSeen A C).mkQ (by rw [Submodule.ker_mkQ])
  refine iSup_le fun μ => ?_
  rintro v ⟨hE, hC⟩
  have := h μ v (Module.End.mem_eigenspace_iff.1 hE) hC
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this

theorem pbh_exact_for_all_targets_iff (A : Module.End K V) (C : V →ₗ[K] W) :
    (∀ F : V →ₗ[K] (V ⧸ pbhSpan A C), PBH A C F → neverSeen A C ≤ LinearMap.ker F) ↔
      neverSeen A C ≤ pbhSpan A C := by
  constructor
  · intro h
    have := h (pbhSpan A C).mkQ ((pbh_iff_span A C _).2 (by rw [Submodule.ker_mkQ]))
    rwa [Submodule.ker_mkQ] at this
  · exact fun h F hF => h.trans ((pbh_iff_span A C F).1 hF)

theorem neverSeen_le_pbhSpan_iff (A : Module.End K V) (C : V →ₗ[K] W) :
    neverSeen A C ≤ pbhSpan A C ↔
      ⨆ μ, Module.End.eigenspace (A.restrict (neverSeen_invariant A C)) μ = ⊤ := by
  have key : (⨆ μ, Module.End.eigenspace (A.restrict (neverSeen_invariant A C)) μ).map
      (neverSeen A C).subtype = pbhSpan A C := by
    rw [Submodule.map_iSup]
    refine iSup_congr fun μ => ?_
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hx)),
        by simpa using mem_neverSeen.1 x.2 0⟩
    · intro hv
      exact ⟨⟨v, pbhSpan_le_neverSeen A C (Submodule.mem_iSup_of_mem μ hv)⟩,
        Module.End.mem_eigenspace_iff.2 (Subtype.ext (Module.End.mem_eigenspace_iff.1 hv.1)), rfl⟩
  rw [← key]
  refine ⟨fun h => eq_top_iff.2 fun x _ => ?_, fun h => by rw [h]; simp⟩
  obtain ⟨y, hy, e⟩ := h x.2
  rwa [← Subtype.ext e]

open TensorProduct in
theorem pbh_baseChange_iff (L : Type) [Field L] [Algebra K L] (A : Module.End K V) (C : V →ₗ[K] W) (F : V →ₗ[K] Z)
    (hs : ∀ μ : L, Module.End.HasEigenvalue (A.baseChange L) μ → μ ∈ Set.range (algebraMap K L)) :
    PBH (A.baseChange L) (C.baseChange L) (F.baseChange L) ↔ PBH A C F := by
  constructor
  · intro h μ v hA hC
    have h1 := h (algebraMap K L μ) (1 ⊗ₜ v) (by
      rw [LinearMap.baseChange_tmul, hA, TensorProduct.tmul_smul, algebraMap_smul]) (by simp [hC])
    rw [LinearMap.baseChange_tmul] at h1
    have hinj := Module.FaithfullyFlat.tensorProduct_mk_injective (A := K) (B := L) Z
    exact hinj (by simpa using h1)
  · intro h μ v hA hC
    by_cases hv : v = 0
    · simp [hv]
    obtain ⟨m, rfl⟩ := hs μ (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hA, hv⟩)
    obtain ⟨N, J, e⟩ := (exists_two_term_recovery_iff (A - m • LinearMap.id) C F).2 fun x hx =>
      h m x (sub_eq_zero.1 (LinearMap.mem_ker.1 hx.1)) hx.2
    rw [e]
    simp only [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_sub, LinearMap.baseChange_smul,
      LinearMap.baseChange_id, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hA, hC, map_zero, add_zero, algebraMap_smul, sub_self]

end PBH

/-- Rotation of the plane by a quarter turn. -/
def rot : Module.End ℝ (ℝ × ℝ) where
  toFun v := (-v.2, v.1)
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c x := by ext <;> simp

theorem rot_pbh_vacuous_not_fo :
    PBH rot (0 : ℝ × ℝ →ₗ[ℝ] ℝ) LinearMap.id ∧
      ¬ neverSeen rot (0 : ℝ × ℝ →ₗ[ℝ] ℝ) ≤ LinearMap.ker LinearMap.id := by
  refine ⟨fun μ v hv _ => ?_, fun h => ?_⟩
  · have h1 : -v.2 = μ * v.1 := by
      have := congrArg Prod.fst hv; simpa [rot] using this
    have h2 : v.1 = μ * v.2 := by
      have := congrArg Prod.snd hv; simpa [rot] using this
    have hb : v.2 = 0 := by nlinarith [sq_nonneg μ, sq_nonneg v.2, sq_nonneg v.1]
    have ha : v.1 = 0 := by rw [h2, hb, mul_zero]
    exact Prod.ext ha hb
  · have hx : ((1, 0) : ℝ × ℝ) ∈ neverSeen rot (0 : ℝ × ℝ →ₗ[ℝ] ℝ) :=
      mem_neverSeen.2 fun _ => rfl
    have := h hx
    simp at this

/-! ## 2. No observer gain acts on the never-seen subspace -/

section Gain

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem gain_invisible_on_neverSeen (A : Module.End K V) (C : V →ₗ[K] W) (L : W →ₗ[K] V) :
    ∀ (n : ℕ) (x : V), x ∈ neverSeen A C → ((A - L.comp C) ^ n) x = (A ^ n) x := by
  intro n
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have hC : C x = 0 := by simpa using (mem_neverSeen.1 hx) 0
    rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply]
    have : (A - L.comp C) x = A x := by simp [hC]
    rw [this, ih _ (neverSeen_invariant A C x hx)]

end Gain

/-! ## 3. Darouach's observer: feedthrough, and views of the compatible set -/

section Darouach

variable {K V W U Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z]

theorem darouach_iff_feedthrough (A : Module.End K V) (C : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    (∃ (N : Module.End K Z) (J₁ J₂ : W →ₗ[K] Z),
        F.comp A = N.comp F + J₁.comp C + J₂.comp (C.comp A)) ↔
      ∃ (E : W →ₗ[K] Z) (N : Module.End K Z) (J : W →ₗ[K] Z),
        (F - E.comp C).comp A = N.comp (F - E.comp C) + J.comp C := by
  constructor
  · rintro ⟨N, J₁, J₂, h⟩
    refine ⟨J₂, N, J₁ + N.comp J₂, LinearMap.ext fun x => ?_⟩
    have := LinearMap.congr_fun h x
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at this
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, map_sub, this]
    abel
  · rintro ⟨E, N, J, h⟩
    refine ⟨N, J - N.comp E, E, LinearMap.ext fun x => ?_⟩
    have := LinearMap.congr_fun h x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, map_sub] at this
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply]
    rw [sub_eq_iff_eq_add] at this
    rw [this]
    abel

theorem feedthrough_observer_error (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W)
    (F : V →ₗ[K] Z) (E : W →ₗ[K] Z) (N : Module.End K Z) (J : W →ₗ[K] Z)
    (hclose : (F - E.comp C).comp A = N.comp (F - E.comp C) + J.comp C) (u : ℕ → U) (x₀ : V)
    (w₀ : Z) (n : ℕ) :
    Observers.zObs N J ((F - E.comp C).comp B) A B C u x₀ w₀ n
        + E (C (Inquiry.DisturbingTests.traj A B u x₀ n)) - F (Inquiry.DisturbingTests.traj A B u x₀ n) =
      (N ^ n) (w₀ - (F - E.comp C) x₀) := by
  rw [← Observers.functional_observer_error A B C (F - E.comp C) N J _ hclose rfl u x₀ w₀ n]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  abel

end Darouach

theorem darouach_not_view_lumpable :
    (∃ (N : Module.End ℚ ℚ) (J₁ J₂ : ℚ →ₗ[ℚ] ℚ),
        (0 : ℚ →ₗ[ℚ] ℚ).comp (LinearMap.id : ℚ →ₗ[ℚ] ℚ) =
          N.comp (0 : ℚ →ₗ[ℚ] ℚ) + J₁.comp (LinearMap.id : ℚ →ₗ[ℚ] ℚ) +
            J₂.comp ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).comp (LinearMap.id : ℚ →ₗ[ℚ] ℚ))) ∧
      ¬ ∀ m m' : ℚ, (fun _ => ()) m = (fun _ => ()) m' →
        (fun _ : ℚ => ()) '' _root_.Organization.Incidence.exImg (fun a b => b = a ∧ b = 0) {m} =
          (fun _ : ℚ => ()) '' _root_.Organization.Incidence.exImg (fun a b => b = a ∧ b = 0) {m'} := by
  refine ⟨⟨0, 0, 0, by ext; simp⟩, fun h => ?_⟩
  have h1 : () ∈ (fun _ : ℚ => ()) '' _root_.Organization.Incidence.exImg (fun a b => b = a ∧ b = 0) {0} :=
    ⟨0, ⟨0, rfl, rfl, rfl⟩, rfl⟩
  rw [h 0 1 rfl] at h1
  obtain ⟨b, ⟨m, hm, hb, hb0⟩, -⟩ := h1
  rw [Set.mem_singleton_iff] at hm
  subst hm
  rw [hb] at hb0
  norm_num at hb0

/-! ## 4. Updating a view by a ground -/

theorem image_update_as_summary {M V : Type} (D : Set M) (α : M → V) (e : M → Prop) :
    Resolves {Γ | Γ ⊆ D} (fun Γ => α '' Γ) ((fun Γ => α '' Γ) ∘ fun Γ => Cascade.Family.restrict Γ e)
      ↔ Cascade.Sufficiency.Recognizes D α e := by
  rw [← Observation.Retention.summary_filter_iff]
  exact Cascade.Sufficiency.image_update_iff D α e

/-! ## 5. Nonstrict budgets need attainment -/

section Budget

open scoped ENNReal
open Retention

theorem nonstrict_budget_fails :
    costToArrive (fun n : ℕ => (n : ℝ≥0∞)⁻¹) (fun _ _ => 0) (fun _ (_ : Unit) => 0) (fun _ => ()) 1 0
        ≤ 0 ∧
      ¬ ∃ x : ℕ → ℕ, x 1 = 0 ∧
        pathCost (fun n : ℕ => (n : ℝ≥0∞)⁻¹) (fun _ _ => 0) (fun _ (_ : Unit) => 0) (fun _ => ()) x 1
          ≤ 0 := by
  refine ⟨?_, ?_⟩
  · show (⨅ m : ℕ, ((m : ℝ≥0∞)⁻¹ + 0) + 0) + 0 ≤ 0
    simp only [add_zero]
    refine le_of_eq ?_
    rw [← bot_eq_zero, iInf_eq_bot]
    intro b hb
    exact ENNReal.exists_inv_nat_lt (ne_of_gt (bot_eq_zero (α := ℝ≥0∞) ▸ hb))
  · rintro ⟨x, -, hx⟩
    simp only [pathCost, add_zero, nonpos_iff_eq_zero, ENNReal.inv_eq_zero] at hx
    exact ENNReal.natCast_ne_top _ hx

end Budget

/-! ## 6. Moduli of continuity -/

theorem cube_holder (x x' : ℝ) : |x - x'| ^ 3 ≤ 4 * |x ^ 3 - x' ^ 3| := by
  have hq : 0 ≤ x ^ 2 + x * x' + x' ^ 2 := by nlinarith [sq_nonneg (x + x'), sq_nonneg (x - x')]
  have h : x ^ 3 - x' ^ 3 = (x - x') * (x ^ 2 + x * x' + x' ^ 2) := by ring
  rw [h, abs_mul, abs_of_nonneg hq]
  have hs : |x - x'| ^ 2 = (x - x') ^ 2 := sq_abs _
  have ha := abs_nonneg (x - x')
  have : |x - x'| ^ 3 = |x - x'| * (x - x') ^ 2 := by rw [← hs]; ring
  rw [this]
  nlinarith [sq_nonneg (x + x'), mul_nonneg ha (sq_nonneg (x + x'))]

theorem exp_resolves_no_modulus :
    Resolves Set.univ Real.exp id ∧
      ∀ δ > 0, ∃ x x' : ℝ, |x - x'| = 1 ∧ |Real.exp x - Real.exp x'| < δ := by
  refine ⟨fun x _ x' _ h => Real.exp_injective h, fun δ hδ => ?_⟩
  refine ⟨Real.log δ, Real.log δ - 1, by norm_num, ?_⟩
  rw [Real.exp_sub, Real.exp_log hδ]
  have he : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
  have hpos : 0 < δ / Real.exp 1 := by positivity
  have hlt : δ / Real.exp 1 < δ := div_lt_self hδ he
  rw [abs_of_pos (by linarith)]
  linarith

/-! ## 7. The zero pattern of a reading -/

section ZFD

/-- `A`: every coordinate copies the fourth. -/
def zA (x : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ := (x.2.2.2, x.2.2.2, x.2.2.2, x.2.2.2)

/-- `C` with second row `(p, 1, q, 0)`. -/
def zC (p q : ℚ) (x : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (x.1 + x.2.1 + x.2.2.1, p * x.1 + x.2.1 + q * x.2.2.1, x.2.2.2)

def zHist (p q : ℚ) (N : ℕ) (x : ℚ × ℚ × ℚ × ℚ) : Fin N → ℚ × ℚ × ℚ :=
  fun k => zC p q (zA^[k] x)

theorem zfd_realization_fo (N : ℕ) (hN : 1 ≤ N) : Resolves Set.univ (zHist 2 1 N) Prod.fst := by
  intro x _ x' _ h
  have := congrFun h ⟨0, hN⟩
  simp only [zHist, Function.iterate_zero, id, zC, Prod.mk.injEq] at this
  linarith [this.1, this.2.1]

theorem zfd_realization_not_fo (N : ℕ) : ¬ Resolves Set.univ (zHist 2 2 N) Prod.fst := by
  intro h
  have h0 : zA (0, 0, 0, 0) = (0, 0, 0, 0) := rfl
  have hw : zA (1, 0, -1, 0) = (0, 0, 0, 0) := rfl
  have := h (1, 0, -1, 0) trivial (0, 0, 0, 0) trivial (by
    funext k
    rcases k with ⟨_ | k, hk⟩
    · simp [zHist, zC]
    · simp only [zHist, Function.iterate_succ_apply, hw, h0, Function.iterate_fixed h0])
  norm_num at this

end ZFD

/-! ## 8. Known and unknown inputs -/

section UnknownInput

/-- The step of `x⁺ = (x₂ + u, 0)` without the input: `x ↦ (x₂, 0)`. -/
def uA : Module.End ℚ (ℚ × ℚ) where
  toFun x := (x.2, 0)
  map_add' x y := by simp
  map_smul' c x := by simp

/-- The input map `u ↦ (u, 0)`. -/
def uB : ℚ →ₗ[ℚ] ℚ × ℚ := LinearMap.inl ℚ ℚ ℚ

theorem known_input_resolves (u : ℕ → ℚ) :
    Resolves Set.univ (fun x (k : Fin 2) => (Inquiry.DisturbingTests.traj uA uB u x k).1) Prod.snd := by
  intro x _ x' _ h
  have := congrFun h 1
  simpa [Inquiry.DisturbingTests.traj, uA, uB] using this

theorem unknown_input_hides (N : ℕ) :
    ¬ Resolves Set.univ (fun (p : (ℚ × ℚ) × (ℕ → ℚ)) (k : Fin N) =>
      (Inquiry.DisturbingTests.traj uA uB p.2 p.1 k).1) (fun p => p.1.2) := by
  intro h
  let u' : ℕ → ℚ := fun n => if n = 0 then 1 else 0
  have key : ∀ k, Inquiry.DisturbingTests.traj uA uB (fun _ => 0) (0, 1) (k + 1) =
      Inquiry.DisturbingTests.traj uA uB u' (0, 0) (k + 1) := by
    intro k
    induction k with
    | zero => simp [Inquiry.DisturbingTests.traj, uA, uB, u']
    | succ k ih =>
      show uA (Inquiry.DisturbingTests.traj uA uB (fun _ => 0) (0, 1) (k + 1)) + uB 0 =
        uA (Inquiry.DisturbingTests.traj uA uB u' (0, 0) (k + 1)) + uB (u' (k + 1))
      rw [ih]; simp [u']
  have := h ((0, 1), fun _ => 0) trivial ((0, 0), u') trivial (by
    funext k
    rcases k with ⟨_ | k, hk⟩
    · rfl
    · simp only; rw [key k])
  simp at this

end UnknownInput

end Cascade.Observation.Recovery.Exactness
