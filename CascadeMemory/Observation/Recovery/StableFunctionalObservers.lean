import CascadeMemory.Observation.Recovery.StableGains
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Darouach's conditions for a functional observer

For `x' = A x + B u` read through `C`, let an observer `w' = N w + J y + H u`, `ẑ = w + E y` of the target `F x` have
as many states as the target has coordinates.  If `(F - E C) A = N (F - E C) + J C` and `H = (F - E C) B`, its error
obeys `e' = N e` (`Exactness.feedthrough_observer_error`), so it tends to `0` from every start iff the powers of `N`
tend to `0`.  Such `N`, `J` and `E` exist iff the rows of `F A` are combinations of those of `C`, `C A` and `F`, and for
every complex `μ` with `|μ| ≥ 1` the rows of `μ F - F A`, `C A` and `C` have the same rank as those of `C A`, `C` and
`F` (`exists_stable_functional_observer_iff`).  With the first condition alone there are `N`, `J` and `E`, and the
powers of `N` need not tend to `0` (`Observers.darouach_closure_iff`, `Exactness.darouach_iff_feedthrough`).  It is not
enough to ask the second condition at the eigenvalues of `A`: some system satisfies both conditions in that form and has
no such observer, although `(A, C)` is observable and the target is a single coordinate (`eigenvalues_not_enough`).
Observers with any number of states, for an input that is not read, are the subject of
`UnknownInputs.functional_unknown_input_observer_iff`.

`Cascade.Observation.Recovery.FunctionalObservers.exists_stable_functional_observer_iff` is the discrete-time analogue
of a theorem in continuous time, where `Re μ ≥ 0` takes the place of `|μ| ≥ 1`.  Montanari, Duan, Aguirre and Motter,
PNAS 119 (2022) e2113750119 (SRC-0331, arXiv 2201.07256v1, p. 3), credit the two conditions to Darouach and give them
as Eqs. 4 and 5, with Eq. 5 at the eigenvalues of `A`.  The example in
`Cascade.Observation.Recovery.FunctionalObservers.eigenvalues_not_enough` meets the assumption there that each row of
`F` has one nonzero entry.
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.FunctionalObservers

open Filter Topology Matrix

theorem rank_eq_iff_of_ker_le {K : Type} [Field K] {m m' n : Type} [Finite m] [Finite m'] [Fintype n]
    {M : Matrix m n K} {M' : Matrix m' n K} (h : ∀ v, M *ᵥ v = 0 → M' *ᵥ v = 0) :
    M.rank = M'.rank ↔ ∀ v, M' *ᵥ v = 0 → M *ᵥ v = 0 := by
  have hle : LinearMap.ker M.mulVecLin ≤ LinearMap.ker M'.mulVecLin := h
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker M'.mulVecLin
  constructor
  · intro e
    have := Submodule.eq_of_le_of_finrank_eq hle (by simp only [Matrix.rank] at e; omega)
    exact fun v hv => this.ge hv
  · intro h'
    have : LinearMap.ker M.mulVecLin = LinearMap.ker M'.mulVecLin := le_antisymm hle h'
    rw [this] at h1
    simp only [Matrix.rank]; omega

section Powers

open scoped Matrix.Norms.Operator

theorem tendsto_pow_of_eigenvalues {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ (μ : ℂ) (v : Fin n → ℂ), 1 ≤ ‖μ‖ → N *ᵥ v = μ • v → v = 0) : Tendsto (fun k => N ^ k) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty (Fin n) with _ | _
  · exact tendsto_const_nhds.congr fun k => Subsingleton.elim _ _
  have hs : spectralRadius ℂ N < (1 : NNReal) := by
    refine spectrum.spectralRadius_lt_of_forall_lt N fun μ hμ => lt_of_not_ge fun h1 => ?_
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    exact hv.2 (h μ v h1 (by simpa using hv.apply_eq_smul))
  obtain ⟨r, hr, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
  have hr1 : r < 1 := by exact_mod_cast hr1
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one r.2 (show (r : ℝ) < 1 from hr1))
  filter_upwards [(spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius N).eventually_lt_const hr,
    eventually_gt_atTop 0] with k hk h0
  have := ENNReal.rpow_le_rpow hk.le (Nat.cast_nonneg k)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity), ENNReal.rpow_one, ENNReal.rpow_natCast] at this
  exact_mod_cast this

end Powers

/-- A real matrix with complex entries. -/
noncomputable abbrev cx {m n : Type} (M : Matrix m n ℝ) : Matrix m n ℂ := M.map (algebraMap ℝ ℂ)

variable {m n p q : ℕ}

private theorem cx_mulVec_eq (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℂ) (w : Fin m → ℂ) : cx M *ᵥ v = w ↔
    (M *ᵥ fun i => (v i).re) = (fun i => (w i).re) ∧ (M *ᵥ fun i => (v i).im) = fun i => (w i).im := by
  simp only [funext_iff, ← forall_and, Complex.ext_iff]
  refine forall_congr' fun i => ?_
  simp [mulVec, dotProduct]

private theorem cx_mulVec_eq_zero (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℂ) : cx M *ᵥ v = 0 ↔
    (M *ᵥ fun i => (v i).re) = 0 ∧ (M *ᵥ fun i => (v i).im) = 0 :=
  cx_mulVec_eq M v 0

-- the conditions in terms of kernels
private theorem exists_stable_iff_ker (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (F : Matrix (Fin q) (Fin n) ℝ) :
    (∃ (N : Matrix (Fin q) (Fin q) ℝ) (E J : Matrix (Fin q) (Fin p) ℝ),
      (F - E * C) * A = N * (F - E * C) + J * C ∧ Tendsto (fun k => N ^ k) atTop (𝓝 0)) ↔
    (∀ x, C *ᵥ x = 0 → (C * A) *ᵥ x = 0 → F *ᵥ x = 0 → (F * A) *ᵥ x = 0) ∧
      ∀ μ : ℂ, 1 ≤ ‖μ‖ → ∀ v, cx C *ᵥ v = 0 → cx (C * A) *ᵥ v = 0 → cx (F * A) *ᵥ v = μ • cx F *ᵥ v →
        cx F *ᵥ v = 0 := by
  constructor
  · rintro ⟨N, E, J, h, hN⟩
    have key x (h1 : C *ᵥ x = 0) (h2 : (C * A) *ᵥ x = 0) : (F * A) *ᵥ x = N *ᵥ (F *ᵥ x) := by
      have := congrArg (· *ᵥ x) h
      simpa [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, h1, (Matrix.mulVec_mulVec x C A).trans h2] using this
    refine ⟨fun x h1 h2 h3 => by rw [key x h1 h2, h3, mulVec_zero], fun μ hμ v h1 h2 h3 => ?_⟩
    rw [cx_mulVec_eq_zero] at h1 h2
    have e : cx N *ᵥ (cx F *ᵥ v) = μ • cx F *ᵥ v := by
      rw [← h3, cx_mulVec_eq]
      obtain ⟨f1, f2⟩ := (cx_mulVec_eq F v _).1 rfl
      obtain ⟨g1, g2⟩ := (cx_mulVec_eq (F * A) v _).1 rfl
      rw [← f1, ← f2, ← g1, ← g2, key _ h1.1 h2.1, key _ h1.2 h2.2]
      exact ⟨rfl, rfl⟩
    have ek k : cx (N ^ k) *ᵥ (cx F *ᵥ v) = μ ^ k • cx F *ᵥ v := by
      have : cx (N ^ k) = cx N ^ k := map_pow (algebraMap ℝ ℂ).mapMatrix N k
      rw [this]
      clear this
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, e, smul_smul, pow_succ]
    funext i
    have ht : Tendsto (fun k => (cx (N ^ k) *ᵥ (cx F *ᵥ v)) i) atTop (𝓝 0) := by
      have : Continuous fun M : Matrix (Fin q) (Fin q) ℝ => (cx M *ᵥ (cx F *ᵥ v)) i := by
        simp only [mulVec, dotProduct, Matrix.map_apply]
        fun_prop
      have h0 := (this.tendsto 0).comp hN
      rwa [show (cx (0 : Matrix (Fin q) (Fin q) ℝ) *ᵥ (cx F *ᵥ v)) i = 0 by simp [cx]] at h0
    refine norm_le_zero_iff.1 (ge_of_tendsto ht.norm (.of_forall fun k => ?_) |>.trans_eq norm_zero)
    rw [ek, Pi.smul_apply, norm_smul, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hμ)
  · rintro ⟨h4, h5⟩
    let a := toLin' A; let c := toLin' C; let f := toLin' F
    obtain ⟨E₀, N₀, J₀, h₀⟩ := (Exactness.darouach_iff_feedthrough a c f).1 ((Observers.darouach_closure_iff a c f).2
      fun x ⟨⟨h1, h2⟩, h3⟩ => by
        have := h4 x (by simpa [c] using h2) (by simpa [a, c, mulVec_mulVec] using h3) (by simpa [f] using h1)
        simpa [a, f, mulVec_mulVec] using this)
    let U := (unobSub a c 2).map f
    obtain ⟨L, hL⟩ := exists_gain_pow_finrank_mem N₀ U.mkQ
    obtain ⟨E, J, h⟩ := (feedthrough_closure_iff_gain a c f h₀ (N₀ - L ∘ₗ U.mkQ)).2 ⟨L, rfl⟩
    let N := N₀ - L ∘ₗ U.mkQ
    refine ⟨LinearMap.toMatrix' N, LinearMap.toMatrix' E, LinearMap.toMatrix' J, toLin'.injective ?_, ?_⟩
    · simpa only [toLin'_mul, map_sub, map_add, toLin'_toMatrix'] using h
    have hst : Tendsto (fun k => cx (LinearMap.toMatrix' N) ^ k) atTop (𝓝 0) := by
      refine tendsto_pow_of_eigenvalues _ fun μ v hμ hv => ?_
      let d := Module.finrank ℝ (Fin q → ℝ)
      have hμ0 : μ ^ d ≠ 0 := pow_ne_zero _ fun h => by simp [h] at hμ; linarith
      -- both parts of `v` lie in the never-seen subspace `S`, on which the gain does not act
      let S := neverSeen N₀ U.mkQ
      have hv' : cx (LinearMap.toMatrix' (N ^ d)) *ᵥ v = μ ^ d • v := by
        have : cx (LinearMap.toMatrix' (N ^ d)) = cx (LinearMap.toMatrix' N) ^ d :=
          (congrArg cx (map_pow LinearMap.toMatrixAlgEquiv' N d)).trans (map_pow (algebraMap ℝ ℂ).mapMatrix _ d)
        rw [this]
        generalize d = k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul, pow_succ]
      have mem (z : ℂ) (w : Fin q → ℂ) (h1 : (fun i => (w i).re) ∈ S) (h2 : (fun i => (w i).im) ∈ S) :
          (fun i => ((z • w) i).re) ∈ S ∧ (fun i => ((z • w) i).im) ∈ S := by
        constructor
        · convert S.sub_mem (S.smul_mem z.re h1) (S.smul_mem z.im h2) using 1
          ext i; simp
        · convert S.add_mem (S.smul_mem z.re h2) (S.smul_mem z.im h1) using 1
          ext i; simp
      obtain ⟨m1, m2⟩ : (fun i => (v i).re) ∈ S ∧ (fun i => (v i).im) ∈ S := by
        obtain ⟨e1, e2⟩ := (cx_mulVec_eq _ _ _).1 hv'
        rw [LinearMap.toMatrix'_mulVec] at e1 e2
        have := mem (μ ^ d)⁻¹ (μ ^ d • v) (e1 ▸ hL _) (e2 ▸ hL _)
        rwa [smul_smul, inv_mul_cancel₀ hμ0, one_smul] at this
      have onS x (hx : x ∈ S) : N x = N₀ x ∧ ∃ y, c y = 0 ∧ c (a y) = 0 ∧ f y = x := by
        have h0 : U.mkQ x = 0 := by simpa using mem_neverSeen.1 hx 0
        refine ⟨by simp only [N, LinearMap.sub_apply, LinearMap.comp_apply, h0, map_zero, sub_zero], ?_⟩
        obtain ⟨y, hy, e⟩ := (Submodule.Quotient.mk_eq_zero U).1 h0
        exact ⟨y, by simpa using hy 0 (by omega), by simpa using hy 1 (by omega), e⟩
      obtain ⟨n1, y1, c1, d1, f1⟩ := onS _ m1
      obtain ⟨n2, y2, c2, d2, f2⟩ := onS _ m2
      have act y (hc : c y = 0) (hd : c (a y) = 0) : f (a y) = N₀ (f y) := by
        have := LinearMap.congr_fun h₀ y
        simpa [hc, hd] using this
      let y : Fin n → ℂ := fun i => ⟨y1 i, y2 i⟩
      have hF : cx F *ᵥ y = v := (cx_mulVec_eq _ _ _).2 ⟨by simpa [f, y] using f1, by simpa [f, y] using f2⟩
      rw [← hF]
      refine h5 μ hμ y ((cx_mulVec_eq_zero _ _).2 ⟨by simpa [c, y] using c1, by simpa [c, y] using c2⟩)
        ((cx_mulVec_eq_zero _ _).2 ⟨by simpa [a, c, y, mulVec_mulVec] using d1,
          by simpa [a, c, y, mulVec_mulVec] using d2⟩) ?_
      rw [hF, ← hv]
      obtain ⟨e1, e2⟩ := (cx_mulVec_eq (LinearMap.toMatrix' N) v _).1 rfl
      rw [LinearMap.toMatrix'_mulVec] at e1 e2
      refine (cx_mulVec_eq _ _ _).2 ⟨?_, ?_⟩
      · rw [← e1, n1, ← f1, ← act y1 c1 d1]; simp [a, f, y, mulVec_mulVec]
      · rw [← e2, n2, ← f2, ← act y2 c2 d2]; simp [a, f, y, mulVec_mulVec]
    have hre : Continuous fun M : Matrix (Fin q) (Fin q) ℂ => M.map Complex.re :=
      continuous_id.matrix_map Complex.continuous_re
    have := (hre.tendsto 0).comp hst
    refine (this.congr fun k => ?_).trans_eq (by ext; simp)
    have e : cx (LinearMap.toMatrix' N) ^ k = cx (LinearMap.toMatrix' N ^ k) :=
      (map_pow (algebraMap ℝ ℂ).mapMatrix _ k).symm
    ext i j
    simp [e]

private theorem rows {m m' K : Type} [Field K] (M : Matrix m (Fin n) K) (M' : Matrix m' (Fin n) K) (v : Fin n → K) :
    fromRows M M' *ᵥ v = 0 ↔ M *ᵥ v = 0 ∧ M' *ᵥ v = 0 := by
  simp [fromRows_mulVec, funext_iff, Sum.forall]

private theorem rank_closure_iff (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (F : Matrix (Fin q) (Fin n) ℝ) :
    (fromRows (fromRows C (C * A)) (fromRows F (F * A))).rank = (fromRows (fromRows C (C * A)) F).rank ↔
      ∀ x, C *ᵥ x = 0 → (C * A) *ᵥ x = 0 → F *ᵥ x = 0 → (F * A) *ᵥ x = 0 := by
  rw [rank_eq_iff_of_ker_le (by simp only [rows]; tauto)]
  simp only [rows]
  exact forall_congr' fun v => by tauto

private theorem rank_detect_iff {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {F : Matrix (Fin q) (Fin n) ℝ} (h : ∀ x, C *ᵥ x = 0 → (C * A) *ᵥ x = 0 → F *ᵥ x = 0 → (F * A) *ᵥ x = 0) (μ : ℂ) :
    (fromRows (μ • cx F - cx (F * A)) (fromRows (cx (C * A)) (cx C))).rank =
        (fromRows (fromRows (cx (C * A)) (cx C)) (cx F)).rank ↔
      ∀ v, cx C *ᵥ v = 0 → cx (C * A) *ᵥ v = 0 → cx (F * A) *ᵥ v = μ • cx F *ᵥ v → cx F *ᵥ v = 0 := by
  rw [eq_comm, rank_eq_iff_of_ker_le]
  · simp only [rows, sub_mulVec, smul_mulVec, sub_eq_zero]
    exact forall_congr' fun v => ⟨fun h h1 h2 e => (h ⟨e.symm, h2, h1⟩).2,
      fun h ⟨e, h2, h1⟩ => ⟨⟨h2, h1⟩, h h1 h2 e.symm⟩⟩
  · simp only [rows, sub_mulVec, smul_mulVec]
    rintro v ⟨⟨h2, h1⟩, h3⟩
    refine ⟨?_, h2, h1⟩
    rw [h3, smul_zero, zero_sub, neg_eq_zero, cx_mulVec_eq_zero]
    rw [cx_mulVec_eq_zero] at h1 h2 h3
    exact ⟨h _ h1.1 h2.1 h3.1, h _ h1.2 h2.2 h3.2⟩

theorem exists_stable_functional_observer_iff (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (F : Matrix (Fin q) (Fin n) ℝ) :
    (∃ (N : Matrix (Fin q) (Fin q) ℝ) (E J : Matrix (Fin q) (Fin p) ℝ),
      (F - E * C) * A = N * (F - E * C) + J * C ∧ Tendsto (fun k => N ^ k) atTop (𝓝 0)) ↔
    (fromRows (fromRows C (C * A)) (fromRows F (F * A))).rank = (fromRows (fromRows C (C * A)) F).rank ∧
      ∀ μ : ℂ, 1 ≤ ‖μ‖ → (fromRows (μ • cx F - cx (F * A)) (fromRows (cx (C * A)) (cx C))).rank =
        (fromRows (fromRows (cx (C * A)) (cx C)) (cx F)).rank := by
  rw [exists_stable_iff_ker, rank_closure_iff]
  exact and_congr_right fun h => forall₂_congr fun μ _ => (rank_detect_iff h μ).symm

theorem eigenvalues_not_enough : ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (C F : Matrix (Fin 1) (Fin 3) ℝ),
    (∃! j, F 0 j ≠ 0) ∧ (∀ x, (∀ k, (C * A ^ k) *ᵥ x = 0) → x = 0) ∧
      (fromRows (fromRows C (C * A)) (fromRows F (F * A))).rank = (fromRows (fromRows C (C * A)) F).rank ∧
      (∀ (μ : ℂ) (v : Fin 3 → ℂ), v ≠ 0 → cx A *ᵥ v = μ • v →
        (fromRows (μ • cx F - cx (F * A)) (fromRows (cx (C * A)) (cx C))).rank =
          (fromRows (fromRows (cx (C * A)) (cx C)) (cx F)).rank) ∧
      ¬ ∃ N E J : Matrix (Fin 1) (Fin 1) ℝ,
        (F - E * C) * A = N * (F - E * C) + J * C ∧ Tendsto (fun k => N ^ k) atTop (𝓝 0) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, 0; 0, 1, 0; 1, 1, 1]
  let C : Matrix (Fin 1) (Fin 3) ℝ := !![0, 0, 1]
  let F : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 0]
  have hCA : C * A = !![1, 1, 1] := by ext i j; fin_cases i; fin_cases j <;> simp [A, C]
  have hCA2 : C * A ^ 2 = !![2, 1, 1] := by
    rw [pow_two, ← Matrix.mul_assoc, hCA]
    ext i j; fin_cases i; fin_cases j <;> simp [A, mul_apply, Fin.sum_univ_succ] <;> norm_num
  have hFA : F * A = !![1, -1, 0] := by ext i j; fin_cases i; fin_cases j <;> simp [A, F]
  have h x (h1 : C *ᵥ x = 0) (h2 : (C * A) *ᵥ x = 0) (h3 : F *ᵥ x = 0) : (F * A) *ᵥ x = 0 := by
    rw [hCA] at h2
    simp [C, F, funext_iff, mulVec, dotProduct, Fin.sum_univ_succ] at h1 h2 h3
    simp [hFA, funext_iff, mulVec, dotProduct, Fin.sum_univ_succ]
    linarith
  refine ⟨A, C, F, ⟨0, by simp [F], fun j hj => ?_⟩, fun x hx => ?_, (rank_closure_iff A C F).2 h, fun μ v hv e =>
    (rank_detect_iff h μ).2 fun u h1 h2 h3 => ?_, fun hN => ?_⟩
  · fin_cases j <;> simp [F] at hj ⊢
  · have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    rw [pow_zero, Matrix.mul_one] at h0
    rw [pow_one, hCA] at h1
    rw [hCA2] at h2
    simp [C, funext_iff, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2
    funext i
    fin_cases i <;> simp <;> linarith
  · have hμ : μ = 1 := by
      by_contra hμ
      have hμ : 1 - μ ≠ 0 := sub_ne_zero.2 (Ne.symm hμ)
      have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2
      simp [A, mulVec, dotProduct, Fin.sum_univ_succ] at e0 e1 e2
      have e1 : v 1 = 0 := (mul_eq_zero.1 (show (1 - μ) * v 1 = 0 by linear_combination e1)).resolve_left hμ
      have e0 : v 0 = 0 := (mul_eq_zero.1 (show (1 - μ) * v 0 = 0 by linear_combination e0 + e1)).resolve_left hμ
      have e2 : v 2 = 0 := (mul_eq_zero.1 (show (1 - μ) * v 2 = 0 by linear_combination e2 - e0 - e1)).resolve_left hμ
      exact hv (funext fun i => by fin_cases i <;> simp [e0, e1, e2])
    rw [hCA] at h2
    rw [hFA, hμ] at h3
    simp [C, F, funext_iff, mulVec, dotProduct, Fin.sum_univ_succ] at h1 h2 h3
    simp [F, funext_iff, mulVec, dotProduct, Fin.sum_univ_succ]
    linear_combination h2 - h3 - h1
  · have := ((exists_stable_iff_ker A C F).1 hN).2 2 (by simp) ![1, -1, 0]
      (by simp [C, funext_iff, mulVec, dotProduct, Fin.sum_univ_succ])
      (by simp [hCA, funext_iff, mulVec, dotProduct, Fin.sum_univ_succ])
      (by simp [hFA, F, funext_iff, mulVec, dotProduct, Fin.sum_univ_succ]; norm_num)
    simp [F, funext_iff, mulVec, dotProduct, Fin.sum_univ_succ] at this

end Cascade.Observation.Recovery.FunctionalObservers
