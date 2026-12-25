import CascadeMemory.Inquiry.Resolution.LinearTargets

/-!
# Eventual and asymptotic tracking, read off the dynamics of the unseen states

In finite dimension a target is resolved from some date on iff it is resolved at date `dim V`, that is, iff it
vanishes on the image of the unseen subspace under `A ^ dim V` (`datedResolved_iff`).  Over an algebraically closed
normed field, its values along unseen states tend to `0` iff it vanishes on the generalized eigenspaces with
`1 ≤ ‖μ‖` of the unseen dynamics; over `ℝ` the same holds after complexifying the dynamics, the subspace and the target
(`tendsto_iff_maxGenEigenspace_real`; `tendsto_iff_maxGenEigenspace_baseChange` is the form for a target already
complex-valued).  These are proved for any `A`-invariant subspace `U`; `neverSeen A C` is one by
`neverSeen_invariant`.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Resolution.LinearTargets

open Filter Topology Module
open Cascade.Observation.Recovery (neverSeen neverSeen_invariant)

theorem exists_datedResolved_iff_finrank {K V W Y : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
    (A : V →ₗ[K] V) (C : V →ₗ[K] W) (F : V →ₗ[K] Y) :
    (∃ m, DatedResolved A C F m) ↔ DatedResolved A C F (finrank K V) := by
  refine ⟨fun ⟨m, h⟩ => ?_, fun h => ⟨_, h⟩⟩
  let B : End K (neverSeen A C) := A.restrict (neverSeen_invariant A C)
  have hB : ∀ k u, ((B ^ k) u : V) = (A ^ k) u := fun k u => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ← ih]; rfl
  have hle := Submodule.finrank_le (neverSeen A C)
  -- the images of `B ^ k` are constant from `dim V` on
  have hr : LinearMap.range (B ^ (finrank K V + m)) = LinearMap.range (B ^ finrank K V) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [pow_add]; exact LinearMap.range_comp_le_range _ _
    · have h1 := LinearMap.finrank_range_add_finrank_ker (B ^ (finrank K V + m))
      have h2 := LinearMap.finrank_range_add_finrank_ker (B ^ finrank K V)
      rw [End.ker_pow_eq_ker_pow_finrank_of_le (by omega)] at h1 h2
      omega
  rw [datedResolved_iff]
  intro u hu
  obtain ⟨w, hw⟩ := hr.ge ⟨⟨u, hu⟩, rfl⟩
  have := (datedResolved_iff A C F _).1 (h.mono (Nat.le_add_left m (finrank K V))) w w.2
  rwa [← hB, hw, hB] at this

section Asymptotic

variable {K V Y : Type*} [NormedField K] [AddCommGroup V] [Module K V] [NormedAddCommGroup Y] [NormedSpace K Y]
  {A : End K V} {U : Submodule K V}

private lemma mem_step (hU : ∀ u ∈ U, A u ∈ U) {μ : K} {k : ℕ} {u : V} (hu : u ∈ U)
    (h : ((A - algebraMap K _ μ) ^ (k + 1)) u = 0) :
    A u - μ • u ∈ U ∧ ((A - algebraMap K _ μ) ^ k) (A u - μ • u) = 0 :=
  ⟨U.sub_mem (hU u hu) (U.smul_mem _ hu), by rw [pow_succ] at h; simpa using h⟩

private lemma apply_eq_zero (hU : ∀ u ∈ U, A u ∈ U) {F : V →ₗ[K] Y}
    (h : ∀ u ∈ U, Tendsto (fun t => F ((A ^ t) u)) atTop (𝓝 0)) {μ : K} (hμ : 1 ≤ ‖μ‖) (k : ℕ) :
    ∀ u ∈ U, ((A - algebraMap K _ μ) ^ k) u = 0 → F u = 0 := by
  induction k with
  | zero => intro u _ hu; simp_all
  | succ k ih =>
    intro u hu hk
    -- the nilpotent part is already sent to `0`, so `F` sees only the powers of `μ`
    have key : ∀ t : ℕ, ∀ v ∈ U, ((A - algebraMap K _ μ) ^ (k + 1)) v = 0 → F ((A ^ t) v) = μ ^ t • F v := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        intro v hv hk
        have hc : ((A - algebraMap K _ μ) ^ (k + 1)) (A v) = 0 := by
          have : Commute ((A - algebraMap K _ μ) ^ (k + 1)) A :=
            ((Commute.refl A).sub_left (Algebra.commutes μ A)).pow_left _
          rw [← End.mul_apply, this.eq, End.mul_apply, hk, map_zero]
        have h0 := ih _ (mem_step hU hv hk).1 (mem_step hU hv hk).2
        rw [map_sub, map_smul, sub_eq_zero] at h0
        rw [pow_succ, End.mul_apply, iht _ (hU v hv) hc, h0, smul_smul, ← pow_succ]
    by_contra hF
    refine hF (norm_le_zero_iff.1 (ge_of_tendsto (tendsto_zero_iff_norm_tendsto_zero.1 (h u hu))
      (Eventually.of_forall fun t => ?_)))
    rw [key t u hu hk, norm_smul, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hμ)

private lemma exists_norm_le (hU : ∀ u ∈ U, A u ∈ U) (F : V →ₗ[K] Y) {μ : K} {ρ : ℝ} (hμ : ‖μ‖ < ρ) (k : ℕ) :
    ∀ u ∈ U, ((A - algebraMap K _ μ) ^ k) u = 0 → ∃ c, ∀ t : ℕ, ‖F ((A ^ t) u)‖ ≤ c * ρ ^ t := by
  have hρ : 0 < ρ := (norm_nonneg μ).trans_lt hμ
  induction k with
  | zero => intro u _ hu; exact ⟨0, fun t => by simp_all⟩
  | succ k ih =>
    intro u hu hk
    obtain ⟨c, hc⟩ := ih _ (mem_step hU hu hk).1 (mem_step hU hu hk).2
    refine ⟨max ‖F u‖ (c / (ρ - ‖μ‖)), fun t => ?_⟩
    have hd : c ≤ max ‖F u‖ (c / (ρ - ‖μ‖)) * (ρ - ‖μ‖) :=
      (div_le_iff₀ (sub_pos.2 hμ)).1 (le_max_right _ _)
    generalize hD : max ‖F u‖ (c / (ρ - ‖μ‖)) = D at hd ⊢
    induction t with
    | zero => simpa using hD ▸ le_max_left _ _
    | succ t iht =>
      have e : F ((A ^ (t + 1)) u) = μ • F ((A ^ t) u) + F ((A ^ t) (A u - μ • u)) := by
        rw [pow_succ, End.mul_apply]; simp
      calc ‖F ((A ^ (t + 1)) u)‖ ≤ ‖μ‖ * (D * ρ ^ t) + c * ρ ^ t := by
            rw [e]
            refine (norm_add_le _ _).trans (add_le_add ?_ (hc t))
            rw [norm_smul]; gcongr
        _ ≤ D * ρ ^ (t + 1) := by
            have := mul_le_mul_of_nonneg_right hd (pow_pos hρ t).le
            rw [pow_succ]; linarith

theorem tendsto_iff_maxGenEigenspace [IsAlgClosed K] [FiniteDimensional K V] (hU : ∀ u ∈ U, A u ∈ U)
    (F : V →ₗ[K] Y) :
    (∀ u ∈ U, Tendsto (fun t => F ((A ^ t) u)) atTop (𝓝 0)) ↔
      ∀ μ : K, 1 ≤ ‖μ‖ → ∀ u ∈ U ⊓ A.maxGenEigenspace μ, F u = 0 := by
  constructor
  · rintro h μ hμ u ⟨hu, hk⟩
    obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace A μ u).1 hk
    exact apply_eq_zero hU h hμ k u hu hk
  · intro h u hu
    have hu' : u ∈ ⨆ μ, U ⊓ A.maxGenEigenspace μ := by
      have := U.inf_iSup_genEigenspace hU ⊤
      exact this ▸ ⟨hu, (End.iSup_maxGenEigenspace_eq_top A).ge trivial⟩
    refine Submodule.iSup_induction _ (motive := fun u => Tendsto (fun t => F ((A ^ t) u)) atTop (𝓝 0)) hu'
      (fun μ x hx => ?_) (by simp) fun x y hx hy => by simpa using hx.add hy
    rcases le_or_gt 1 ‖μ‖ with hμ | hμ
    · have hA : ∀ t : ℕ, (A ^ t) x ∈ U ⊓ A.maxGenEigenspace μ := fun t => by
        induction t with
        | zero => exact hx
        | succ t ih =>
          rw [pow_succ', End.mul_apply]
          exact ⟨hU _ ih.1, End.mapsTo_maxGenEigenspace_of_comm (Commute.refl A) μ ih.2⟩
      simp [h μ hμ _ (hA _)]
    · obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace A μ x).1 hx.2
      obtain ⟨ρ, h1, h2⟩ := exists_between hμ
      obtain ⟨c, hc⟩ := exists_norm_le hU F h1 k x hx.1 hk
      exact squeeze_zero_norm hc (by simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one ((norm_nonneg μ).trans h1.le) h2).const_mul c)

open scoped TensorProduct in
theorem tendsto_iff_maxGenEigenspace_baseChange {V Z : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [Module ℝ Z] [IsScalarTower ℝ ℂ Z] {A : End ℝ V} {U : Submodule ℝ V}
    (hU : ∀ u ∈ U, A u ∈ U) (F : V →ₗ[ℝ] Z) :
    (∀ u ∈ U, Tendsto (fun t => F ((A ^ t) u)) atTop (𝓝 0)) ↔
      ∀ μ : ℂ, 1 ≤ ‖μ‖ → ∀ w ∈ U.baseChange ℂ ⊓ End.maxGenEigenspace (A.baseChange ℂ) μ,
        F.liftBaseChange ℂ w = 0 := by
  have hU' : ∀ w ∈ U.baseChange ℂ, A.baseChange ℂ w ∈ U.baseChange ℂ := fun w hw => by
    have : U.baseChange ℂ ≤ (U.baseChange ℂ).comap (A.baseChange ℂ) := by
      refine (Submodule.baseChange_eq_span ..).trans_le (Submodule.span_le.2 ?_)
      rintro _ ⟨u, hu, rfl⟩
      exact Submodule.tmul_mem_baseChange_of_mem (1 : ℂ) (hU u hu)
    exact this hw
  have hF : ∀ (t : ℕ) (c : ℂ) u, F.liftBaseChange ℂ ((A.baseChange ℂ ^ t) (c ⊗ₜ u)) = c • F ((A ^ t) u) :=
    fun t c u => by rw [← LinearMap.baseChange_pow]; rfl
  rw [← tendsto_iff_maxGenEigenspace hU']
  refine ⟨fun h w hw => ?_, fun h u hu => ?_⟩
  · rw [Submodule.baseChange_eq_span] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, rfl⟩ := hw
      simpa [hF] using h u hu
    | zero => simp
    | add x y _ _ hx hy => simpa using hx.add hy
    | smul c x _ hx => simpa using hx.const_smul c
  · simpa [hF] using h _ (Submodule.tmul_mem_baseChange_of_mem 1 hu)

open scoped TensorProduct in
theorem tendsto_iff_maxGenEigenspace_real {V Y : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : End ℝ V} {U : Submodule ℝ V} (hU : ∀ u ∈ U, A u ∈ U)
    (F : V →ₗ[ℝ] Y) :
    (∀ u ∈ U, Tendsto (fun t => F ((A ^ t) u)) atTop (𝓝 0)) ↔
      ∀ μ : ℂ, 1 ≤ ‖μ‖ → ∀ w ∈ U.baseChange ℂ ⊓ End.maxGenEigenspace (A.baseChange ℂ) μ,
        F.baseChange ℂ w = 0 := by
  -- coordinates on the range of `F`, read as complex numbers
  let R := LinearMap.range F
  let b := Module.finBasis ℝ R
  let e : R ≃L[ℝ] (Fin (finrank ℝ R) → ℝ) := b.equivFunL
  let c := b.baseChange ℂ
  let G : V →ₗ[ℝ] (Fin (finrank ℝ R) → ℂ) :=
    (LinearMap.pi fun i => Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.proj i) ∘ₗ
      e.toLinearMap ∘ₗ F.rangeRestrict
  have hG : ∀ v i, G v i = (e (F.rangeRestrict v) i : ℂ) := fun _ _ => rfl
  have h1 : ∀ w, G.liftBaseChange ℂ w = 0 ↔ F.baseChange ℂ w = 0 := by
    intro w
    have a : ∀ w, G.liftBaseChange ℂ w = c.equivFun (F.rangeRestrict.baseChange ℂ w) := by
      intro w
      induction w with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul z v =>
        ext i
        simp [hG, c, e, Algebra.smul_def, mul_comm]
    have b' : F.baseChange ℂ w = R.subtype.baseChange ℂ (F.rangeRestrict.baseChange ℂ w) := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]; rfl
    have inj : Function.Injective (R.subtype.baseChange ℂ) :=
      Flat.lTensor_preserves_injective_linearMap R.subtype R.injective_subtype
    rw [a, b', map_eq_zero_iff _ inj]; simp
  rw [← (forall₂_congr fun μ _ => forall₂_congr fun w _ => h1 w),
    ← tendsto_iff_maxGenEigenspace_baseChange hU]
  refine forall₂_congr fun u _ => ?_
  have x1 : Tendsto (fun t => F ((A ^ t) u)) atTop (𝓝 0) ↔
      Tendsto (fun t => F.rangeRestrict ((A ^ t) u)) atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]; rfl
  have x2 : Tendsto (fun t => F.rangeRestrict ((A ^ t) u)) atTop (𝓝 0) ↔
      Tendsto (fun t => e (F.rangeRestrict ((A ^ t) u))) atTop (𝓝 0) := by
    have := e.toHomeomorph.isInducing.tendsto_nhds_iff (f := fun t => F.rangeRestrict ((A ^ t) u))
      (l := atTop) (y := 0)
    simpa [Function.comp_def] using this
  rw [x1, x2, tendsto_pi_nhds, tendsto_pi_nhds]
  refine forall_congr' fun i => ?_
  simp only [hG, Pi.zero_apply]
  exact_mod_cast (Complex.isometry_ofReal.isEmbedding.isInducing.tendsto_nhds_iff (y := (0 : ℝ))
    (l := atTop) (f := fun t : ℕ => e (F.rangeRestrict ((A ^ t) u)) i))

end Asymptotic

end Cascade.Inquiry.Resolution.LinearTargets
