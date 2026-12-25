import CascadeMemory.Inquiry.Wanted
import CascadeMemory.Observation.Recovery.Exactness

/-!
# What an observer gain can achieve

In finite dimension one gain `L` drives every error, within `dim V` steps, into the never-seen subspace, where no
gain acts (`exists_gain_pow_finrank_mem`); if that subspace is `0` the observer is then exact.  Some gain
makes a target's error vanish asymptotically from every start iff it already does so on the never-seen errors.
The matrices `N` that close a functional observer with feedthrough are the matrices `N₀ - L ∘ q` for one closing
`N₀`, where `q` is the quotient by the target values of states with two zero readings.  Stability of `N`, and its
characteristic polynomial, are therefore questions about gains for the pair `(N₀, q)`.
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery

open Filter Topology

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

private lemma exists_correction (C : V →ₗ[K] W) (D : Module.End K V) {P P' : Submodule K V}
    (h' : ∀ x ∈ P', D x ∈ P') (h : ∀ x ∈ P, C x = 0 → D x ∈ P') (hle : P' ≤ P) :
    ∃ M : W →ₗ[K] V, (∀ x ∈ P', M (C x) = 0) ∧ ∀ x ∈ P, D x - M (C x) ∈ P' := by
  obtain ⟨R, hR⟩ := (exists_linear_recovery_on_iff P ((P'.map C).mkQ ∘ₗ C) (P'.mkQ ∘ₗ D)).2 (by
    rintro x ⟨hx, hC⟩
    obtain ⟨x', hx', e⟩ : C x ∈ P'.map C := by simpa using hC
    have := P'.add_mem (h (x - x') (P.sub_mem hx (hle hx')) (by rw [map_sub, e, sub_self])) (h' x' hx')
    simpa using this)
  obtain ⟨s, hs⟩ := P'.mkQ.exists_rightInverse_of_surjective P'.range_mkQ
  refine ⟨s ∘ₗ R ∘ₗ (P'.map C).mkQ, fun x hx => ?_, fun x hx => ?_⟩
  · have : (P'.map C).mkQ (C x) = 0 := by simpa using ⟨x, hx, rfl⟩
    simp only [LinearMap.comp_apply, this, map_zero]
  · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
    exact (hR x hx).symm.trans (LinearMap.congr_fun hs _).symm

theorem exists_gain_pow_mem [FiniteDimensional K V] (A : Module.End K V) (C : V →ₗ[K] W) :
    ∃ L : W →ₗ[K] V, ∀ k x, ((A - L ∘ₗ C) ^ k) x ∈ (unobSub A C k).map (A ^ k) := by
  let S : ℕ → Submodule K V := fun k => (unobSub A C k).map (A ^ k)
  have hstep : ∀ k, ∀ x ∈ S k, C x = 0 → A x ∈ S (k + 1) := by
    rintro k _ ⟨z, hz, rfl⟩ hC
    refine ⟨z, fun i hi => ?_, by rw [pow_succ', Module.End.mul_apply]⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    exacts [hz i hi, hC]
  have hanti : ∀ k, S (k + 1) ≤ S k := by
    rintro k _ ⟨z, hz, rfl⟩
    exact ⟨A z, ((unobSub_succ_iff A C k z).1 hz).2, by rw [pow_succ, Module.End.mul_apply]⟩
  have hend : ∀ k, Module.finrank K V ≤ k → ∀ x ∈ S k, C x = 0 := by
    rintro k hk _ ⟨z, hz, rfl⟩
    exact unobSub_stable A C _ (unob_stable_at_finrank A C) (k + 1) (unobSub_anti A C hk hz) k (by omega)
  have key : ∀ j, ∃ L : W →ₗ[K] V, ∀ k, Module.finrank K V ≤ k + j →
      ∀ x ∈ S k, (A - L ∘ₗ C) x ∈ S (k + 1) := by
    intro j
    induction j with
    | zero => exact ⟨0, fun k hk x hx => by simpa using hstep k x hx (hend k hk x hx)⟩
    | succ j ih =>
      obtain ⟨L, hL⟩ := ih
      by_cases hj : Module.finrank K V ≤ j
      · exact ⟨L, fun k _ => hL k (by omega)⟩
      obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ + (j + 1) = Module.finrank K V := ⟨_, Nat.sub_add_cancel (by omega)⟩
      obtain ⟨M, hM, hM'⟩ := exists_correction C (A - L ∘ₗ C) (P := S k₀) (P' := S (k₀ + 1))
        (fun x hx => hanti _ (hL _ (by omega) x hx))
        (fun x hx hC => by simpa [hC] using hstep _ x hx hC) (hanti _)
      have e : ∀ x, (A - (L + M) ∘ₗ C) x = (A - L ∘ₗ C) x - M (C x) := fun x => by simp [sub_sub]
      refine ⟨L + M, fun k hk x hx => ?_⟩
      rw [e]
      rcases Nat.lt_or_ge k₀ k with h | h
      · rw [hM x (antitone_nat_of_succ_le hanti h hx), sub_zero]
        exact hL k (by omega) x hx
      · obtain rfl : k = k₀ := by omega
        exact hM' x hx
  obtain ⟨L, hL⟩ := key (Module.finrank K V)
  refine ⟨L, fun k x => ?_⟩
  induction k with
  | zero => exact ⟨x, fun i hi => absurd hi (Nat.not_lt_zero i), rfl⟩
  | succ k ih => rw [pow_succ' (A - _), Module.End.mul_apply]; exact hL k (by omega) _ ih

theorem exists_gain_pow_finrank_mem [FiniteDimensional K V] (A : Module.End K V) (C : V →ₗ[K] W) :
    ∃ L : W →ₗ[K] V, ∀ x, ((A - L ∘ₗ C) ^ Module.finrank K V) x ∈ neverSeen A C := by
  obtain ⟨L, hL⟩ := exists_gain_pow_mem A C
  refine ⟨L, fun x => ?_⟩
  obtain ⟨z, hz, e⟩ := hL (Module.finrank K V) x
  rw [← e, mem_neverSeen]
  intro k
  rw [← Module.End.mul_apply, ← pow_add]
  exact unobSub_stable A C _ (unob_stable_at_finrank A C) (k + 1) hz _ (by omega)

theorem exists_gain_tendsto_iff [FiniteDimensional K V] [TopologicalSpace Z] (A : Module.End K V)
    (C : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    (∃ L : W →ₗ[K] V, ∀ x, Tendsto (fun n => F (((A - L ∘ₗ C) ^ n) x)) atTop (𝓝 0)) ↔
      ∀ x ∈ neverSeen A C, Tendsto (fun n => F ((A ^ n) x)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨L, hL⟩ x hx
    simpa only [Exactness.gain_invisible_on_neverSeen A C L _ x hx] using hL x
  · intro h
    obtain ⟨L, hL⟩ := exists_gain_pow_finrank_mem A C
    refine ⟨L, fun x => ?_⟩
    rw [← tendsto_add_atTop_iff_nat (Module.finrank K V)]
    simpa only [pow_add, Module.End.mul_apply, Exactness.gain_invisible_on_neverSeen A C L _ _ (hL x)]
      using h _ (hL x)

/-- Pole placement for an observer gain. -/
def charpoly_gain_iff : Cascade.Wanted :=
  ⟨∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W]
    [Module K W] (A : Module.End K V) (C : V →ₗ[K] W) (p : Polynomial K),
    (∃ L : W →ₗ[K] V, (A - L ∘ₗ C).charpoly = p) ↔
      p.Monic ∧ p.natDegree = Module.finrank K V ∧
        (A.restrict (neverSeen_invariant A C)).charpoly ∣ p⟩

theorem feedthrough_closure_iff_gain (A : Module.End K V) (C : V →ₗ[K] W) (F : V →ₗ[K] Z)
    {N₀ : Module.End K Z} {E₀ J₀ : W →ₗ[K] Z}
    (h₀ : (F - E₀ ∘ₗ C) ∘ₗ A = N₀ ∘ₗ (F - E₀ ∘ₗ C) + J₀ ∘ₗ C) (N : Module.End K Z) :
    (∃ E J : W →ₗ[K] Z, (F - E ∘ₗ C) ∘ₗ A = N ∘ₗ (F - E ∘ₗ C) + J ∘ₗ C) ↔
      ∃ L : (Z ⧸ (unobSub A C 2).map F) →ₗ[K] Z, N = N₀ - L ∘ₗ ((unobSub A C 2).map F).mkQ := by
  have h2 : ∀ x ∈ unobSub A C 2, C x = 0 ∧ C (A x) = 0 := fun x hx =>
    ⟨by simpa using hx 0 (by omega), by simpa using hx 1 (by omega)⟩
  have hz : ∀ {N : Module.End K Z} {E J : W →ₗ[K] Z}, (F - E ∘ₗ C) ∘ₗ A = N ∘ₗ (F - E ∘ₗ C) + J ∘ₗ C →
      ∀ x ∈ unobSub A C 2, N (F x) = F (A x) := fun h x hx => by
    have := LinearMap.congr_fun h x
    simpa [h2 x hx] using this.symm
  constructor
  · rintro ⟨E, J, h⟩
    refine ⟨((unobSub A C 2).map F).liftQ (N₀ - N) ?_, by rw [Submodule.liftQ_mkQ, sub_sub_cancel]⟩
    rintro _ ⟨x, hx, rfl⟩
    simp [hz h x hx, hz h₀ x hx]
  · rintro ⟨L, hL⟩
    obtain ⟨R, hR⟩ := (exists_linear_recovery_on_iff ⊤ (histMap A C 2) (N ∘ₗ F - F ∘ₗ A)).2 (by
      rintro x ⟨-, hx⟩
      rw [ker_histMap] at hx
      have : ((unobSub A C 2).map F).mkQ (F x) = 0 := by simpa using ⟨x, hx, rfl⟩
      simp only [hL, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, this, map_zero, hz h₀ x hx,
        sub_zero, sub_self])
    let R₀ := R ∘ₗ LinearMap.single K (fun _ => W) 0
    let R₁ := R ∘ₗ LinearMap.single K (fun _ => W) 1
    have e : ∀ x, R₀ (C x) + R₁ (C (A x)) = N (F x) - F (A x) := fun x => by
      refine Eq.trans ?_ (hR x trivial)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
      congr 1
      funext i
      fin_cases i <;> simp [histMap]
    refine ⟨-R₁, -R₀ - N ∘ₗ R₁, LinearMap.ext fun x => ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, map_sub,
      map_neg]
    rw [← sub_eq_zero, ← sub_eq_zero.2 (e x)]
    abel

end Cascade.Observation.Recovery
