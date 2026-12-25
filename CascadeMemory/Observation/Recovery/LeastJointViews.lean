import CascadeMemory.Observation.Recovery.NeverSeenHorizon

/-!
# When a target has a least self-updating view beside the readings

A target is augmented until its next value follows from its present value and the readings supplied to the observer.
The joint views `jointViews A R F` are the subspaces of `mem_jointViews_iff`.  If the supplied readings, with the
present and next value of the target, determine the next readings, one such augmentation leaves the least joint
information (`isGreatest_jointViews`).  With the whole record supplied one always does
(`isGreatest_jointViews_wholeRecord`).  In general there may be none: `ConsecutiveReadings.not_exists_isGreatest` has
an example for every positive number of consecutive readings.

When the supplied readings are a linear map `C`, the kernels `P` of the self-updating augmentations are the conditioned
invariant subspaces: some gain `L` makes `P` invariant under `A - L C` (`inf_ker_le_comap_iff_exists_gain`).

An augmentation with kernel `P` leaves out `finrank P` coordinates.  In finite dimension the most coordinates that an
augmentation with a given joint view can leave out is the dimension of the kernel of that view plus a constant
(`isGreatest_finrank_augmentation`).  Where there is a least joint view, every augmentation with the fewest coordinates
has it (`inf_eq_of_isGreatest`).  The converse fails: for `x' = (x₂, 0)` with target `x₁` and reading `x₂` the target
alone and its two-dimensional future have the same least joint view (`neverSeen_not_fewest`).

For `x' = (2 x₁ + x₂, x₁)` with target `x₁` and reading `x₂` the target alone has the least joint view and the fewest
coordinates, and its only closure has `N = 2`; for the full state some gain makes the error vanish after two steps
(`least_fewest_not_stable`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.LeastJointViews

open Module (finrank)

variable {K V Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]

theorem inf_ker_le_comap_iff_exists_gain {W : Type} [AddCommGroup W] [Module K W] (A : Module.End K V)
    (C : V →ₗ[K] W) (P : Submodule K V) :
    P ⊓ LinearMap.ker C ≤ P.comap A ↔ ∃ L : W →ₗ[K] V, ∀ x ∈ P, (A - L ∘ₗ C) x ∈ P := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := (exists_linear_recovery_on_iff P C (P.mkQ ∘ₗ A)).2 fun x hx => by simpa using h hx
    obtain ⟨s, hs⟩ := P.mkQ.exists_rightInverse_of_surjective P.range_mkQ
    refine ⟨s ∘ₗ R, fun x hx => ?_⟩
    have h1 := LinearMap.congr_fun hs (R (C x))
    have h2 := hR x hx
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
      LinearMap.comp_apply, h1, h2, sub_self]
  · rintro ⟨L, h⟩ x ⟨hx, hC⟩
    simpa [LinearMap.mem_ker.1 hC] using h x hx

/-- The states that a self-updating augmentation of the target `F` and the supplied readings together cannot tell
from `0`, where `R` is the kernel of the supplied readings and `P` that of the augmented target.  A larger member
carries less joint information, so a least joint view is a greatest member. -/
def jointViews (A : Module.End K V) (R : Submodule K V) (F : V →ₗ[K] Z) : Set (Submodule K V) :=
  {Q | ∃ P ≤ LinearMap.ker F, P ⊓ R ≤ P.comap A ∧ P ⊓ R = Q}

theorem mem_jointViews_iff {A : Module.End K V} {R : Submodule K V} {F : V →ₗ[K] Z} {Q : Submodule K V} :
    Q ∈ jointViews A R F ↔
      Q ≤ LinearMap.ker F ⊓ (LinearMap.ker F).comap A ⊓ R ∧ ∀ x ∈ Q, A x ∈ R → A x ∈ Q := by
  constructor
  · rintro ⟨P, hF, hP, rfl⟩
    exact ⟨fun x hx => ⟨⟨hF hx.1, hF (hP hx)⟩, hx.2⟩, fun x hx hA => ⟨hP hx, hA⟩⟩
  · rintro ⟨hQ, h⟩
    have e : (Q ⊔ Q.map A) ⊓ R = Q := by
      refine le_antisymm ?_ (le_inf le_sup_left fun x hx => (hQ hx).2)
      rintro _ ⟨hx, hR⟩
      obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
      exact Q.add_mem hy (h z hz (by simpa using R.sub_mem hR (hQ hy).2))
    refine ⟨Q ⊔ Q.map A, sup_le (fun x hx => (hQ hx).1.1) ?_, ?_, e⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hQ hx).1.2
    · rw [e]
      exact fun x hx => Submodule.mem_sup_right ⟨x, hx, rfl⟩

theorem isGreatest_jointViews (A : Module.End K V) {R : Submodule K V} (F : V →ₗ[K] Z)
    (hR : LinearMap.ker F ⊓ (LinearMap.ker F).comap A ⊓ R ≤ R.comap A) :
    IsGreatest (jointViews A R F) (neverSeen A F ⊓ R) := by
  have h0 := (isGreatest_neverSeen A F).1
  refine ⟨mem_jointViews_iff.2 ⟨fun x hx => ⟨⟨h0.2 hx.1, h0.2 (h0.1 hx.1)⟩, hx.2⟩,
    fun x hx hA => ⟨h0.1 hx.1, hA⟩⟩, fun Q hQ => ?_⟩
  obtain ⟨hQ, h⟩ := mem_jointViews_iff.1 hQ
  exact le_inf ((isGreatest_neverSeen A F).2 ⟨fun x hx => h x hx (hR (hQ hx)), fun x hx => (hQ hx).1.1⟩)
    fun x hx => (hQ hx).2

theorem isGreatest_jointViews_wholeRecord {W : Type} [AddCommGroup W] [Module K W] (A : Module.End K V)
    (C : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    IsGreatest (jointViews A (neverSeen A C) F) (neverSeen A F ⊓ neverSeen A C) :=
  isGreatest_jointViews A F (inf_le_right.trans (neverSeen_invariant A C))

theorem inf_ker_le_comap_inf {A : Module.End K V} {R P P' : Submodule K V} (h : P ⊓ R ≤ P.comap A)
    (h' : P' ⊓ R ≤ P'.comap A) : P ⊓ P' ⊓ R ≤ (P ⊓ P').comap A :=
  fun _ hx => ⟨h ⟨hx.1.1, hx.2⟩, h' ⟨hx.1.2, hx.2⟩⟩

theorem inf_ker_le_comap_not_sup :
    let A : Module.End ℚ (ℚ × ℚ × ℚ) := LinearMap.inr ℚ ℚ (ℚ × ℚ) ∘ₗ LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ (ℚ × ℚ)
    let R := LinearMap.ker (LinearMap.fst ℚ ℚ (ℚ × ℚ) - LinearMap.fst ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ))
    let P := LinearMap.range (LinearMap.inl ℚ ℚ (ℚ × ℚ))
    let P' := LinearMap.range (LinearMap.inr ℚ ℚ (ℚ × ℚ) ∘ₗ LinearMap.inl ℚ ℚ ℚ)
    P ⊓ R ≤ P.comap A ∧ P' ⊓ R ≤ P'.comap A ∧ ¬ (P ⊔ P') ⊓ R ≤ (P ⊔ P').comap A := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rintro _ ⟨⟨a, rfl⟩, hR⟩
    obtain rfl : a = 0 := by simpa using hR
    simp only [map_zero, zero_mem]
  · rintro _ ⟨⟨a, rfl⟩, hR⟩
    simp
  · obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, e⟩ := Submodule.mem_sup.1 (h (x := (1, 1, 0))
      ⟨Submodule.mem_sup.2 ⟨(1, 0, 0), ⟨1, rfl⟩, (0, 1, 0), ⟨1, rfl⟩, by simp⟩, by simp⟩)
    simpa using congrArg (fun x : ℚ × ℚ × ℚ => x.2.2) e

theorem inf_le_comap_iff_dualAnnihilator {A : Module.End K V} {R P : Submodule K V} :
    P ⊓ R ≤ P.comap A ↔ P.dualAnnihilator.map A.dualMap ≤ P.dualAnnihilator ⊔ R.dualAnnihilator := by
  rw [← Subspace.dualAnnihilator_inf_eq, Submodule.map_le_iff_le_comap]
  constructor
  · exact fun h φ hφ => (Submodule.mem_dualAnnihilator _).2 fun x hx =>
      (Submodule.mem_dualAnnihilator _).1 hφ _ (h hx)
  · refine fun h x hx => ?_
    rw [Submodule.mem_comap, ← Subspace.dualAnnihilator_dualCoannihilator_eq (W := P)]
    exact (Submodule.mem_dualCoannihilator _).2 fun φ hφ => (Submodule.mem_dualAnnihilator _).1 (h hφ) x hx

theorem isGreatest_finrank_augmentation [FiniteDimensional K V] {A : Module.End K V} {R : Submodule K V}
    {F : V →ₗ[K] Z} {Q : Submodule K V} (hQ : Q ∈ jointViews A R F) :
    IsGreatest {d | ∃ P ≤ LinearMap.ker F, P ⊓ R ≤ P.comap A ∧ P ⊓ R = Q ∧
      finrank K P + finrank K ↥(LinearMap.ker F ⊓ R) = d} (finrank K Q + finrank K (LinearMap.ker F)) := by
  have key : ∀ P ≤ LinearMap.ker F, finrank K ↥(P ⊔ LinearMap.ker F ⊓ R) + finrank K ↥(P ⊓ R) =
      finrank K P + finrank K ↥(LinearMap.ker F ⊓ R) := fun P hP => by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq P, ← inf_assoc, inf_eq_left.2 hP]
  constructor
  · obtain ⟨P, hF, hP, rfl⟩ := hQ
    obtain ⟨D, hD⟩ := exists_isCompl (P ⊔ LinearMap.ker F ⊓ R)
    have hF' : P ⊔ D ⊓ LinearMap.ker F ≤ LinearMap.ker F := sup_le hF inf_le_right
    have e : (P ⊔ D ⊓ LinearMap.ker F) ⊓ R = P ⊓ R := by
      refine le_antisymm (fun x hx => ⟨?_, hx.2⟩) (inf_le_inf_right _ le_sup_left)
      obtain ⟨p, hp, d, hd, rfl⟩ := Submodule.mem_sup.1 hx.1
      have : d ∈ P ⊔ LinearMap.ker F ⊓ R := by
        have h : p + d ∈ LinearMap.ker F ⊓ R := ⟨hF' hx.1, hx.2⟩
        simpa using Submodule.sub_mem _ (Submodule.mem_sup_right h) (Submodule.mem_sup_left hp)
      rw [(Submodule.disjoint_def.1 hD.disjoint) d this hd.1, add_zero]
      exact hp
    refine ⟨_, hF', e ▸ hP.trans (Submodule.comap_mono le_sup_left), e, ?_⟩
    rw [← key _ hF', e, sup_right_comm, ← sup_inf_assoc_of_le D (sup_le hF inf_le_left), hD.sup_eq_top, top_inf_eq,
      add_comm]
  · rintro _ ⟨P, hF, -, rfl, rfl⟩
    rw [← key P hF, add_comm]
    exact Nat.add_le_add_left (Submodule.finrank_mono (sup_le hF inf_le_left)) _

theorem inf_eq_of_isGreatest [FiniteDimensional K V] {A : Module.End K V} {R : Submodule K V} {F : V →ₗ[K] Z}
    {P Q : Submodule K V} (hQ : IsGreatest (jointViews A R F) Q) (hF : P ≤ LinearMap.ker F)
    (hP : P ⊓ R ≤ P.comap A)
    (h : ∀ P' ≤ LinearMap.ker F, P' ⊓ R ≤ P'.comap A → finrank K P' ≤ finrank K P) : P ⊓ R = Q := by
  have hPQ : P ⊓ R ∈ jointViews A R F := ⟨P, hF, hP, rfl⟩
  obtain ⟨P', hF', hP', -, e⟩ := (isGreatest_finrank_augmentation hQ.1).1
  have := (isGreatest_finrank_augmentation hPQ).2 ⟨P, hF, hP, rfl, rfl⟩
  have := h P' hF' hP'
  exact Submodule.eq_of_le_of_finrank_le (hQ.2 hPQ) (by omega)

theorem neverSeen_not_fewest :
    let A : Module.End ℚ (ℚ × ℚ) := LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ
    let F := LinearMap.fst ℚ ℚ ℚ
    let R := LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)
    IsGreatest (jointViews A R F) (neverSeen A F ⊓ R) ∧ LinearMap.ker F ⊓ R ≤ (LinearMap.ker F).comap A ∧
      LinearMap.ker F ⊓ R = neverSeen A F ⊓ R ∧ neverSeen A F < LinearMap.ker F := by
  intro A F R
  have h0 : ∀ x ∈ neverSeen A F, x = 0 := fun x hx =>
    Prod.ext (by simpa [F] using mem_neverSeen.1 hx 0) (by simpa [A, F] using mem_neverSeen.1 hx 1)
  have h1 : ∀ x ∈ LinearMap.ker F ⊓ R, x = 0 := fun x hx => Prod.ext hx.1 hx.2
  refine ⟨isGreatest_jointViews A F fun x hx => ?_, fun x hx => ?_, le_antisymm (fun x hx => ?_) fun x hx => ?_,
    lt_of_le_of_ne (fun x hx => ?_) fun h => ?_⟩
  · simp [A, R]
  · rw [h1 x hx]; exact zero_mem _
  · rw [h1 x hx]; exact zero_mem _
  · rw [h0 x hx.1]; exact zero_mem _
  · rw [h0 x hx]; exact zero_mem _
  · simpa using h0 (0, 1) (h ▸ rfl)

theorem least_fewest_not_stable :
    let A : Module.End ℚ (ℚ × ℚ) :=
      ((2 : ℚ) • LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ)
    let C := LinearMap.snd ℚ ℚ ℚ
    let F := LinearMap.fst ℚ ℚ ℚ
    IsGreatest (jointViews A (LinearMap.ker C) F) ⊥ ∧ LinearMap.ker F ⊓ LinearMap.ker C = ⊥ ∧
      (∀ N J : Module.End ℚ ℚ, F ∘ₗ A = N ∘ₗ F + J ∘ₗ C ↔ N 1 = 2 ∧ J 1 = 1) ∧
      ∃ L : ℚ →ₗ[ℚ] ℚ × ℚ, (A - L ∘ₗ C) ^ 2 = 0 := by
  intro A C F
  have h0 : LinearMap.ker F ⊓ LinearMap.ker C = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => Prod.ext hx.1 hx.2
  refine ⟨⟨⟨⊥, bot_le, by simp, by simp⟩, fun Q hQ => ?_⟩, h0, fun N J => ⟨fun h => ?_, fun h => ?_⟩,
    LinearMap.prod ((5 : ℚ) • LinearMap.id) ((2 : ℚ) • LinearMap.id), ?_⟩
  · obtain ⟨P, hF, -, rfl⟩ := hQ
    exact h0 ▸ inf_le_inf_right _ hF
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp [A, C, F] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · ext <;> simp [A, C, F, h.1, h.2]
  · ext <;> simp [A, C, pow_two] <;> norm_num

namespace ConsecutiveReadings

/-- `f' = g`, `g' = h`, `h' = 0`, beside a register `c₀, …, c_{r+1}` that shifts by one place at each step. -/
def A (r : ℕ) : Module.End ℚ (ℚ × ℚ × ℚ × (Fin (r + 2) → ℚ)) where
  toFun x := (x.2.1, x.2.2.1, 0, fun i => if h : i.1 + 1 < r + 2 then x.2.2.2 ⟨i + 1, h⟩ else 0)
  map_add' x y := by ext <;> simp; split_ifs <;> simp
  map_smul' a x := by ext <;> simp

/-- The reading `c₀`. -/
def C (r : ℕ) : ℚ × ℚ × ℚ × (Fin (r + 2) → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj 0 ∘ₗ LinearMap.snd ℚ _ _ ∘ₗ LinearMap.snd ℚ _ _ ∘ₗ LinearMap.snd ℚ _ _

lemma mem_unobSub_iff {r : ℕ} (N : ℕ) (hN : N ≤ r + 2) (x : ℚ × ℚ × ℚ × (Fin (r + 2) → ℚ)) :
    x ∈ unobSub (A r) (C r) N ↔ ∀ i : Fin (r + 2), i.1 < N → x.2.2.2 i = 0 := by
  have : ∀ k x (h : k < r + 2), C r ((A r ^ k) x) = x.2.2.2 ⟨k, h⟩ := by
    intro k
    induction k with
    | zero => intro x h; rfl
    | succ k ih =>
      intro x h
      rw [pow_succ, Module.End.mul_apply, ih _ (by omega)]
      simp only [A, LinearMap.coe_mk, AddHom.coe_mk, dif_pos h]
  rw [mem_unobSub]
  exact ⟨fun h i hi => by rw [← this i x i.2, h i hi], fun h k hk => by rw [this k x (by omega), h _ hk]⟩

theorem not_exists_isGreatest (r : ℕ) :
    ¬ ∃ Q, IsGreatest (jointViews (A r) (unobSub (A r) (C r) (r + 1)) (LinearMap.fst ℚ ℚ _)) Q := by
  rintro ⟨_, ⟨P, hPF, hP, rfl⟩, hub⟩
  have hR := fun x => mem_unobSub_iff (r := r) (r + 1) (by omega) x
  -- one augmentation tracks `f, g, h`, the other `f, g + c_r, h + c_{r+1}`
  let P₁ : Submodule ℚ (ℚ × ℚ × ℚ × (Fin (r + 2) → ℚ)) :=
    { carrier := {x | x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2.1 = 0}
      add_mem' := fun ha hb => by simp_all
      zero_mem' := by simp
      smul_mem' := fun a x hx => by simp_all }
  let P₂ : Submodule ℚ (ℚ × ℚ × ℚ × (Fin (r + 2) → ℚ)) :=
    { carrier := {x | x.1 = 0 ∧ x.2.1 + x.2.2.2 ⟨r, by omega⟩ = 0 ∧ x.2.2.1 + x.2.2.2 ⟨r + 1, by omega⟩ = 0}
      add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp; linear_combination ha.2.1 + hb.2.1,
        by simp; linear_combination ha.2.2 + hb.2.2⟩
      zero_mem' := by simp
      smul_mem' := fun a x hx => ⟨by simp [hx.1], by simp [← mul_add, hx.2.1], by simp [← mul_add, hx.2.2]⟩ }
  let d : Fin (r + 2) → ℚ := fun i => if i.1 = r + 1 then 1 else 0
  have hd : ∀ a b c : ℚ, ∀ t : ℚ, (a, b, c, t • d) ∈ unobSub (A r) (C r) (r + 1) := fun a b c t =>
    (hR _).2 fun i hi => by simp [d, show i.1 ≠ r + 1 by omega]
  have h₁ : ((0, 0, 0, (1 : ℚ) • d) : ℚ × ℚ × ℚ × (Fin (r + 2) → ℚ)) ∈ P :=
    (hub ⟨P₁, fun x hx => hx.1, fun x hx => ⟨hx.1.2.1, hx.1.2.2, rfl⟩, rfl⟩ ⟨⟨rfl, rfl, rfl⟩, hd _ _ _ _⟩).1
  have h₂ : ((0, 0, -1, (1 : ℚ) • d) : ℚ × ℚ × ℚ × (Fin (r + 2) → ℚ)) ∈ P := by
    refine (hub ⟨P₂, fun x hx => hx.1, fun x hx => ?_, rfl⟩ ⟨⟨rfl, by simp [d], by simp [d]⟩, hd _ _ _ _⟩).1
    have h0 := (hR x).1 hx.2 ⟨r, by omega⟩ (by simp)
    refine ⟨?_, ?_, ?_⟩
    · show x.2.1 = 0
      simpa [h0] using hx.1.2.1
    · simpa [A] using hx.1.2.2
    · simp [A]
  have h₃ : ((0, 0, 1, (0 : ℚ) • d) : ℚ × ℚ × ℚ × (Fin (r + 2) → ℚ)) ∈ P := by
    simpa using P.sub_mem h₁ h₂
  have e : ∀ a b c : ℚ, A r (a, b, c, (0 : ℚ) • d) = (b, c, 0, (0 : ℚ) • d) := fun a b c => by simp [A]; rfl
  have h₄ := hP ⟨h₃, hd _ _ _ _⟩
  rw [Submodule.mem_comap, e] at h₄
  have h₅ := hP ⟨h₄, hd _ _ _ _⟩
  rw [Submodule.mem_comap, e] at h₅
  exact one_ne_zero (hPF h₅)

end ConsecutiveReadings

end Cascade.Observation.Recovery.LeastJointViews
