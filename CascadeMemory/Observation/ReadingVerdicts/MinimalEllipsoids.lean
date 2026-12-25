import Mathlib

/-!
# The ellipsoid of least volume around a set

The ellipsoid is taken inside the affine span of the set, so it is degenerate when the span is.  A bounded nonempty set
in a finite-dimensional space has one (`exists_isMinEllipsoid`).  The one around a triangle contains the reflections of
the vertices in the centroid (`reflect_mem_of_triangle`).  The operation is not monotone: that of the square `(±1, ±1)`
does not contain that of three of its vertices (`minEllipsoid_not_monotone`).
-/

set_option autoImplicit false

namespace Cascade.Observation.ReadingVerdicts.MinimalEllipsoids

open Set Metric Module

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S T : Set V}

/-- The unit ball of `ℝᵏ`. -/
def unitBall (k : ℕ) : Set (Fin k → ℝ) := {x | ∑ i, x i ^ 2 ≤ 1}

/-- `T` is an ellipsoid of least volume containing `S`, inside the affine span of `S`: the image of the unit ball under
an affine parametrization `g` of that span.  The other ellipsoids of the span are images under `g ∘ h`, and `|det h|` is
the ratio of the volumes. -/
def IsMinEllipsoid (S T : Set V) : Prop :=
  ∃ (k : ℕ) (g : (Fin k → ℝ) →ᵃ[ℝ] V), finrank ℝ (vectorSpan ℝ S) = k ∧
    range g = affineSpan ℝ S ∧ S ⊆ g '' unitBall k ∧ T = g '' unitBall k ∧
    ∀ h : (Fin k → ℝ) →ᵃ[ℝ] (Fin k → ℝ), S ⊆ g '' (h '' unitBall k) → 1 ≤ |LinearMap.det h.linear|

theorem isCompact_unitBall (k : ℕ) : IsCompact (unitBall k) := by
  refine (isCompact_Icc (a := fun _ => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun x hx => ?_
  have h : ∀ i, |x i| ≤ 1 := fun i => (sq_le_one_iff_abs_le_one _).1
    ((Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans hx)
  exact ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩

theorem convex_unitBall (k : ℕ) : Convex ℝ (unitBall k) := by
  intro x hx y hy a b ha hb hab
  simp only [unitBall, mem_setOf_eq] at hx hy ⊢
  calc ∑ i, (a • x + b • y) i ^ 2 ≤ ∑ i, (a * x i ^ 2 + b * y i ^ 2) := Finset.sum_le_sum fun i _ => by
        simpa using (even_two.convexOn_pow (𝕜 := ℝ)).2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab
    _ ≤ 1 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; nlinarith

theorem exists_isMinEllipsoid [FiniteDimensional ℝ V] (hne : S.Nonempty) (hb : Bornology.IsBounded S) :
    ∃ T, IsMinEllipsoid S T := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨k, hk⟩ : ∃ k, finrank ℝ (vectorSpan ℝ S) = k := ⟨_, rfl⟩
  let e : (Fin k → ℝ) ≃ₗ[ℝ] vectorSpan ℝ S := LinearEquiv.ofFinrankEq _ _ (by simp [hk])
  let g : (Fin k → ℝ) →ᵃ[ℝ] V := ((vectorSpan ℝ S).subtype ∘ₗ e.toLinearMap).toAffineMap + AffineMap.const ℝ _ a
  have hgr : range g = affineSpan ℝ S := by
    ext x
    rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem (subset_affineSpan ℝ S ha),
      direction_affineSpan]
    refine ⟨?_, fun h => ⟨e.symm ⟨_, h⟩, by simp [g]⟩⟩
    rintro ⟨y, rfl⟩; simp [g]
  have hgi : Function.Injective g := fun x y h => by simpa [g] using h
  have hsp : affineSpan ℝ (g ⁻¹' S) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have h : g x ∈ affineSpan ℝ (g '' (g ⁻¹' S)) := by
      rw [image_preimage_eq_of_subset (hgr ▸ subset_affineSpan ℝ S)]; exact hgr.subset (mem_range_self x)
    rw [← AffineSubspace.map_span] at h
    obtain ⟨y, hy, hxy⟩ := h
    exact hgi hxy ▸ hy
  obtain ⟨t, ht, b, hbt⟩ := AffineBasis.exists_affine_subbasis hsp
  have := b.finite
  have := Fintype.ofFinite t
  -- the affine self-maps `x ↦ L x + c` that take `S` into the ball form a compact set
  let Φ : ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) × (Fin k → ℝ) →ₗ[ℝ] (t → Fin k → ℝ) :=
    { toFun := fun f i => f.1 i + f.2
      map_add' := fun f f' => by ext; simp; ring
      map_smul' := fun r f => by ext; simp; ring }
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun f hf => by
    have h : ∀ x, f.1 x + f.2 = 0 := fun x => by
      have hle : affineSpan ℝ (range b) ≤ (AffineSubspace.mk' (0 : Fin k → ℝ) ⊥).comap
          ((f.1 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)).toAffineMap + AffineMap.const ℝ _ f.2) := by
        refine affineSpan_le.2 ?_
        rintro _ ⟨i, rfl⟩
        have : f.1 i + f.2 = 0 := congrFun hf i
        simpa [hbt] using this
      simpa using hle (b.tot ▸ AffineSubspace.mem_top ℝ (Fin k → ℝ) x)
    have h2 : f.2 = 0 := by simpa using h 0
    exact Prod.ext (ContinuousLinearMap.ext fun x => by simpa [h2] using h x) h2
  let M := {f : ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) × (Fin k → ℝ) | ∀ x ∈ g ⁻¹' S, f.1 x + f.2 ∈ unitBall k}
  have hM : IsCompact M := by
    refine ((LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hΦ)).isCompact_preimage
      (isCompact_univ_pi fun _ => isCompact_unitBall k)).of_isClosed_subset ?_ fun f hf i _ => hf i (ht i.2)
    simp only [M, setOf_forall]
    exact isClosed_biInter fun x _ => (isCompact_unitBall k).isClosed.preimage (by fun_prop)
  obtain ⟨f₀, hf₀, hd₀⟩ : ∃ f ∈ M, LinearMap.det (f.1 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) ≠ 0 := by
    have hb' : Bornology.IsBounded (g ⁻¹' S) := by
      obtain ⟨K, -, hK⟩ := ((vectorSpan ℝ S).subtype ∘ₗ e.toLinearMap).exists_antilipschitzWith
        (LinearMap.ker_eq_bot.2 fun x y h => by simpa using h)
      refine AntilipschitzWith.isBounded_preimage (K := K) (fun x y => ?_) hb
      simpa [g] using hK x y
    obtain ⟨R, hR, hbR⟩ := hb'.exists_pos_norm_le
    have hR' : 0 < 1 + k * R ^ 2 := by positivity
    refine ⟨((1 + k * R ^ 2)⁻¹ • ContinuousLinearMap.id ℝ _, 0), fun x hx => ?_, ?_⟩
    · have : ∑ i, x i ^ 2 ≤ k * R ^ 2 := by
        simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => x i ^ 2) (R ^ 2) fun i _ =>
          sq_le_sq' (by linarith [(abs_le.1 ((norm_le_pi_norm x i).trans (hbR x hx))).1])
            ((abs_le.1 ((norm_le_pi_norm x i).trans (hbR x hx))).2)
      simp only [unitBall, mem_setOf_eq, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, add_zero,
        Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [inv_pow, inv_mul_le_one₀ (by positivity)]
      nlinarith [sq_nonneg (k * R ^ 2 : ℝ), show 0 ≤ k * R ^ 2 by positivity]
    · simp [LinearMap.det_smul, hR'.ne']
  obtain ⟨f, hf, hmax⟩ := hM.exists_isMaxOn ⟨f₀, hf₀⟩
    (f := fun f => |LinearMap.det (f.1 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))|)
    ((ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := Fin k → ℝ)).comp continuous_fst).abs.continuousOn
  have hd : LinearMap.det (f.1 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) ≠ 0 :=
    abs_pos.1 ((abs_pos.2 hd₀).trans_le (hmax hf₀))
  let l := LinearEquiv.ofIsUnitDet (f := (f.1 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))) (v := Pi.basisFun ℝ (Fin k))
    (v' := Pi.basisFun ℝ (Fin k)) (by simpa using hd)
  have hl : ∀ x, l x = f.1 x := fun x => rfl
  let q : (Fin k → ℝ) ≃ᵃ[ℝ] (Fin k → ℝ) := (l.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ _ f.2)).symm
  have hq : ∀ x ∈ g ⁻¹' S, q (f.1 x + f.2) = x := fun x _ => by
    rw [AffineEquiv.symm_apply_eq]; simp [hl, add_comm]
  have hSr : ∀ v ∈ S, ∃ x ∈ g ⁻¹' S, g x = v := fun v hv => by
    obtain ⟨x, rfl⟩ := hgr.symm.subset (subset_affineSpan ℝ S hv); exact ⟨x, hv, rfl⟩
  refine ⟨_, k, g.comp q.toAffineMap, hk, ?_, fun v hv => ?_, rfl, fun h hh => ?_⟩
  · rw [← hgr]; exact q.surjective.range_comp g
  · obtain ⟨x, hx, rfl⟩ := hSr v hv
    exact ⟨_, hf x hx, congrArg g (hq x hx)⟩
  -- a competitor `h` has an inverse taking `S` into the ball
  have hy : ∀ x ∈ g ⁻¹' S, ∃ y ∈ unitBall k, h y = f.1 x + f.2 := fun x hx => by
    obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := hh hx
    exact ⟨y, hy, q.injective ((hgi he).trans (hq x hx).symm)⟩
  have hsurj : Function.Surjective h := fun z => by
    have : affineSpan ℝ (g ⁻¹' S) ≤ (⊤ : AffineSubspace ℝ (Fin k → ℝ)).map (q.toAffineMap.comp h) :=
      affineSpan_le.2 fun x hx => by
        obtain ⟨y, -, hy⟩ := hy x hx
        exact ⟨y, trivial, by simpa [hy] using hq x hx⟩
    obtain ⟨y, -, hy⟩ := this (hsp ▸ AffineSubspace.mem_top ℝ _ (q z))
    exact ⟨y, q.injective hy⟩
  have hs' := (AffineMap.linear_surjective_iff h).2 hsurj
  let m := LinearEquiv.ofBijective h.linear ⟨LinearMap.injective_iff_surjective.2 hs', hs'⟩
  have hm : ∀ y, m y = h y - h 0 := fun y => by
    rw [show h y = h.linear y + h 0 from congrFun h.decomp y, add_sub_cancel_right]; rfl
  have := hmax (show (LinearMap.toContinuousLinearMap (m.symm.toLinearMap ∘ₗ f.1.toLinearMap), m.symm (f.2 - h 0)) ∈ M
    from fun x hx => by
      obtain ⟨y, hyb, hy⟩ := hy x hx
      convert hyb using 1
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe, ← map_add]
      rw [LinearEquiv.symm_apply_eq, hm, hy]; simp; abel)
  replace this : |LinearMap.det (m.symm.toLinearMap ∘ₗ f.1.toLinearMap)| ≤ |LinearMap.det f.1.toLinearMap| := this
  rw [LinearMap.det_comp, abs_mul] at this
  have h1 : |LinearMap.det (m.symm : (Fin k → ℝ) →ₗ[ℝ] _)| ≤ 1 :=
    le_of_mul_le_mul_right (by simpa using this) (abs_pos.2 hd)
  have h2 : |LinearMap.det (m : (Fin k → ℝ) →ₗ[ℝ] _)| * |LinearMap.det (m.symm : (Fin k → ℝ) →ₗ[ℝ] _)| = 1 := by
    rw [← abs_mul, LinearEquiv.det_mul_det_symm, abs_one]
  change 1 ≤ |LinearMap.det (m : (Fin k → ℝ) →ₗ[ℝ] _)|
  nlinarith [abs_nonneg (LinearMap.det (m : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)))]
/-! ## In the plane

In `one_le_area`, `c` is the centre and `u`, `w` are conjugate half-axes of an ellipse that contains `S`, in the
coordinates of the minimal one. -/

theorem one_le_area {S : Set V} {g : (Fin 2 → ℝ) →ᵃ[ℝ] V}
    (hmin : ∀ h : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ), S ⊆ g '' (h '' unitBall 2) → 1 ≤ |LinearMap.det h.linear|)
    (c u w : Fin 2 → ℝ) (hS : ∀ v ∈ S, ∃ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 ∧ v = g (c + x • u + y • w)) :
    1 ≤ |u 0 * w 1 - w 0 * u 1| := by
  have := hmin ((Matrix.toLin' !![u 0, w 0; u 1, w 1]).toAffineMap + AffineMap.const ℝ _ c) fun v hv => by
    obtain ⟨x, y, hxy, rfl⟩ := hS v hv
    refine ⟨_, ⟨![x, y], by simpa [unitBall] using hxy, rfl⟩, congrArg g ?_⟩
    ext i; fin_cases i <;> simp [Matrix.toLin'_apply] <;> ring
  simpa [LinearMap.det_toLin', Matrix.det_fin_two] using this

theorem reflect_mem_of_triangle {a b c : V} (hn : ¬ Collinear ℝ {a, b, c}) (h : IsMinEllipsoid {a, b, c} T) :
    (2 / 3 : ℝ) • (a + b) - (1 / 3 : ℝ) • c ∈ T := by
  obtain ⟨k, g, hk, -, hS, rfl, hmin⟩ := h
  have hr : range ![a, b, c] = {a, b, c} := by
    ext; simp [eq_comm]; tauto
  have := (affineIndependent_iff_not_collinear_set.2 hn).finrank_vectorSpan (n := 2) (by simp)
  rw [hr, hk] at this
  subst this
  obtain ⟨p, hp, rfl⟩ := hS (by simp : a ∈ _)
  obtain ⟨q, hq, rfl⟩ := hS (by simp : b ∈ _)
  obtain ⟨r, hr', rfl⟩ := hS (by simp : c ∈ _)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hA := one_le_area hmin ((1 / 3 : ℝ) • (p + q + r)) (p - (1 / 3 : ℝ) • (p + q + r)) ((√3 / 3) • (q - r)) (by
    rintro v (rfl | rfl | rfl)
    · exact ⟨1, 0, by norm_num, by congr 1; module⟩
    · refine ⟨-1 / 2, √3 / 2, by nlinarith, congrArg g ?_⟩
      ext i; simp; linear_combination (-(q i - r i) / 6) * h3
    · refine ⟨-1 / 2, -√3 / 2, by nlinarith, congrArg g ?_⟩
      ext i; simp; linear_combination ((q i - r i) / 6) * h3)
  simp only [unitBall, mem_setOf_eq, Fin.sum_univ_two] at hp hq hr'
  obtain ⟨s, hs, hs2⟩ : ∃ s, s = √3 / 3 ∧ s ^ 2 = 1 / 3 := ⟨_, rfl, by rw [div_pow, h3]; norm_num⟩
  simp only [← hs, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hA
  have e0 : (s * (q 0 - r 0)) ^ 2 = (q 0 - r 0) ^ 2 / 3 := by rw [mul_pow, hs2]; ring
  have e1 : (s * (q 1 - r 1)) ^ 2 = (q 1 - r 1) ^ 2 / 3 := by rw [mul_pow, hs2]; ring
  generalize s * (q 0 - r 0) = w0 at *
  generalize s * (q 1 - r 1) = w1 at *
  have hm : (p 0 + q 0 + r 0) ^ 2 + (p 1 + q 1 + r 1) ^ 2 ≤ 0 := by
    rcases le_abs.1 hA with hA | hA
    · nlinarith [sq_nonneg (p 0 - 1 / 3 * (p 0 + q 0 + r 0) - w1), sq_nonneg (p 1 - 1 / 3 * (p 1 + q 1 + r 1) + w0)]
    · nlinarith [sq_nonneg (p 0 - 1 / 3 * (p 0 + q 0 + r 0) + w1), sq_nonneg (p 1 - 1 / 3 * (p 1 + q 1 + r 1) - w0)]
  have h0 : p 0 + q 0 + r 0 = 0 := by nlinarith [sq_nonneg (p 1 + q 1 + r 1)]
  have h1 : p 1 + q 1 + r 1 = 0 := by nlinarith
  have hg : ∀ x, g x = g.linear x + g 0 := congrFun g.decomp
  refine ⟨-r, by simpa [unitBall] using hr', ?_⟩
  have : -r = (2 / 3 : ℝ) • (p + q) - (1 / 3 : ℝ) • r := by
    ext i; fin_cases i <;> simp <;> linarith
  rw [this, hg, hg p, hg q, hg r]
  simp only [map_sub, map_smul, map_add]; module

theorem eq_of_area {a b u₀ u₁ w₀ w₁ : ℝ} (h : a ^ 2 + b ^ 2 + (u₀ ^ 2 + u₁ ^ 2) + (w₀ ^ 2 + w₁ ^ 2) ≤ 1)
    (hA : 1 ≤ |2 * (u₀ * w₁ - w₀ * u₁)|) :
    a = 0 ∧ b = 0 ∧ u₀ ^ 2 + w₀ ^ 2 = 1 / 2 ∧ u₁ ^ 2 + w₁ ^ 2 = 1 / 2 ∧ u₀ * u₁ + w₀ * w₁ = 0 := by
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  obtain ⟨σ, hσ, e₀, e₁⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ u₀ = σ * w₁ ∧ u₁ = -(σ * w₀) := by
    rcases le_abs.1 hA with hA | hA
    · refine ⟨1, by norm_num, ?_, ?_⟩ <;> nlinarith [sq_nonneg (u₀ - w₁), sq_nonneg (u₁ + w₀)]
    · refine ⟨-1, by norm_num, ?_, ?_⟩ <;> nlinarith [sq_nonneg (u₀ + w₁), sq_nonneg (u₁ - w₀)]
  have hA' : 1 ≤ 2 * (w₀ ^ 2 + w₁ ^ 2) := hA.trans (by
    rw [e₀, e₁, show 2 * (σ * w₁ * w₁ - w₀ * -(σ * w₀)) = σ * (2 * (w₀ ^ 2 + w₁ ^ 2)) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * (w₀ ^ 2 + w₁ ^ 2))]
    exact mul_le_of_le_one_left (by positivity) ((sq_le_one_iff_abs_le_one σ).1 hσ.le))
  have e : u₀ ^ 2 = w₁ ^ 2 ∧ u₁ ^ 2 = w₀ ^ 2 := by constructor <;> simp [e₀, e₁, mul_pow, hσ]
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith), pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
    by linarith, by linarith, by rw [e₀, e₁]; linear_combination -(w₀ * w₁) * hσ⟩

theorem minEllipsoid_not_monotone : ∃ S T : Set (ℝ × ℝ), T ⊆ S ∧ S.Finite ∧
    ∀ A B, IsMinEllipsoid S A → IsMinEllipsoid T B → ¬ B ⊆ A := by
  have hn : ¬ Collinear ℝ {((-1 : ℝ), (1 : ℝ)), (1, 1), (1, -1)} := by
    intro h
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := ((1 : ℝ), (1 : ℝ))) (by simp)).1 h
    obtain ⟨r, hr⟩ := hv (-1, 1) (by simp)
    obtain ⟨t, ht⟩ := hv (1, -1) (by simp)
    simp only [Prod.ext_iff, vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hr ht
    have : r * v.1 * (t * v.2) = r * v.2 * (t * v.1) := by ring
    rw [show r * v.1 = -2 by linarith, show r * v.2 = 0 by linarith, show t * v.2 = -2 by linarith] at this
    norm_num at this
  refine ⟨{(-1, 1), (1, 1), (1, -1), (-1, -1)}, {(-1, 1), (1, 1), (1, -1)}, by grind, toFinite _,
    fun A B hA hB hBA => ?_⟩
  have hp := hBA (reflect_mem_of_triangle hn hB)
  obtain ⟨k, g, hk, -, hS, rfl, hmin⟩ := hA
  have := (affineIndependent_iff_not_collinear_set.2 hn).finrank_vectorSpan (n := 2) (by simp)
  have h2 : finrank ℝ (vectorSpan ℝ {((-1 : ℝ), (1 : ℝ)), (1, 1), (1, -1), (-1, -1)}) = 2 := by
    refine le_antisymm ((Submodule.finrank_le _).trans (by simp)) (this.symm.le.trans
      (Submodule.finrank_mono (vectorSpan_mono ℝ ?_)))
    simp [Matrix.range_cons]; grind
  obtain rfl := hk.symm.trans h2
  obtain ⟨p, hp1, ep⟩ := hS (by simp : ((-1 : ℝ), (1 : ℝ)) ∈ _)
  obtain ⟨q, hq1, eq⟩ := hS (by simp : ((1 : ℝ), (1 : ℝ)) ∈ _)
  obtain ⟨r, hr1, er⟩ := hS (by simp : ((1 : ℝ), (-1 : ℝ)) ∈ _)
  obtain ⟨s, hs1, es⟩ := hS (by simp : ((-1 : ℝ), (-1 : ℝ)) ∈ _)
  have hg : ∀ x, g x = g.linear x + g 0 := congrFun g.decomp
  obtain ⟨c, hc⟩ : ∃ c, c = (1 / 4 : ℝ) • (p + q + r + s) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (1 / 4 : ℝ) • (q + r - p - s) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (1 / 4 : ℝ) • (p + q - r - s) := ⟨_, rfl⟩
  have hgc : ∀ x y : ℝ, g (c + x • u + y • w) = (x, y) := fun x y => by
    have : ∀ x y : ℝ, g (c + x • u + y • w) = ((1 - x + y) / 4 : ℝ) • g p + ((1 + x + y) / 4 : ℝ) • g q +
        ((1 + x - y) / 4 : ℝ) • g r + ((1 - x - y) / 4 : ℝ) • g s := fun x y => by
      rw [hc, hu, hw, hg, hg p, hg q, hg r, hg s]; simp only [map_sub, map_smul, map_add]; module
    rw [this, ep, eq, er, es]; ext <;> simp <;> ring
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hA := one_le_area hmin c (√2 • u) (√2 • w) fun v hv => by
    refine ⟨v.1 / √2, v.2 / √2, ?_, ?_⟩
    · rw [div_pow, div_pow, h22]; rcases hv with rfl | rfl | rfl | rfl <;> norm_num
    · rw [smul_smul, smul_smul, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity), hgc]
  obtain ⟨z, hz, hgz⟩ := hp
  simp only [Pi.smul_apply, smul_eq_mul] at hA
  rw [show √2 * u 0 * (√2 * w 1) - √2 * w 0 * (√2 * u 1) = 2 * (u 0 * w 1 - w 0 * u 1) by
    linear_combination (u 0 * w 1 - w 0 * u 1) * h22] at hA
  simp only [unitBall, mem_setOf_eq, Fin.sum_univ_two] at hp1 hq1 hr1 hs1 hz
  have hs4 : c 0 ^ 2 + c 1 ^ 2 + (u 0 ^ 2 + u 1 ^ 2) + (w 0 ^ 2 + w 1 ^ 2) ≤ 1 := by
    simp only [hc, hu, hw, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    nlinarith [sq_nonneg (p 0 - q 0 + r 0 - s 0), sq_nonneg (p 1 - q 1 + r 1 - s 1)]
  -- the coordinates of `z` along `u` and `w`, which are orthogonal and of square length `1 / 2`
  obtain ⟨hc0, hc1, h1, h2, h3⟩ := eq_of_area hs4 hA
  have hz' : z = c + (2 * (z 0 * u 0 + z 1 * u 1)) • u + (2 * (z 0 * w 0 + z 1 * w 1)) • w := by
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · linear_combination -hc0 - 2 * z 0 * h1 - 2 * z 1 * h3
    · linear_combination -hc1 - 2 * z 1 * h2 - 2 * z 0 * h3
  rw [hz', hgc] at hgz
  simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hgz
  have : (2 * (z 0 * u 0 + z 1 * u 1)) ^ 2 + (2 * (z 0 * w 0 + z 1 * w 1)) ^ 2 = 2 * (z 0 ^ 2 + z 1 ^ 2) := by
    linear_combination 4 * z 0 ^ 2 * h1 + 4 * z 1 ^ 2 * h2 + 8 * z 0 * z 1 * h3
  rw [hgz.1, hgz.2] at this; linarith

end Cascade.Observation.ReadingVerdicts.MinimalEllipsoids
