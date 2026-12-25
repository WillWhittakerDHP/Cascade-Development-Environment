import CascadeMemory.Observation.ReadingVerdicts.EnlargementTests
import CascadeMemory.Observation.ReadingVerdicts.MinimalEllipsoids

/-!
# Criteria kept by an enclosing ellipsoid

Replacing each bounded nonempty set of possible values by an ellipsoid of least volume around it, inside its affine
span, keeps acceptance of a criterion exactly when the criterion is an affine subspace (possibly empty), or is closed,
convex and contained in a line (`keeps_ellipsoid_iff`).

Necessity holds for every rule whose enclosures contain the closure of the set, for a pair the segment, and for a
triangle the reflections of the vertices in the centroid (`affine_or_collinear_of_keeps`).  Sufficiency holds for every
rule whose enclosures stay in the affine span and, for a set contained in a line, in the closed convex hull
(`keeps_of_affine_or_collinear`).
-/

set_option autoImplicit false

namespace Cascade.Observation.ReadingVerdicts.MinimalEllipsoids

open Set Metric Module EnlargementTests

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Set V → Set V} {C S T : Set V}

theorem ray_mem_of_triangles (hcl : IsClosed C) (hcv : Convex ℝ C) (hcol : ¬ Collinear ℝ C)
    (ht : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ¬ Collinear ℝ {a, b, c} → (2 / 3 : ℝ) • (a + b) - (1 / 3 : ℝ) • c ∈ C)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) {r : ℝ} (hr : 0 ≤ r) :
    AffineMap.lineMap x y r ∈ C := by
  have step : ∀ y ∈ C, AffineMap.lineMap x y (4 / 3 : ℝ) ∈ C := by
    intro y hy
    rcases eq_or_ne x y with rfl | hxy
    · simpa using hx
    obtain ⟨z, hz, hzl⟩ : ∃ z ∈ C, z ∉ line[ℝ, x, y] := by
      by_contra! h
      exact hcol (Collinear.subset h (by
        rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
        exact collinear_pair ℝ x y))
    have hlim : Filter.Tendsto (fun s : ℝ => (2 / 3 : ℝ) • (y + (y + s • (z - y))) - (1 / 3 : ℝ) • x)
        (nhdsWithin 0 (Ioi 0)) (nhds (AffineMap.lineMap x y (4 / 3 : ℝ))) := by
      have hc : Continuous fun s : ℝ => (2 / 3 : ℝ) • (y + (y + s • (z - y))) - (1 / 3 : ℝ) • x := by fun_prop
      convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 2
      rw [AffineMap.lineMap_apply_module]; module
    refine hcl.mem_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    refine ht y hy _ (hcv.add_smul_sub_mem hy hz ⟨hs.1.le, hs.2⟩) x hx fun h => hzl ?_
    have hb := h.mem_affineSpan_of_mem_of_ne (p₁ := x) (p₂ := y) (p₃ := y + s • (z - y))
      (by simp) (by simp) (by simp) hxy
    convert AffineMap.lineMap_mem s⁻¹ (right_mem_affineSpan_pair ℝ x y) hb using 1
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.1.ne']; module
  have pow : ∀ n : ℕ, AffineMap.lineMap x y ((4 / 3 : ℝ) ^ n) ∈ C := fun n => by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      convert step _ ih using 1
      simp only [AffineMap.lineMap_apply_module']; rw [pow_succ]; module
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r (by norm_num : (1 : ℝ) < 4 / 3)
  have hpos : (0 : ℝ) < (4 / 3) ^ n := by positivity
  convert hcv.lineMap_mem hx (pow n) ⟨div_nonneg hr hpos.le, (div_le_one hpos).2 hn.le⟩ using 1
  simp only [AffineMap.lineMap_apply_module', add_sub_cancel_right, smul_smul, div_mul_cancel₀ _ hpos.ne']

theorem affine_or_collinear_of_keeps {K : Set (Set V)} (hK : ∀ S : Set V, S.Nonempty → Bornology.IsBounded S → S ∈ K)
    (hc : ∀ S ∈ K, closure S ⊆ E S) (hp : ∀ x y, segment ℝ x y ⊆ E {x, y})
    (ht : ∀ a b c, ¬ Collinear ℝ {a, b, c} → (2 / 3 : ℝ) • (a + b) - (1 / 3 : ℝ) • c ∈ E {a, b, c})
    (h : Keeps E K C) :
    (∃ A : AffineSubspace ℝ V, C = A) ∨ IsClosed C ∧ Convex ℝ C ∧ Collinear ℝ C := by
  have hcl : IsClosed C := isClosed_of_keeps
    (fun p => ⟨ball p 1, ball_mem_nhds p one_pos, fun S hS hne => hK S hne (isBounded_ball.subset hS)⟩) hc h
  have hcv : Convex ℝ C := convex_iff_segment_subset.2 fun x hx y hy =>
    (hp x y).trans (h _ (hK _ (insert_nonempty _ _) (toFinite _).isBounded) (pair_subset hx hy))
  by_cases hcol : Collinear ℝ C
  · exact .inr ⟨hcl, hcv, hcol⟩
  have hray := @ray_mem_of_triangles V _ _ C hcl hcv hcol fun a ha b hb c hc hn =>
    h _ (hK _ (insert_nonempty _ _) (toFinite _).isBounded)
      (insert_subset ha (pair_subset hb hc)) (ht a b c hn)
  have hl : ∀ {x y}, x ∈ C → y ∈ C → ∀ r : ℝ, AffineMap.lineMap x y r ∈ C := fun {x y} hx hy r => by
    rcases le_total 0 r with hr | hr
    · exact hray hx hy hr
    · rw [← AffineMap.lineMap_apply_one_sub]; exact hray hy hx (by linarith)
  refine .inl ⟨⟨C, fun c p₁ p₂ p₃ h₁ h₂ h₃ => ?_⟩, rfl⟩
  convert hl h₂ (hl (hl h₂ h₁ c) h₃ (1 / 2)) 2 using 1
  simp only [AffineMap.lineMap_apply_module', vsub_eq_sub, vadd_eq_add]; module

theorem keeps_of_affine_or_collinear {K : Set (Set V)} (ha : ∀ S ∈ K, E S ⊆ affineSpan ℝ S)
    (hl : ∀ S ∈ K, Collinear ℝ S → E S ⊆ closure (convexHull ℝ S))
    (h : (∃ A : AffineSubspace ℝ V, C = A) ∨ IsClosed C ∧ Convex ℝ C ∧ Collinear ℝ C) : Keeps E K C := by
  rintro S hS hSC
  obtain ⟨A, rfl⟩ | ⟨hcl, hcv, hcol⟩ := h
  · exact (ha S hS).trans (affineSpan_le.2 hSC)
  · exact (hl S hS (hcol.subset hSC)).trans (closure_minimal (convexHull_min hSC hcv) hcl)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem centroid_reflection_mem [AddCommGroup V] [Module ℝ V] {a b c : V}
    (hs : ∀ v ∈ T, (2 : ℝ) • ((1 / 3 : ℝ) • (a + b + c)) - v ∈ T) (hc : c ∈ T) :
    (2 / 3 : ℝ) • (a + b) - (1 / 3 : ℝ) • c ∈ T := by
  convert hs c hc using 1
  module

theorem subset_of_collinear (hcl : IsClosed C) (hcv : Convex ℝ C) (hcol : Collinear ℝ C) (hSC : S ⊆ C)
    (hne : S.Nonempty) (h : IsMinEllipsoid S T) : T ⊆ C := by
  obtain ⟨k, g, hk, -, hS, rfl, hmin⟩ := h
  have hS' := hcol.subset hSC
  have := hS'.finiteDimensional_vectorSpan
  have hk1 : k ≤ 1 := hk ▸ collinear_iff_finrank_le_one.1 hS'
  obtain ⟨v, hv⟩ := hne
  rintro _ ⟨x, hx, rfl⟩
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · obtain ⟨d, -, rfl⟩ := hS hv
    exact Subsingleton.elim d x ▸ hSC hv
  by_contra hxC
  let φ : ℝ →ᵃ[ℝ] V := g.comp (LinearMap.pi fun _ => LinearMap.id).toAffineMap
  have hφ : ∀ d : Fin 1 → ℝ, g d = φ (d 0) := fun d => congrArg g (funext fun i => by simp [Subsingleton.elim i 0])
  have hord : (φ ⁻¹' C).OrdConnected := (hcv.affine_preimage φ).ordConnected
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hcl.preimage φ.continuous_of_finiteDimensional).isOpen_compl (x 0)
    (by simpa [← hφ] using hxC)
  obtain ⟨σ, hσ, hside⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ t, φ t ∈ C → σ * t ≤ σ * x 0 - min δ 1 := by
    have far : ∀ t, φ t ∈ C → min δ 1 ≤ |t - x 0| := fun t ht =>
      (min_le_left _ _).trans (not_lt.1 fun h => hball (by simpa [Real.dist_eq] using h) ht)
    by_cases hl : ∃ t, φ t ∈ C ∧ t ≤ x 0
    · obtain ⟨t, ht, htx⟩ := hl
      refine ⟨1, by norm_num, fun t' ht' => ?_⟩
      have := far t' ht'
      have hlt : t' ≤ x 0 := not_lt.1 fun h => hxC (hφ x ▸ hord.out ht ht' ⟨htx, h.le⟩)
      rw [abs_of_nonpos (by linarith)] at this; linarith
    · push Not at hl
      refine ⟨-1, by norm_num, fun t' ht' => ?_⟩
      have := far t' ht'
      rw [abs_of_pos (by linarith [hl t' ht'])] at this; linarith
  have hδ0 : 0 < min δ 1 := lt_min hδ one_pos
  have hδ1 : min δ 1 ≤ 1 := min_le_right _ _
  generalize min δ 1 = η at *
  have hx1 : x 0 ^ 2 ≤ 1 := by simpa [unitBall] using hx
  have hc : (0 : ℝ) < 1 - η / 2 := by linarith
  have := hmin (((1 - η / 2) • LinearMap.id).toAffineMap + AffineMap.const ℝ _ fun _ => -(σ * (η / 2))) fun v hv => by
    obtain ⟨d, hd, rfl⟩ := hS hv
    have hd1 : d 0 ^ 2 ≤ 1 := by simpa [unitBall] using hd
    have h1 := hside (d 0) (hφ d ▸ hSC hv)
    have h2 : -1 ≤ σ * d 0 := (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))).1
    have h3 : σ * x 0 ≤ 1 := (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))).2
    refine ⟨_, ⟨fun _ => (d 0 + σ * (η / 2)) / (1 - η / 2), ?_, rfl⟩, congrArg g ?_⟩
    · simp only [unitBall, mem_setOf_eq, Fin.sum_univ_one, div_pow]
      rw [div_le_one (by positivity), ← one_mul ((d 0 + _) ^ 2), ← hσ, ← mul_pow]
      refine sq_le_sq' ?_ ?_ <;> nlinarith
    · ext i; simp [Subsingleton.elim i 0, mul_div_cancel₀ _ hc.ne']
  simp only [AffineMap.add_linear, LinearMap.toAffineMap_linear, AffineMap.const_linear, add_zero,
    LinearMap.det_smul, LinearMap.det_id, finrank_fin_fun, pow_one, mul_one] at this
  rw [abs_of_pos hc] at this; linarith

theorem keeps_ellipsoid_iff (hE : ∀ S : Set V, S.Nonempty → Bornology.IsBounded S → IsMinEllipsoid S (E S)) :
    Keeps E {S | S.Nonempty ∧ Bornology.IsBounded S} C ↔
      (∃ A : AffineSubspace ℝ V, C = A) ∨ IsClosed C ∧ Convex ℝ C ∧ Collinear ℝ C := by
  constructor
  · refine affine_or_collinear_of_keeps (fun S h1 h2 => ⟨h1, h2⟩) (fun S hS => ?_) (fun x y => ?_) fun a b c hn =>
      reflect_mem_of_triangle hn (hE _ (insert_nonempty _ _) (toFinite _).isBounded)
    · obtain ⟨k, g, -, -, hSg, he, -⟩ := hE S hS.1 hS.2
      exact he ▸ closure_minimal hSg ((isCompact_unitBall k).image g.continuous_of_finiteDimensional).isClosed
    · obtain ⟨k, g, -, -, hSg, he, -⟩ := hE {x, y} (insert_nonempty _ _) (toFinite _).isBounded
      exact he ▸ ((convex_unitBall k).affine_image g).segment_subset (hSg (by simp)) (hSg (by simp))
  · refine keeps_of_affine_or_collinear (fun S hS => ?_) fun S hS hcol => ?_
    · obtain ⟨k, g, -, hr, -, he, -⟩ := hE S hS.1 hS.2
      exact he ▸ (image_subset_range _ _).trans hr.subset
    · refine subset_of_collinear isClosed_closure (convex_convexHull ℝ S).closure ?_
        ((subset_convexHull ℝ S).trans subset_closure) hS.1 (hE S hS.1 hS.2)
      have := hcol.finiteDimensional_vectorSpan
      rw [← direction_affineSpan] at this
      have hs : closure (convexHull ℝ S) ⊆ affineSpan ℝ S :=
        closure_minimal (convexHull_subset_affineSpan S) (AffineSubspace.closed_of_finiteDimensional _)
      refine Collinear.subset hs ?_
      rwa [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]

end Cascade.Observation.ReadingVerdicts.MinimalEllipsoids
