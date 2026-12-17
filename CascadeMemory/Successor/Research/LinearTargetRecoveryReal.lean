import Research.LinearTargetRecovery

/-!
# Dated linear target recovery over `ℝ`: the all-or-nothing dichotomy and two examples

* For a real normed target space, the consistent target values at a date form either a single
  point or an unbounded set (extended diameter `0` or `⊤`), so a worst-case diameter tending to
  `0` forces exact resolution from some date on.
* A nilpotent shift on `ℝ³` where the eigenvector test passes but the date-0 target is not
  resolved (the date-1 target is).
* A hidden coordinate contracted by `1/2`: pointwise convergence of the target error to `0` on
  every unseen state, with no date resolved.
-/

namespace LinearTargetRecovery

open Filter Topology

section RealDichotomy

variable {V W Y : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A submodule of a real normed space has extended diameter `0` or `⊤`. -/
theorem ediam_submodule_eq_zero_or_top (S : Submodule ℝ Y) :
    Metric.ediam (S : Set Y) = 0 ∨ Metric.ediam (S : Set Y) = ⊤ := by
  by_cases h : S = ⊥
  · left
    subst h
    simp
  · right
    obtain ⟨w, hwS, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hmem : ((r : ℝ) / ‖w‖) • w ∈ S := S.smul_mem _ hwS
    calc (r : ENNReal) = edist (0 : Y) (((r : ℝ) / ‖w‖) • w) := by
          rw [edist_dist, dist_zero_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by positivity), div_mul_cancel₀ _ hwpos.ne',
            ENNReal.ofReal_coe_nnreal]
      _ ≤ Metric.ediam (S : Set Y) := Metric.edist_le_ediam_of_mem S.zero_mem hmem

/-- The extended diameter of the consistent target values does not depend on the true initial
state: it is the extended diameter of `(F ∘ Aᵗ)(unseen A C)`. -/
theorem ediam_consistentValues (A : V →ₗ[ℝ] V) (C : V →ₗ[ℝ] W) (F : V →ₗ[ℝ] Y) (t : ℕ) (x : V) :
    Metric.ediam (consistentValues A C F t x) =
      Metric.ediam (((unseen A C).map (F ∘ₗ (A ^ t)) : Submodule ℝ Y) : Set Y) := by
  rw [consistentValues_eq]
  exact (IsometryEquiv.addLeft (F ((A ^ t) x))).isometry.ediam_image _

/-- **Item 6b.** At each date the consistent target values have extended diameter `0` or `⊤`. -/
theorem ediam_consistentValues_eq_zero_or_top (A : V →ₗ[ℝ] V) (C : V →ₗ[ℝ] W) (F : V →ₗ[ℝ] Y)
    (t : ℕ) (x : V) :
    Metric.ediam (consistentValues A C F t x) = 0 ∨
      Metric.ediam (consistentValues A C F t x) = ⊤ := by
  rw [ediam_consistentValues]
  exact ediam_submodule_eq_zero_or_top _

/-- Extended diameter `0` of the consistent values (for any one `x`) is exactly resolution. -/
theorem ediam_consistentValues_eq_zero_iff (A : V →ₗ[ℝ] V) (C : V →ₗ[ℝ] W) (F : V →ₗ[ℝ] Y)
    (t : ℕ) (x : V) :
    Metric.ediam (consistentValues A C F t x) = 0 ↔ DatedResolved A C F t := by
  rw [ediam_consistentValues, datedResolved_iff]
  constructor
  · intro h u hu
    have hm : F ((A ^ t) u) ∈ (((unseen A C).map (F ∘ₗ (A ^ t)) : Submodule ℝ Y) : Set Y) :=
      ⟨u, hu, rfl⟩
    have := Metric.edist_le_ediam_of_mem (Submodule.zero_mem _) hm
    rw [h, nonpos_iff_eq_zero, edist_eq_zero] at this
    exact this.symm
  · intro h
    apply Metric.ediam_subsingleton
    rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
    simp only [LinearMap.comp_apply]
    rw [h u hu, h u' hu']

/-- **Item 6b'.** The consistent target values at date `t` are the single true value or an
unbounded set. -/
theorem consistentValues_singleton_or_unbounded (A : V →ₗ[ℝ] V) (C : V →ₗ[ℝ] W)
    (F : V →ₗ[ℝ] Y) (t : ℕ) (x : V) :
    consistentValues A C F t x = {F ((A ^ t) x)} ∨
      ¬ Bornology.IsBounded (consistentValues A C F t x) := by
  rcases ediam_consistentValues_eq_zero_or_top A C F t x with h | h
  · left
    have hmem : F ((A ^ t) x) ∈ consistentValues A C F t x := ⟨x, fun _ => rfl, rfl⟩
    exact (Metric.ediam_eq_zero_iff.1 h).eq_singleton_of_mem hmem
  · right
    rw [Metric.isBounded_iff_ediam_ne_top, h]
    exact fun h' => h' rfl

/-- **Item 6c.** No gradual improvement: if the extended diameter of the consistent target values
(for some initial state `x`; it is the same for all) tends to `0`, then the target is resolved at
every date from some date on. -/
theorem eventually_datedResolved_of_tendsto_ediam (A : V →ₗ[ℝ] V) (C : V →ₗ[ℝ] W)
    (F : V →ₗ[ℝ] Y) (x : V)
    (h : Tendsto (fun t => Metric.ediam (consistentValues A C F t x)) atTop (𝓝 0)) :
    ∃ m, ∀ t ≥ m, DatedResolved A C F t := by
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (h.eventually (gt_mem_nhds (show (0 : ENNReal) < 1 by norm_num)))
  refine ⟨m, fun t ht => ?_⟩
  rcases ediam_consistentValues_eq_zero_or_top A C F t x with h0 | htop
  · exact (ediam_consistentValues_eq_zero_iff A C F t x).1 h0
  · have := hm t ht
    rw [htop] at this
    exact absurd this (by simp)

end RealDichotomy

/-! ## Item 5: a nilpotent shift where the eigenvector test is not exact -/

section NilpotentExample

/-- `A (x, y, z) = (y, z, 0)`. -/
def shift3 : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun p := (p.2.1, p.2.2, 0)
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp

/-- Reading `C (x, y, z) = z`. -/
def readZ : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ where
  toFun p := p.2.2
  map_add' p q := by simp
  map_smul' c p := by simp

/-- Target `F (x, y, z) = y`. -/
def targetY : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ where
  toFun p := p.2.1
  map_add' p q := by simp
  map_smul' c p := by simp

@[simp] theorem shift3_apply (p : ℝ × ℝ × ℝ) : shift3 p = (p.2.1, p.2.2, 0) := rfl
@[simp] theorem readZ_apply (p : ℝ × ℝ × ℝ) : readZ p = p.2.2 := rfl
@[simp] theorem targetY_apply (p : ℝ × ℝ × ℝ) : targetY p = p.2.1 := rfl

theorem readZ_shift3_pow_succ (k : ℕ) (p : ℝ × ℝ × ℝ) : readZ ((shift3 ^ (k + 1)) p) = 0 := by
  rw [pow_succ', Module.End.mul_apply]
  simp

/-- The unseen subspace of the shift is the plane `z = 0`. -/
theorem mem_unseen_shift3 (u : ℝ × ℝ × ℝ) : u ∈ unseen shift3 readZ ↔ u.2.2 = 0 := by
  rw [mem_unseen_iff]
  constructor
  · intro h
    simpa using h 0
  · intro h k
    cases k with
    | zero => simpa using h
    | succ k => exact readZ_shift3_pow_succ k u

/-- The date-0 target `y` is not resolved by the full history of `z`. -/
theorem shift3_not_resolved_zero : ¬ DatedResolved shift3 readZ targetY 0 := by
  rw [datedResolved_iff]
  intro h
  have := h (0, 1, 0) ((mem_unseen_shift3 _).2 rfl)
  simp at this

/-- The date-1 target is resolved. -/
theorem shift3_resolved_one : DatedResolved shift3 readZ targetY 1 := by
  rw [datedResolved_iff]
  intro u hu
  rw [mem_unseen_shift3] at hu
  simpa using hu

/-- Every eigenvector of the shift has eigenvalue `0` and is a multiple of `(1, 0, 0)`. -/
theorem shift3_eigenvector {μ : ℝ} {v : ℝ × ℝ × ℝ}
    (hv : Module.End.HasEigenvector shift3 μ v) : μ = 0 ∧ ∃ c : ℝ, v = (c, 0, 0) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
  obtain ⟨hAv, hne⟩ := hv
  obtain ⟨a, b, c⟩ := v
  simp only [shift3_apply, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hAv
  obtain ⟨h1, h2, h3⟩ := hAv
  by_cases hμ : μ = 0
  · subst hμ
    simp only [zero_mul] at h1 h2
    exact ⟨rfl, a, by rw [h1, h2]⟩
  · exfalso
    have hc : c = 0 := by
      rcases mul_eq_zero.1 h3.symm with h | h
      · exact absurd h hμ
      · exact h
    have hb : b = 0 := by
      rw [hc] at h2
      rcases mul_eq_zero.1 h2.symm with h | h
      · exact absurd h hμ
      · exact h
    have ha : a = 0 := by
      rw [hb] at h1
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact absurd h hμ
      · exact h
    exact hne (by rw [ha, hb, hc]; rfl)

/-- **Item 5.** The eigenvector test is not exact: the target vanishes on every eigenvector of
the shift (and these lie in the unseen subspace), yet `(0, 1, 0)` is unseen with target value
`1`, so the date-0 target is not resolved; the date-1 target is resolved. -/
theorem shift3_eigenvector_test_not_exact :
    (∀ μ v, Module.End.HasEigenvector shift3 μ v → v ∈ unseen shift3 readZ ∧ targetY v = 0) ∧
      ((0, 1, 0) : ℝ × ℝ × ℝ) ∈ unseen shift3 readZ ∧ targetY (0, 1, 0) ≠ 0 ∧
      ¬ DatedResolved shift3 readZ targetY 0 ∧ DatedResolved shift3 readZ targetY 1 := by
  refine ⟨fun μ v hv => ?_, (mem_unseen_shift3 _).2 rfl, by simp, shift3_not_resolved_zero,
    shift3_resolved_one⟩
  obtain ⟨-, c, rfl⟩ := shift3_eigenvector hv
  exact ⟨(mem_unseen_shift3 _).2 rfl, rfl⟩

end NilpotentExample

/-! ## Item 6d: pointwise decay without resolution -/

section ContractionExample

/-- `A (x, y) = (x, y / 2)`: the hidden coordinate is contracted by `1/2`. -/
noncomputable def halfHidden : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun p := (p.1, (1 / 2 : ℝ) * p.2)
  map_add' p q := by ext <;> simp; ring
  map_smul' c p := by ext <;> simp; ring

/-- Reading `C (x, y) = x`. -/
def readFst : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ

/-- Target `F (x, y) = y`. -/
def targetSnd : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ

theorem halfHidden_pow_apply (k : ℕ) (p : ℝ × ℝ) :
    (halfHidden ^ k) p = (p.1, (1 / 2 : ℝ) ^ k * p.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp only [halfHidden, LinearMap.coe_mk, AddHom.coe_mk, pow_succ]
    ext <;> simp; ring

theorem mem_unseen_halfHidden (u : ℝ × ℝ) : u ∈ unseen halfHidden readFst ↔ u.1 = 0 := by
  rw [mem_unseen_iff]
  simp [readFst, halfHidden_pow_apply]

/-- **Item 6d.** On every unseen state the date-`t` target tends to `0`, yet the target is
resolved at no date. -/
theorem halfHidden_tendsto_but_never_resolved :
    (∀ v ∈ unseen halfHidden readFst,
        Tendsto (fun t : ℕ => targetSnd ((halfHidden ^ t) v)) atTop (𝓝 0)) ∧
      ∀ t, ¬ DatedResolved halfHidden readFst targetSnd t := by
  constructor
  · intro v _
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_const v.2
    simpa [targetSnd, halfHidden_pow_apply] using h
  · intro t ht
    rw [datedResolved_iff] at ht
    have := ht (0, 1) ((mem_unseen_halfHidden _).2 rfl)
    simp [targetSnd, halfHidden_pow_apply] at this

/-- Consequently the consistent target values have infinite extended diameter at every date. -/
theorem halfHidden_ediam_eq_top (t : ℕ) (x : ℝ × ℝ) :
    Metric.ediam (consistentValues halfHidden readFst targetSnd t x) = ⊤ := by
  rcases ediam_consistentValues_eq_zero_or_top halfHidden readFst targetSnd t x with h | h
  · exact absurd ((ediam_consistentValues_eq_zero_iff _ _ _ t x).1 h)
      (halfHidden_tendsto_but_never_resolved.2 t)
  · exact h

end ContractionExample

end LinearTargetRecovery
