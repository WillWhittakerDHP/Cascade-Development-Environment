import Mathlib
import CascadeMemory.Observation.Recovery.LinearRecovery

/-!
# Realized secants and their span: arbitrary versus affine recovery

For `Γ ⊆ V` and linear `O : V → W`, `F : V → Z` over a field:

* `arbitrary_decoder_iff`: some function `D : W → Z` with `D (O x) = F x` on `Γ` exists iff every
  realized secant `x - x'` (`x, x' ∈ Γ`) invisible to `O` is invisible to `F`.
* `affine_decoder_iff`: for nonempty `Γ`, some *affine* `D : W →ᵃ Z` (defined on all of `W`) with
  `D (O x) = F x` on `Γ` exists iff every vector of the span of the secants invisible to `O` is invisible
  to `F`.
* `secants_affine`, `decoders_coincide_affine`: on an affine family `a + P` the secants are `P` and the two
  criteria coincide.
* `Examples.TriangleSecants`: on `Γ = {(0,0),(1,0),(0,1)}` with `O(x,y) = x + 2y`, `F(x,y) = y` an arbitrary decoder
  exists but no affine one: `(-2,1)` lies in the span, is invisible to `O`, and `F(-2,1) = 1`.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cascade.Observation.Recovery.AffineSecants

variable {K V W Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

/-- Realized secants of `Γ`. -/
def secants (Γ : Set V) : Set V := {d | ∃ x ∈ Γ, ∃ x' ∈ Γ, d = x - x'}

theorem arbitrary_decoder_iff (Γ : Set V) (O : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    (∃ D : W → Z, ∀ x ∈ Γ, D (O x) = F x) ↔ ∀ d ∈ secants Γ, O d = 0 → F d = 0 := by
  classical
  constructor
  · rintro ⟨D, hD⟩ d ⟨x, hx, x', hx', rfl⟩ h
    rw [map_sub, sub_eq_zero] at h ⊢
    rw [← hD x hx, ← hD x' hx', h]
  · intro h
    refine ⟨fun w => if hw : ∃ y ∈ Γ, O y = w then F hw.choose else 0, ?_⟩
    intro x hx
    have hw : ∃ y ∈ Γ, O y = O x := ⟨x, hx, rfl⟩
    simp only [dif_pos hw]
    obtain ⟨hy, hyx⟩ := hw.choose_spec
    have := h _ ⟨_, hy, x, hx, rfl⟩ (by rw [map_sub, hyx, sub_self])
    rwa [map_sub, sub_eq_zero] at this

theorem linear_part_on_span (Γ : Set V) (O : V →ₗ[K] W) (F : V →ₗ[K] Z) (D : W →ᵃ[K] Z)
    (hD : ∀ x ∈ Γ, D (O x) = F x) :
    ∀ v ∈ Submodule.span K (secants Γ), D.linear (O v) = F v := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hd
    have e := D.linearMap_vsub (O x) (O x')
    simp only [vsub_eq_sub] at e
    rw [show O (x - x') = O x - O x' from map_sub O x x', e, hD x hx, hD x' hx', map_sub]
  | zero => simp
  | add u w _ _ hu hw => simp only [map_add, hu, hw]
  | smul a u _ hu => simp only [map_smul, hu]

theorem affine_decoder_iff (Γ : Set V) (hΓ : Γ.Nonempty) (O : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    (∃ D : W →ᵃ[K] Z, ∀ x ∈ Γ, D (O x) = F x) ↔
      ∀ v ∈ Submodule.span K (secants Γ), O v = 0 → F v = 0 := by
  constructor
  · rintro ⟨D, hD⟩ v hv h
    rw [← linear_part_on_span Γ O F D hD v hv, h, map_zero]
  · intro h
    obtain ⟨a, ha⟩ := hΓ
    obtain ⟨T, hT⟩ := (exists_linear_recovery_on_iff _ O F).2 fun v hv => h v hv.1 hv.2
    refine ⟨T.toAffineMap + AffineMap.const K W (F a - T (O a)), fun x hx => ?_⟩
    have := hT _ (Submodule.subset_span ⟨x, hx, a, ha, rfl⟩)
    rw [map_sub, map_sub, map_sub, sub_eq_iff_eq_add] at this
    simp [this]

theorem secants_affine (a : V) (P : Submodule K V) :
    secants ((fun p => a + p) '' (P : Set V)) = P := by
  ext d
  simp only [secants, Set.mem_image, SetLike.mem_coe, Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨p', hp', rfl⟩, rfl⟩
    simpa using P.sub_mem hp hp'
  · intro hd
    exact ⟨a + d, ⟨d, hd, rfl⟩, a + 0, ⟨0, P.zero_mem, rfl⟩, by simp⟩

theorem decoders_coincide_affine (a : V) (P : Submodule K V) (O : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    (∃ D : W → Z, ∀ x ∈ (fun p => a + p) '' (P : Set V), D (O x) = F x) ↔
      ∃ D : W →ᵃ[K] Z, ∀ x ∈ (fun p => a + p) '' (P : Set V), D (O x) = F x := by
  have hne : ((fun p => a + p) '' (P : Set V)).Nonempty := ⟨a + 0, 0, P.zero_mem, rfl⟩
  rw [arbitrary_decoder_iff, affine_decoder_iff _ hne, secants_affine, Submodule.span_eq]
  all_goals exact Iff.rfl

/-! ## A triangle separating arbitrary and affine recovery -/

namespace Examples.TriangleSecants

/-- The three realized states. -/
def Γ : Set (Fin 2 → ℚ) := {![0, 0], ![1, 0], ![0, 1]}

/-- The reading `x + 2y`. -/
def O : (Fin 2 → ℚ) →ₗ[ℚ] ℚ where
  toFun v := v 0 + 2 * v 1
  map_add' u v := by simp; ring
  map_smul' c v := by simp; ring

/-- The target `y`. -/
def F : (Fin 2 → ℚ) →ₗ[ℚ] ℚ where
  toFun v := v 1
  map_add' u v := by simp
  map_smul' c v := by simp

theorem arbitrary_exists : ∃ D : ℚ → ℚ, ∀ x ∈ Γ, D (O x) = F x := by
  refine ⟨fun r => if r = 2 then 1 else 0, ?_⟩
  intro x hx
  simp only [Γ, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> norm_num [O, F]

theorem witness : ![-2, 1] ∈ Submodule.span ℚ (secants Γ) ∧ O ![-2, 1] = 0 ∧ F ![-2, 1] = 1 := by
  refine ⟨?_, by norm_num [O], by norm_num [F]⟩
  have h1 : ![1, 0] ∈ secants Γ := ⟨![1, 0], by simp [Γ], ![0, 0], by simp [Γ], by
    ext i; fin_cases i <;> simp⟩
  have h2 : ![0, 1] ∈ secants Γ := ⟨![0, 1], by simp [Γ], ![0, 0], by simp [Γ], by
    ext i; fin_cases i <;> simp⟩
  have e : (![-2, 1] : Fin 2 → ℚ) = (-2 : ℚ) • ![1, 0] + ![0, 1] := by
    ext i; fin_cases i <;> simp
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h1))
    (Submodule.subset_span h2)

theorem no_affine : ¬ ∃ D : ℚ →ᵃ[ℚ] ℚ, ∀ x ∈ Γ, D (O x) = F x := by
  rw [affine_decoder_iff Γ ⟨![0, 0], by simp [Γ]⟩]
  intro h
  obtain ⟨hm, hO, hF⟩ := witness
  have := h _ hm hO
  rw [hF] at this
  norm_num at this

end Examples.TriangleSecants

end Cascade.Observation.Recovery.AffineSecants
