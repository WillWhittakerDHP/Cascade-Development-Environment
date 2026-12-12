import Research.B045.WarrantedDates

/-!
# Critic-1 probes on btchgf45 (warranted dates)

1. `horizons_of_not_mem`: the horizon set includes vacuous horizons `u < t₀`; when `t₀ ∉ W`
   it is `Iio t₀`, nonempty in ℝ (so "possibly empty (t₀ ∉ W)" is false for the Lean `horizons`).
2. `blocks_iff_unions`: the block condition is exactly convexity of `W` on every union of blocks,
   i.e. on every family an observation that cannot split blocks can leave.  With the trivial cover
   `{H}` the hypothesis of `ordConnected_of_blocks` *is* its conclusion.
3. `needed_after_shrink`: the no-conscription law needs only that the withdrawn family shrinks;
   the retained family after learning is arbitrary.
4. `resolved_not_refinement`: an observation can resolve every history another resolves (indeed
   all of them) without refining it, even relative to `Q`: resolution order ≠ refinement order.
-/

namespace Research.B045.Critic1

open Research.B045.WarrantedDates

variable {Η T : Type*}

theorem horizons_of_not_mem [LinearOrder T] (W : Set T) (t₀ : T) (h : t₀ ∉ W) :
    horizons W t₀ = Set.Iio t₀ := by
  ext u
  simp only [horizons, Set.mem_setOf_eq, Set.mem_Iio]
  constructor
  · intro hu
    by_contra hle
    push_neg at hle
    exact h (hu ⟨le_rfl, hle⟩)
  · intro hu x hx
    exact absurd (hx.1.trans hx.2) (not_le.mpr hu)

/-- In ℝ, for `W = ∅` and `t₀ = 0`, the horizon set is nonempty and has no greatest element. -/
theorem horizons_empty_W_real :
    (horizons (∅ : Set ℝ) 0).Nonempty ∧ ¬ ∃ u ∈ horizons (∅ : Set ℝ) 0,
      ∀ v ∈ horizons (∅ : Set ℝ) 0, v ≤ u := by
  rw [horizons_of_not_mem _ _ (fun h => h)]
  refine ⟨⟨-1, by norm_num⟩, ?_⟩
  rintro ⟨u, hu, hmax⟩
  have hu' : u < 0 := hu
  have := hmax (u / 2) (show u / 2 < 0 by linarith)
  linarith

/-- The block condition is equivalent to convexity of `W` on every union of blocks. -/
theorem blocks_iff_unions [Preorder T] {ι : Type*} (B : ι → Set Η) (C : Η → T → Prop) :
    (∀ i, (warranted (B i) C).OrdConnected) ↔
      ∀ J : Set ι, (warranted (⋃ i ∈ J, B i) C).OrdConnected := by
  constructor
  · intro hB J
    exact ordConnected_of_blocks (fun i : J => B i) (⋃ i ∈ J, B i)
      (fun i => Set.subset_biUnion_of_mem i.2)
      (fun h hh => by
        simp only [Set.mem_iUnion] at hh
        obtain ⟨i, hi, hh⟩ := hh
        exact ⟨⟨i, hi⟩, hh⟩) C (fun i => hB i)
  · intro hJ i
    have := hJ {i}
    simpa using this

/-- With the single block `H`, the hypothesis of `ordConnected_of_blocks` is its conclusion. -/
theorem blocks_trivial_cover [Preorder T] (H : Set Η) (C : Η → T → Prop) :
    (∀ _i : Unit, (warranted H C).OrdConnected) ↔ (warranted H C).OrdConnected :=
  ⟨fun h => h (), fun h _ => h⟩

/-- No conscription needs only that the withdrawn family shrinks. -/
theorem needed_after_shrink (HK HKr HK' HKr' : Set Η) (C : Η → T → Prop) {t : T}
    (hshrink : HKr' ⊆ HKr) (hbefore : t ∈ warranted HK C)
    (hafter : t ∈ needed HK' HKr' C) : t ∈ needed HK HKr C :=
  ⟨hbefore, fun h => hafter.2 (warranted_anti hshrink C h)⟩

/-- Resolution order is not refinement order, even relative to `Q`. -/
theorem resolved_not_refinement :
    let Q : Fin 4 → Prop := fun h => h.val < 2
    let O : Fin 4 → ℕ := fun h => h.val / 2
    let O' : Fin 4 → ℕ := fun h => if h.val = 0 then 0 else if h.val = 3 then 2 else 1
    resolvedBy Set.univ O' Q ⊆ resolvedBy Set.univ O Q ∧
      resolvedBy Set.univ O Q = Set.univ ∧
      ¬ (∀ h₁ h₂ : Fin 4, O h₁ = O h₂ ∧ (Q h₁ ↔ Q h₂) → O' h₁ = O' h₂) := by
  intro Q O O'
  have hall : resolvedBy Set.univ O Q = Set.univ := by
    rw [resolvedBy_eq_iff]
    intro h₁ _ h₂ _ hne he
    apply hne
    simp only [O, Q] at he ⊢
    omega
  refine ⟨fun h _ => by rw [hall]; trivial, hall, ?_⟩
  intro hc
  have := hc ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨by simp [O], by simp [Q]⟩
  simp [O'] at this

end Research.B045.Critic1
