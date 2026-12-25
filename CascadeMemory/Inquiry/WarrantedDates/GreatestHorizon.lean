import CascadeMemory.Inquiry.WarrantedDates.Warranted

/-!
# When a verdict has a greatest horizon

From a warranted start `t₀` the greatest horizon is the greatest element of the order-convex
component of `W` through `t₀`, so nothing about `W` outside that component matters.  In a
conditionally complete linear order it exists exactly when the component is bounded above and its
supremum lies in `W`.  When the component is bounded above, closedness of `W`, or of the component, in the
order topology suffices for this and is not necessary.  The component is the order-convex one, not the topological one.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.WarrantedDates

open Set

variable {T : Type*}

theorem isGreatest_horizons_iff [LinearOrder T] {W : Set T} {t₀ s : T} (h₀ : t₀ ∈ W) :
    IsGreatest (horizons W t₀) s ↔ IsGreatest (W.ordConnectedComponent t₀) s := by
  have key : ∀ u, t₀ ≤ u → (u ∈ horizons W t₀ ↔ u ∈ W.ordConnectedComponent t₀) := fun u hu => by
    rw [mem_ordConnectedComponent, uIcc_of_le hu]; rfl
  have hH : t₀ ∈ horizons W t₀ := (key t₀ le_rfl).2 (self_mem_ordConnectedComponent.2 h₀)
  have hK : t₀ ∈ W.ordConnectedComponent t₀ := self_mem_ordConnectedComponent.2 h₀
  constructor
  · rintro ⟨hs, hmax⟩
    refine ⟨(key s (hmax hH)).1 hs, fun u hu => ?_⟩
    rcases le_total t₀ u with h | h
    · exact hmax ((key u h).2 hu)
    · exact h.trans (hmax hH)
  · rintro ⟨hs, hmax⟩
    refine ⟨(key s (hmax hK)).2 hs, fun u hu => ?_⟩
    rcases le_total t₀ u with h | h
    · exact hmax ((key u h).1 hu)
    · exact h.trans (hmax hK)

theorem exists_isGreatest_horizons_iff [ConditionallyCompleteLinearOrder T] {W : Set T} {t₀ : T}
    (h₀ : t₀ ∈ W) :
    (∃ s, IsGreatest (horizons W t₀) s) ↔
      BddAbove (W.ordConnectedComponent t₀) ∧ sSup (W.ordConnectedComponent t₀) ∈ W := by
  have hK : t₀ ∈ W.ordConnectedComponent t₀ := self_mem_ordConnectedComponent.2 h₀
  simp only [isGreatest_horizons_iff h₀]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨⟨s, hs.2⟩, hs.csSup_eq ▸ ordConnectedComponent_subset hs.1⟩
  · rintro ⟨hB, hW⟩
    refine ⟨_, ?_, fun u hu => le_csSup hB hu⟩
    rw [mem_ordConnectedComponent, uIcc_of_le (le_csSup hB hK)]
    intro x hx
    rcases hx.2.lt_or_eq with h | h
    · obtain ⟨u, hu, hxu⟩ := exists_lt_of_lt_csSup ⟨t₀, hK⟩ h
      exact hu (Icc_subset_uIcc ⟨hx.1, hxu.le⟩)
    · exact h ▸ hW

theorem exists_isGreatest_horizons_of_closure_subset [ConditionallyCompleteLinearOrder T]
    [TopologicalSpace T] [OrderTopology T] {W : Set T} {t₀ : T} (h₀ : t₀ ∈ W)
    (hB : BddAbove (W.ordConnectedComponent t₀))
    (hW : closure (W.ordConnectedComponent t₀) ⊆ W) :
    ∃ s, IsGreatest (horizons W t₀) s :=
  (exists_isGreatest_horizons_iff h₀).2
    ⟨hB, hW (csSup_mem_closure ⟨t₀, self_mem_ordConnectedComponent.2 h₀⟩ hB)⟩

theorem isGreatest_horizons_of_not_isClosed :
    ¬ IsClosed (Icc (0 : ℝ) 1 ∪ Ioo 2 3) ∧ IsGreatest (horizons (Icc (0 : ℝ) 1 ∪ Ioo 2 3) 0) 1 := by
  refine ⟨fun h => ?_, fun x hx => Or.inl hx, fun u hu => ?_⟩
  · have h2 : (2 : ℝ) ∈ closure (Ioo (2 : ℝ) 3) := by
      rw [closure_Ioo (by norm_num)]; constructor <;> norm_num
    have := h.closure_subset_iff.2 subset_union_right h2
    simp only [mem_union, mem_Icc, mem_Ioo] at this
    rcases this with h | h <;> linarith [h.1, h.2]
  · by_contra hu1
    have hu1 : 1 < u := not_le.1 hu1
    have hx : (min u 2) ∈ Icc (0 : ℝ) u := ⟨le_min (by linarith) (by norm_num), min_le_left _ _⟩
    rcases hu hx with h | h
    · exact absurd h.2 (not_le.2 (lt_min hu1 (by norm_num)))
    · exact absurd h.1 (not_lt.2 (min_le_right _ _))

theorem isGreatest_horizons_of_not_bddAbove :
    ¬ BddAbove (({0} ∪ Ici 1 : Set ℝ) ∩ Ici 0) ∧ IsGreatest (horizons ({0} ∪ Ici 1 : Set ℝ) 0) 0 := by
  refine ⟨?_, fun x hx => Or.inl (le_antisymm hx.2 hx.1), fun u hu => ?_⟩
  · rintro ⟨b, hb⟩
    have h1 := hb (a := max (b + 1) 1) ⟨Or.inr (mem_Ici.2 (le_max_right _ _)),
      (zero_le_one.trans (le_max_right _ _) : (0 : ℝ) ≤ _)⟩
    linarith [le_max_left (b + 1) 1]
  · by_contra h
    have h0 : 0 < u := not_le.1 h
    rcases hu (show min u (1 / 2) ∈ Icc 0 u from
      ⟨le_min h0.le (by norm_num), min_le_left _ _⟩) with h | h
    · exact absurd h (lt_min h0 (by norm_num)).ne'
    · exact absurd ((mem_Ici.1 h).trans (min_le_right _ _)) (by norm_num)

theorem isGreatest_horizons_of_not_isClosed_component :
    ¬ IsClosed ((Ioc (-1 : ℝ) 1).ordConnectedComponent 0) ∧
      IsGreatest (horizons (Ioc (-1 : ℝ) 1) 0) 1 := by
  have h0 : (0 : ℝ) ∈ Ioc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hK : (Ioc (-1 : ℝ) 1).ordConnectedComponent 0 = Ioc (-1) 1 :=
    ordConnectedComponent_subset.antisymm
      (fun _ hy => ordConnected_Ioc.uIcc_subset h0 hy)
  rw [isGreatest_horizons_iff h0, hK]
  refine ⟨fun h => ?_, isGreatest_Ioc (by norm_num)⟩
  have : (-1 : ℝ) ∈ closure (Ioc (-1 : ℝ) 1) := by
    rw [closure_Ioc (by norm_num)]; constructor <;> norm_num
  exact lt_irrefl _ (h.closure_eq ▸ this).1

theorem connectedComponentIn_bounded_without_greatest_horizon :
    connectedComponentIn (univ : Set ℕ) 0 = {0} ∧
      ¬ ∃ s, IsGreatest (horizons (univ : Set ℕ) 0) s := by
  refine ⟨(isPreconnected_connectedComponentIn.subsingleton).eq_singleton_of_mem
    (mem_connectedComponentIn (mem_univ 0)), ?_⟩
  rintro ⟨s, -, hs⟩
  exact absurd (hs (a := s + 1) (subset_univ _)) (by simp)

end Cascade.Inquiry.WarrantedDates
