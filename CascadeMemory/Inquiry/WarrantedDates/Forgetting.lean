import CascadeMemory.Inquiry.WarrantedDates.GreatestHorizon
import CascadeMemory.Inquiry.WarrantedDates.ObservableForgetting

/-!
# Forgetting a report, expiry of a verdict, interval verdicts

Withdrawing the report `r` enlarges the retained family `HK` to `HKr`; `warranted`, `horizons` and `needed` are those of
`Inquiry/WarrantedDates/Warranted.lean`.

1. **When a report can be forgotten.**  `r` is never needed at the dates `T'`, whatever is learned that some retained
   history satisfies, exactly when at each date of `T'` either every retained history fails `C`, or every history that
   only the withdrawal of `r` admits satisfies `C` (`never_needed_consistent_iff`; for smaller classes of learnings,
   `never_needed_iff_pairSafe`).  If learnings that no retained history satisfies are allowed too, the second
   alternative is required at every date (`never_needed_all_iff`); for consistent learnings it is not (`naive_fails`).
   Not being needed now is strictly weaker (`not_needed_now_but_needed_later`).
2. **When a verdict has a last date.**  In a conditionally complete linear order with the order topology, a closed `W`
   that contains `t₀` and is bounded above beyond `t₀` has a greatest horizon (`horizons_isGreatest_of_isClosed`); so
   has `warranted H C`, under the same conditions on `t₀` and the bound, when each history's acceptable set is closed
   (`warranted_horizons_isGreatest`).  Closedness cannot be dropped: `W = [0,1)` in `ℝ` (`no_greatest_horizon_Ico`).
3. **Verdicts about an interval.**  With monotone per-date warrant predicates on finite report sets, the minimal report
   sets warranting every date of a finite `I` are the minimal elements of the unions of per-date minimal sets
   (`minimal_interval_iff`).
-/

namespace Cascade.Inquiry.WarrantedDates.Forgetting

open WarrantedDates

variable {Η T : Type*}

/-! ## 1. When a report can be forgotten -/

/-- The pair condition: no retained history satisfying `C` at `t` coexists with a history
admitted only by withdrawing `r` that fails `C` at `t`. -/
def PairSafe (HK HKr : Set Η) (C : Η → T → Prop) (T' : Set T) : Prop :=
  ∀ t ∈ T', ∀ h ∈ HK, ∀ h' ∈ HKr \ HK, C h t → C h' t

theorem not_needed_of_pairSafe {HK HKr : Set Η} {C : Η → T → Prop} {T' : Set T}
    (hP : PairSafe HK HKr C T') {L : Set Η} (hL : (HK ∩ L).Nonempty) {t : T} (ht : t ∈ T') :
    t ∉ needed (HK ∩ L) (HKr ∩ L) C := by
  rintro ⟨hw, hnw⟩
  apply hnw
  intro h' ⟨h'r, h'L⟩
  by_cases h'K : h' ∈ HK
  · exact hw h' ⟨h'K, h'L⟩
  · obtain ⟨h, hK, hLh⟩ := hL
    exact hP t ht h hK h' ⟨h'r, h'K⟩ (hw h ⟨hK, hLh⟩)

theorem never_needed_iff_pairSafe (HK HKr : Set Η) (C : Η → T → Prop) (T' : Set T)
    (𝓛 : Set (Set Η)) (hcons : ∀ L ∈ 𝓛, (HK ∩ L).Nonempty)
    (hpairs : ∀ h ∈ HK, ∀ h' ∈ HKr \ HK, ({h, h'} : Set Η) ∈ 𝓛) :
    (∀ L ∈ 𝓛, ∀ t ∈ T', t ∉ needed (HK ∩ L) (HKr ∩ L) C) ↔ PairSafe HK HKr C T' := by
  constructor
  · intro H t ht h hK h' ⟨h'r, h'K⟩ hC
    by_contra hC'
    apply H _ (hpairs h hK h' ⟨h'r, h'K⟩) t ht
    refine ⟨?_, ?_⟩
    · rintro x ⟨xK, rfl | rfl⟩
      · exact hC
      · exact absurd xK h'K
    · intro hw
      exact hC' (hw h' ⟨h'r, Or.inr rfl⟩)
  · intro hP L hL t ht
    exact not_needed_of_pairSafe hP (hcons L hL) ht

theorem never_needed_consistent_iff (HK HKr : Set Η) (C : Η → T → Prop) (T' : Set T) :
    (∀ L : Set Η, (HK ∩ L).Nonempty → ∀ t ∈ T', t ∉ needed (HK ∩ L) (HKr ∩ L) C) ↔
      ∀ t ∈ T', (∀ h ∈ HK, ¬ C h t) ∨ ∀ h' ∈ HKr \ HK, C h' t := by
  have key := fun t => ObservableForgetting.never_needed_iff_of_injOn (S := HK) (HK := HK) (HKr := HKr)
    Function.injective_id.injOn C t
  exact ⟨fun H t ht => ((key t).1 fun L hL => H L hL t ht).imp_left fun h x hx => (h x hx).2,
    fun H L hL t ht => (key t).2 ((H t ht).imp_left fun h x hx => ⟨hx, h x hx⟩) L hL⟩

theorem never_needed_all_iff (HK HKr : Set Η) (C : Η → T → Prop) (T' : Set T) :
    (∀ L : Set Η, ∀ t ∈ T', t ∉ needed (HK ∩ L) (HKr ∩ L) C) ↔
      ∀ t ∈ T', ∀ h' ∈ HKr \ HK, C h' t :=
  ⟨fun H t ht => (ObservableForgetting.never_needed_arbitrary_iff subset_rfl C t).1 fun L _ => H L t ht,
    fun H L t ht hn => (ObservableForgetting.never_needed_arbitrary_iff subset_rfl C t).2 (H t ht) L
      (Set.nonempty_iff_ne_empty.2 fun e => hn.2 fun h hh => absurd hh (by simp [e])) hn⟩

theorem naive_fails :
    let HK : Set Bool := {true}
    let HKr : Set Bool := Set.univ
    let C : Bool → ℕ → Prop := fun _ _ => False
    (∀ L : Set Bool, (HK ∩ L).Nonempty → ∀ t ∈ (Set.univ : Set ℕ),
        t ∉ needed (HK ∩ L) (HKr ∩ L) C) ∧
      ¬ ∀ t ∈ (Set.univ : Set ℕ), ∀ h' ∈ HKr \ HK, C h' t := by
  intro HK HKr C
  refine ⟨fun L hL t _ ⟨hw, _⟩ => ?_, fun H => H 0 trivial false ⟨trivial, by simp [HK]⟩⟩
  obtain ⟨h, hh⟩ := hL
  exact hw h hh

theorem not_needed_now_but_needed_later :
    let HK : Set ℕ := {0, 1}
    let HKr : Set ℕ := {0, 1, 2}
    let C : ℕ → ℕ → Prop := fun h _ => h = 1
    let L : Set ℕ := {1, 2}
    (0 : ℕ) ∉ needed HK HKr C ∧ (HK ∩ L).Nonempty ∧ (0 : ℕ) ∈ needed (HK ∩ L) (HKr ∩ L) C := by
  intro HK HKr C L
  refine ⟨fun ⟨hw, _⟩ => ?_, ⟨1, by simp [HK, L]⟩, ?_, ?_⟩
  · have := hw 0 (by simp [HK]); simp [C] at this
  · rintro x ⟨hx, hxL⟩
    simp only [HK, L, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hxL
    show x = 1
    omega
  · intro hw
    have := hw 2 (by simp [HKr, L]); simp [C] at this

/-! ## 2. When a verdict has a last date -/

theorem horizons_isGreatest_of_isClosed [ConditionallyCompleteLinearOrder T] [TopologicalSpace T]
    [OrderTopology T] {W : Set T} (hW : IsClosed W) {t₀ : T} (h₀ : t₀ ∈ W)
    (hB : BddAbove (W ∩ Set.Ici t₀)) :
    ∃ s, IsGreatest (horizons W t₀) s := by
  obtain ⟨B, hBd⟩ := hB
  refine exists_isGreatest_horizons_of_closure_subset h₀ ⟨B, fun u hu => ?_⟩
    (closure_minimal Set.ordConnectedComponent_subset hW)
  rcases le_total t₀ u with h | h
  · exact hBd ⟨Set.ordConnectedComponent_subset hu, h⟩
  · exact h.trans (hBd ⟨h₀, le_rfl⟩)

theorem warranted_horizons_isGreatest [ConditionallyCompleteLinearOrder T] [TopologicalSpace T]
    [OrderTopology T] (H : Set Η) (C : Η → T → Prop) (hC : ∀ h ∈ H, IsClosed {t | C h t})
    {t₀ : T} (h₀ : t₀ ∈ warranted H C) (hB : BddAbove (warranted H C ∩ Set.Ici t₀)) :
    ∃ s, IsGreatest (horizons (warranted H C) t₀) s := by
  refine horizons_isGreatest_of_isClosed ?_ h₀ hB
  rw [warranted_eq_biInter]
  exact isClosed_biInter hC

theorem no_greatest_horizon_Ico :
    let C : Unit → ℝ → Prop := fun _ t => t ∈ Set.Ico (0 : ℝ) 1
    warranted Set.univ C = Set.Ico 0 1 ∧ (0 : ℝ) ∈ warranted Set.univ C ∧
      BddAbove (warranted Set.univ C ∩ Set.Ici 0) ∧
      horizons (warranted Set.univ C) 0 = Set.Iio 1 ∧
      ¬ ∃ s, IsGreatest (horizons (warranted Set.univ C) 0) s := by
  intro C
  have hW : warranted Set.univ C = Set.Ico 0 1 := by
    ext t; simp [warranted, C]
  have hH : horizons (warranted Set.univ C) 0 = Set.Iio 1 := by
    rw [hW]; ext u
    simp only [horizons, Set.mem_setOf_eq, Set.mem_Iio]
    constructor
    · intro h
      by_contra hu; push_neg at hu
      by_cases hu0 : (0 : ℝ) ≤ 1
      · exact absurd (h ⟨hu0, hu⟩).2 (lt_irrefl 1)
      · norm_num at hu0
    · intro hu x hx
      exact ⟨hx.1, lt_of_le_of_lt hx.2 hu⟩
  refine ⟨hW, by rw [hW]; norm_num, ⟨1, fun x hx => by rw [hW] at hx; exact hx.1.2.le⟩, hH, ?_⟩
  rintro ⟨s, hsS, hmax⟩
  rw [hH] at hsS hmax
  have hs : s < 1 := hsS
  have := hmax (show (s + 1) / 2 ∈ Set.Iio (1 : ℝ) by simp only [Set.mem_Iio]; linarith)
  linarith

/-! ## 3. Interval verdicts -/

section Interval

variable {ρ : Type*} [DecidableEq ρ]

/-- Report sets assembled by choosing a minimal warranting set for each date of `I`. -/
def unionsOfMinimal (warr : T → Finset ρ → Prop) (I : Finset T) : Set (Finset ρ) :=
  {V | ∃ f : T → Finset ρ, (∀ t ∈ I, Minimal (warr t) (f t)) ∧ V = I.biUnion f}

theorem minimal_interval_iff (warr : T → Finset ρ → Prop) (hmono : ∀ t, Monotone (warr t))
    (I : Finset T) (S : Finset ρ) :
    Minimal (fun S => ∀ t ∈ I, warr t S) S ↔ Minimal (· ∈ unionsOfMinimal warr I) S := by
  -- every union warrants every date of `I`
  have hU : ∀ V ∈ unionsOfMinimal warr I, ∀ t ∈ I, warr t V := by
    rintro V ⟨f, hf, rfl⟩ t ht
    exact hmono t (Finset.subset_biUnion_of_mem f ht) (hf t ht).prop
  -- every set warranting all of `I` contains such a union
  have hC : ∀ S, (∀ t ∈ I, warr t S) → ∃ V ∈ unionsOfMinimal warr I, V ⊆ S := by
    intro S hS
    classical
    have hex : ∀ t, ∃ b, t ∈ I → b ≤ S ∧ Minimal (warr t) b := by
      intro t
      by_cases ht : t ∈ I
      · obtain ⟨b, hb, hm⟩ := exists_minimal_le_of_wellFoundedLT (warr t) S (hS t ht)
        exact ⟨b, fun _ => ⟨hb, hm⟩⟩
      · exact ⟨∅, fun h => absurd h ht⟩
    choose f hf using hex
    refine ⟨I.biUnion f, ⟨f, fun t ht => (hf t ht).2, rfl⟩, ?_⟩
    exact Finset.biUnion_subset.2 fun t ht => (hf t ht).1
  constructor
  · intro hS
    obtain ⟨V, hV, hVS⟩ := hC S hS.prop
    have hVeq : V = S := le_antisymm hVS (hS.2 (hU V hV) hVS)
    refine ⟨hVeq ▸ hV, fun W hW hWS => ?_⟩
    exact hS.2 (hU W hW) hWS
  · intro hS
    refine ⟨hU S hS.prop, fun W hW hWS => ?_⟩
    obtain ⟨V, hV, hVW⟩ := hC W hW
    exact (hS.2 hV (hVW.trans hWS)).trans hVW

end Interval

end Cascade.Inquiry.WarrantedDates.Forgetting
