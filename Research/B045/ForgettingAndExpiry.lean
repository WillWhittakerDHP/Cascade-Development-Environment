import Research.B045.WarrantedDates

/-!
# Forgetting a report, expiry of a verdict, interval verdicts

Builds on `Research.B045.WarrantedDates` (`warranted`, `horizons`, `needed`).

1. **Forgetting criterion.**  `r` (whose withdrawal enlarges `HK` to `HKr`) is never needed
   at a date `t` after any learning `L` consistent with the retained reports exactly when
   no retained history satisfying `C` at `t` is paired with a history admitted only by
   withdrawing `r` that fails `C` at `t`.  If inconsistent learnings are also allowed, the
   criterion collapses to: every history admitted only by withdrawal satisfies `C` at `t`.
   Not being needed now is strictly weaker.
2. **Expiry adequacy.**  In a conditionally complete linear order with the order topology,
   a closed `W` containing `t₀` and bounded above beyond `t₀` has a greatest horizon; in
   particular so does `warranted H C` when each history's acceptable set is closed.
   Closedness cannot be dropped: `W = [0,1)` in `ℝ`.
3. **Interval verdicts.**  With monotone per-date warrant predicates on finite report sets,
   the minimal report sets warranting every date of a finite `I` are the minimal elements
   of the unions of per-date minimal sets.
-/

namespace Research.B045.ForgettingAndExpiry

open Research.B045.WarrantedDates

variable {Η T : Type*}

/-! ## 1. Forgetting criterion -/

/-- Pointwise unfolding: `r` is not needed at `t` after learning `L` iff some retained history
compatible with `L` fails at `t`, or every history compatible with `L` after withdrawal
satisfies `C` at `t`. -/
theorem not_needed_iff (HK HKr L : Set Η) (C : Η → T → Prop) (t : T) :
    t ∉ needed (HK ∩ L) (HKr ∩ L) C ↔ (∃ h ∈ HK ∩ L, ¬ C h t) ∨ ∀ h ∈ HKr ∩ L, C h t := by
  simp only [needed, Set.mem_sdiff, warranted, Set.mem_ofPred_eq, not_and, not_not]
  constructor
  · intro H
    by_cases h1 : ∀ h ∈ HK ∩ L, C h t
    · exact Or.inr (H h1)
    · push_neg at h1; exact Or.inl h1
  · rintro (⟨h, hh, hC⟩ | H) hw
    · exact absurd (hw h hh) hC
    · exact H

/-- **General criterion, any family of learnings.** -/
theorem never_needed_iff (HK HKr : Set Η) (C : Η → T → Prop) (T' : Set T) (𝓛 : Set (Set Η)) :
    (∀ L ∈ 𝓛, ∀ t ∈ T', t ∉ needed (HK ∩ L) (HKr ∩ L) C) ↔
      ∀ L ∈ 𝓛, ∀ t ∈ T', (∃ h ∈ HK ∩ L, ¬ C h t) ∨ ∀ h ∈ HKr ∩ L, C h t := by
  simp only [not_needed_iff]

/-- The pair condition: no retained history satisfying `C` at `t` coexists with a history
admitted only by withdrawing `r` that fails `C` at `t`. -/
def PairSafe (HK HKr : Set Η) (C : Η → T → Prop) (T' : Set T) : Prop :=
  ∀ t ∈ T', ∀ h ∈ HK, ∀ h' ∈ HKr \ HK, C h t → C h' t

/-- The pair condition suffices for every learning consistent with the retained reports. -/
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

/-- **Forgetting criterion, consistent learnings.**  For any family `𝓛` of learnings, each
consistent with the retained reports and containing every two-element learning
`{h, h'}` with `h ∈ HK`, `h' ∈ HKr \ HK`: `r` is never needed on `T'` after any `L ∈ 𝓛`
iff the pair condition holds.  (In particular for `𝓛 = {L | (HK ∩ L).Nonempty}`.) -/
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

/-- The consistent-learning criterion with `𝓛` all consistent learnings. -/
theorem never_needed_consistent_iff (HK HKr : Set Η) (C : Η → T → Prop) (T' : Set T) :
    (∀ L : Set Η, (HK ∩ L).Nonempty → ∀ t ∈ T', t ∉ needed (HK ∩ L) (HKr ∩ L) C) ↔
      ∀ t ∈ T', (∀ h ∈ HK, ¬ C h t) ∨ ∀ h' ∈ HKr \ HK, C h' t := by
  have := never_needed_iff_pairSafe HK HKr C T' {L | (HK ∩ L).Nonempty}
    (fun L hL => hL) (fun h hK h' _ => ⟨h, hK, Or.inl rfl⟩)
  simp only [Set.mem_setOf_eq] at this
  rw [this]
  constructor
  · intro hP t ht
    by_cases hex : ∃ h ∈ HK, C h t
    · obtain ⟨h, hK, hC⟩ := hex
      exact Or.inr fun h' hh' => hP t ht h hK h' hh' hC
    · push_neg at hex; exact Or.inl hex
  · intro H t ht h hK h' hh' hC
    rcases H t ht with H | H
    · exact absurd hC (H h hK)
    · exact H h' hh'

/-- **Forgetting criterion, all learnings (including ones inconsistent with the retained
reports).**  Then `r` is never needed on `T'` iff every history admitted only by withdrawing
`r` satisfies `C` throughout `T'`.  The witness learning is the singleton `{h'}`. -/
theorem never_needed_all_iff (HK HKr : Set Η) (C : Η → T → Prop) (T' : Set T) :
    (∀ L : Set Η, ∀ t ∈ T', t ∉ needed (HK ∩ L) (HKr ∩ L) C) ↔
      ∀ t ∈ T', ∀ h' ∈ HKr \ HK, C h' t := by
  constructor
  · intro H t ht h' ⟨h'r, h'K⟩
    by_contra hC
    apply H {h'} t ht
    refine ⟨?_, ?_⟩
    · rintro x ⟨xK, rfl⟩; exact absurd xK h'K
    · intro hw; exact hC (hw h' ⟨h'r, rfl⟩)
  · intro H L t ht ⟨hw, hnw⟩
    apply hnw
    intro h' ⟨h'r, h'L⟩
    by_cases h'K : h' ∈ HK
    · exact hw h' ⟨h'K, h'L⟩
    · exact H t ht h' ⟨h'r, h'K⟩

/-- **The naive form fails for consistent learnings.**  `HK = {true}`, `HKr = univ`,
`C` never holds: `r` is never needed after any consistent learning, yet the history
`false`, admitted only by withdrawal, fails `C`. -/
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

/-- **Not needed now does not make a report safe to forget.**  `HK = {0, 1}` where history `0`
fails at date `0` and history `1` satisfies it; history `2` is admitted only by withdrawing `r`
and fails.  Now `0` is not warranted, so `r` is not needed; after learning `L = {1, 2}`
(consistent with `HK`) the date is warranted and `r` is needed for it. -/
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

/-! ## 2. Expiry adequacy -/

/-- **A closed warranted set has a greatest horizon.**  `T` a conditionally complete linear
order with the order topology, `W` closed, `t₀ ∈ W`, and `W ∩ [t₀, ∞)` bounded above. -/
theorem horizons_isGreatest_of_isClosed [ConditionallyCompleteLinearOrder T] [TopologicalSpace T]
    [OrderTopology T] {W : Set T} (hW : IsClosed W) {t₀ : T} (h₀ : t₀ ∈ W)
    (hB : BddAbove (W ∩ Set.Ici t₀)) :
    ∃ s, IsGreatest (horizons W t₀) s := by
  set S := horizons W t₀ with hSdef
  have h0S : t₀ ∈ S := by
    intro x hx
    rw [le_antisymm hx.2 hx.1]; exact h₀
  obtain ⟨B, hBd⟩ := hB
  have hSB : BddAbove S := by
    refine ⟨B, fun u hu => ?_⟩
    rcases le_total t₀ u with h | h
    · exact hBd ⟨hu ⟨h, le_rfl⟩, h⟩
    · exact h.trans (hBd ⟨h₀, le_rfl⟩)
  have hne : S.Nonempty := ⟨t₀, h0S⟩
  refine ⟨sSup S, ?_, fun u hu => le_csSup hSB hu⟩
  have ht₀s : t₀ ≤ sSup S := le_csSup hSB h0S
  have hlt : ∀ x, t₀ ≤ x → x < sSup S → x ∈ W := by
    intro x hx hxs
    obtain ⟨u, huS, hxu⟩ := exists_lt_of_lt_csSup hne hxs
    exact huS ⟨hx, hxu.le⟩
  have hsW : sSup S ∈ W := by
    refine IsClosed.mem_of_ge_of_forall_exists_gt (hW.inter isClosed_Icc) h₀ ht₀s ?_
    rintro x ⟨_, hx₀, hxs⟩
    obtain ⟨u, huS, hxu⟩ := exists_lt_of_lt_csSup hne hxs
    exact ⟨u, huS ⟨hx₀.trans hxu.le, le_rfl⟩, hxu, le_csSup hSB huS⟩
  intro x hx
  rcases hx.2.lt_or_eq with h | h
  · exact hlt x hx.1 h
  · rw [h]; exact hsW

/-- **Expiry adequacy for warranted dates.**  If each history's acceptable dates are closed,
the start date is warranted and the warranted dates beyond it are bounded above, the
horizons from `t₀` have a greatest element. -/
theorem warranted_horizons_isGreatest [ConditionallyCompleteLinearOrder T] [TopologicalSpace T]
    [OrderTopology T] (H : Set Η) (C : Η → T → Prop) (hC : ∀ h ∈ H, IsClosed {t | C h t})
    {t₀ : T} (h₀ : t₀ ∈ warranted H C) (hB : BddAbove (warranted H C ∩ Set.Ici t₀)) :
    ∃ s, IsGreatest (horizons (warranted H C) t₀) s := by
  refine horizons_isGreatest_of_isClosed ?_ h₀ hB
  rw [warranted_eq_biInter]
  exact isClosed_biInter hC

/-- **Closedness cannot be dropped.**  One history with acceptable dates `[0,1)` in `ℝ`:
the start `0` is warranted, the warranted set is bounded, the horizons from `0` are
`(-∞, 1)`, and there is no greatest horizon. -/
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

/-- **Interval verdicts.**  If each date's warrant predicate on report sets is monotone, the
minimal report sets warranting every date of `I` are exactly the minimal elements among
unions of per-date minimal sets. -/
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

/-- Small check: two reports `a = 0`, `b = 1`; date `0` needs `a`, date `1` needs `a` or `b`.
The minimal set warranting both dates is `{0}`, though `{0, 1}` is also a union of
per-date minimal sets. -/
example :
    let warr : ℕ → Finset ℕ → Prop := fun t S => if t = 0 then 0 ∈ S else (0 ∈ S ∨ 1 ∈ S)
    Minimal (fun S => ∀ t ∈ ({0, 1} : Finset ℕ), warr t S) {0} ∧
      ({0, 1} : Finset ℕ) ∈ unionsOfMinimal warr {0, 1} ∧
      ¬ Minimal (fun S => ∀ t ∈ ({0, 1} : Finset ℕ), warr t S) {0, 1} := by
  intro warr
  refine ⟨⟨?_, fun W hW hWS => ?_⟩, ?_, fun h => ?_⟩
  · intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp [warr]
  · have := hW 0 (by simp); simp [warr] at this
    simpa using this
  · refine ⟨fun t => if t = 0 then {0} else {1}, ?_, by decide⟩
    intro t ht
    simp at ht
    rcases ht with rfl | rfl
    · refine ⟨by simp [warr], fun W hW _ => ?_⟩; simp [warr] at hW; simpa using hW
    · refine ⟨by simp [warr], fun W hW hWS => ?_⟩
      simp at hWS
      rcases hWS with rfl | rfl <;> simp [warr] at hW ⊢
  · have := h.2 (y := {0}) (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp [warr])
      (by decide)
    exact absurd (this (by simp : (1 : ℕ) ∈ ({0, 1} : Finset ℕ))) (by decide)

end Interval

end Research.B045.ForgettingAndExpiry
