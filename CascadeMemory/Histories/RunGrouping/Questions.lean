import CascadeMemory.Histories.RunGrouping.Runs

/-!
# What gap sets encode, and how they change with a new observation

The groupings a gap set encodes are the reflexive relations `R` on the observations for which `R i j`, `i ≤ j`, holds
exactly when `R i m` and `R m j` do, for every `m` between (`exists_gapSet_iff`).  Assignments of observations to calls
need not be of this kind: no gap set encodes the partition `{0, 2}, {1}` or the overlapping `{0, 1}, {1, 2}`
(`calls_not_encoded`).  The two co-membership tables of a family give the answer to every pairwise question
(`pair_field_eq`).  `inspectorFamily` holds exactly the gap sets left by the observations at 4, 7 and 10 and the
statement that the first and last are in different runs (`inspectorFamily_exact`).  A new observation splits an
interrupted gap into halves of which at least one is interrupted (`interrupted_split`), so the runs met never become
fewer (`encard_gaps_mono`), but which half is not determined by the old gap sets (`refined_gapSet_not_determined`).
-/

set_option autoImplicit false

namespace Cascade.Histories.RunGrouping

open Set

theorem sameRun_iff {G : Finset ℕ} {i j : ℕ} : sameRun G i j = true ↔ ∀ g, i ≤ g → g < j → g ∉ G := by
  simp [sameRun]

theorem exists_gapSet_iff (k : ℕ) (R : ℕ → ℕ → Prop) :
    (∃ G : Finset ℕ, ∀ i j, i ≤ j → j < k → (sameRun G i j = true ↔ R i j)) ↔
      (∀ i < k, R i i) ∧ ∀ i m j, i ≤ m → m ≤ j → j < k → (R i j ↔ R i m ∧ R m j) := by
  classical
  constructor
  · rintro ⟨G, h⟩
    refine ⟨fun i hi => (h i i le_rfl hi).1 (sameRun_iff.2 fun g _ _ => by omega), fun i m j him hmj hj => ?_⟩
    rw [← h i j (him.trans hmj) hj, ← h i m him (by omega), ← h m j hmj hj]
    simp only [sameRun_iff]
    refine ⟨fun H => ⟨fun g _ _ => H g (by omega) (by omega), fun g _ _ => H g (by omega) (by omega)⟩,
      fun H g h1 h2 => ?_⟩
    rcases lt_or_ge g m with h | h
    exacts [H.1 g h1 h, H.2 g h h2]
  · rintro ⟨h0, h⟩
    refine ⟨{g ∈ Finset.range k | ¬R g (g + 1)}, fun i j hij => ?_⟩
    induction j, hij using Nat.le_induction with
    | base => exact fun hj => iff_of_true (sameRun_iff.2 fun g _ _ => by omega) (h0 i hj)
    | succ j hij ih =>
      intro hj
      rw [h i j (j + 1) hij j.le_succ hj, ← ih (by omega)]
      simp only [sameRun_iff, Finset.mem_filter, Finset.mem_range, not_and, not_not]
      refine ⟨fun H => ⟨fun g h1 h2 => H g h1 (by omega), H j hij j.lt_succ_self (by omega)⟩,
        fun H g h1 h2 hg => ?_⟩
      obtain h | rfl : g < j ∨ g = j := by omega
      exacts [H.1 g h1 h hg, H.2]

theorem calls_not_encoded :
    ∀ calls ∈ ([![{0, 2}, {1}], ![{0, 1}, {1, 2}]] : List (Fin 2 → Finset ℕ)),
      ¬∃ G : Finset ℕ, ∀ i j, i ≤ j → j < 3 → (sameRun G i j = true ↔ ∃ c, i ∈ calls c ∧ j ∈ calls c) := by
  intro calls hc h
  have := ((exists_gapSet_iff 3 _).1 h).2 0 1 2 (by omega) (by omega) (by omega)
  revert this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> decide

theorem pair_field_eq {𝒜 ℬ : Finset (Finset ℕ)} {i j : ℕ} (hp : possiblySame 𝒜 i j = possiblySame ℬ i j)
    (hn : necessarilySame 𝒜 i j = necessarilySame ℬ i j) :
    Answer.Field (𝒜 : Set (Finset ℕ)) (sameRun · i j) = Answer.Field (ℬ : Set (Finset ℕ)) (sameRun · i j) := by
  simp only [possiblySame, necessarilySame, decide_eq_decide] at hp hn
  have hn := not_congr hn
  push Not at hn
  simp only [ne_eq, Bool.not_eq_true] at hn
  ext b
  cases b <;> simpa [Answer.Field.mem_iff] using by assumption

theorem inspectorFamily_exact (G : Finset ℕ) :
    G ∈ inspectorFamily ↔ ∃ h : History, consistent h = true ∧
      10 ∉ {x | h x = true}.ordConnectedComponent 4 ∧ gapSet h obs = G := by
  constructor
  · intro hG
    obtain ⟨h1, h2⟩ := witness_realizes G hG
    refine ⟨witness G, h1, fun h => ?_, h2⟩
    have h5 : witness G 5 = true := h (by simp)
    have h8 : witness G 8 = true := h (by simp)
    simp [witness] at h5 h8
    simp [inspectorFamily, h5, h8] at hG
  · rintro ⟨h, hc, hs, rfl⟩
    simp only [consistent, obs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hc
    obtain ⟨x, hx, hh⟩ := not_subset.1 hs
    rw [mem_uIcc] at hx
    have hne : x ≠ 4 ∧ x ≠ 7 ∧ x ≠ 10 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [hc] at hh
    simp only [mem_ofPred_eq, Bool.not_eq_true] at hh
    simp only [inspectorFamily, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    obtain h | h : (5 ≤ x ∧ x < 7) ∨ (8 ≤ x ∧ x < 10) := by omega
    · exact Or.inl (Finset.mem_filter.2 ⟨by decide, List.any_eq_true.2 ⟨x, List.mem_range'_1.2 h, by simp [hh]⟩⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨by decide, List.any_eq_true.2 ⟨x, List.mem_range'_1.2 h, by simp [hh]⟩⟩)

variable {T : Type*} [LinearOrder T] {U : Set T}

theorem interrupted_split {a s b : T} (hs : s ∈ U) (h1 : a < s) (h2 : s < b) :
    (∃ x ∈ Ioo a b, x ∉ U) ↔ (∃ x ∈ Ioo a s, x ∉ U) ∨ ∃ x ∈ Ioo s b, x ∉ U := by
  constructor
  · rintro ⟨x, hx, hxU⟩
    rcases lt_trichotomy x s with h | rfl | h
    exacts [Or.inl ⟨x, ⟨hx.1, h⟩, hxU⟩, absurd hs hxU, Or.inr ⟨x, ⟨h, hx.2⟩, hxU⟩]
  · rintro (⟨x, hx, hxU⟩ | ⟨x, hx, hxU⟩)
    exacts [⟨x, ⟨hx.1, hx.2.trans h2⟩, hxU⟩, ⟨x, ⟨h1.trans hx.1, hx.2⟩, hxU⟩]

theorem encard_gaps_mono {m n : ℕ} {t : Fin (n + 1) → T} {s : Fin (m + 1) → T} (ht : StrictMono t)
    (hs : StrictMono s) (hts : range t ⊆ range s) (hU : ∀ i, s i ∈ U) :
    (gaps U t).encard ≤ (gaps U s).encard := by
  have hU' : ∀ i, t i ∈ U := fun i => by obtain ⟨j, h⟩ := hts ⟨i, rfl⟩; exact h ▸ hU j
  have h : (met U t).encard ≤ (met U s).encard := encard_le_encard (image_mono hts)
  rw [encard_met ht hU', encard_met hs hU] at h
  exact (ENat.add_le_add_iff_left (by simp)).1 h

theorem refined_gapSet_not_determined : ∃ h₁ h₂ : History,
    [1, 3, 5].all h₁ = true ∧ [1, 3, 5].all h₂ = true ∧ gapSet h₁ [1, 5] = {0} ∧ gapSet h₂ [1, 5] = {0} ∧
      gapSet h₁ [1, 3, 5] = {0} ∧ gapSet h₂ [1, 3, 5] = {1} :=
  ⟨fun t => decide (t ∈ [1, 3, 4, 5]), fun t => decide (t ∈ [1, 2, 3, 5]), by decide⟩

end Cascade.Histories.RunGrouping
