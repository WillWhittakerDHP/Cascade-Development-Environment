import CascadeMemory.Histories.RunGrouping.Runs

/-!
# Which families of gap sets evidence can leave

A gap can be interrupted only if some time lies strictly inside it; in slots, two observations in adjacent slots leave
none, and in a dense order every gap has one.  Every set of such gaps is the gap set of a history that is on at the
observations, off outside the observed span, and has no unmet run (`exists_gaps_eq`), and every family of such sets is
left by some set of histories (`exists_histories_iff`).  A total of exactly `N` runs, with times free after the last
observation, excludes just the sets with more than `N` met runs (`exists_encard_runs_eq_iff`).  Over the integers, every
family of such sets is what the translates of some one pattern that are on at the observations leave
(`exists_pattern_offsets`); `PatternOffsets` treats patterns with a known number of runs.

A maximum duration, or any condition on runs that passes to smaller sets, leaves `G` possible exactly when it holds of
the span from observation `i` to observation `j` whenever `G` has no gap between them (`exists_short_runs_iff`); in
slots, at most `D` to a run means `t j - t i + 1 ≤ D` for these.  `SeparatingSlots` treats totals in a bounded window,
minimum durations and maximum off-times, and `BoundedRuns` a maximum duration combined with them.
-/

set_option autoImplicit false

namespace Cascade.Histories.RunGrouping

open Set

variable {T : Type*} [LinearOrder T] {n : ℕ} {t : Fin (n + 1) → T}

theorem exists_gaps_eq (ht : StrictMono t) {G : Set (Fin n)}
    (hG : ∀ i ∈ G, (Ioo (t i.castSucc) (t i.succ)).Nonempty) :
    ∃ U ⊆ Icc (t 0) (t (Fin.last n)), (∀ i, t i ∈ U) ∧ gaps U t = G ∧ runs U = met U t := by
  have : Nonempty T := ⟨t 0⟩
  choose! p hp using hG
  have sep : ∀ i ∈ G, ∀ j : Fin n, ∀ y ≤ p i, t j.castSucc ≤ y → p i < t j.succ → i = j := by
    intro i hi j y hy h1 h2
    have a := ht.lt_iff_lt.1 ((h1.trans hy).trans_lt (hp i hi).2)
    have b := ht.lt_iff_lt.1 ((hp i hi).1.trans h2)
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at a b
    exact Fin.ext (by omega)
  let P : Set T := p '' G ∪ (Icc (t 0) (t (Fin.last n)))ᶜ
  have htP : ∀ i, t i ∈ Pᶜ := by
    rintro i (⟨j, hj, e⟩ | h)
    · have a := ht.lt_iff_lt.1 (e ▸ (hp j hj).1)
      have b := ht.lt_iff_lt.1 (e ▸ (hp j hj).2)
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at a b
      omega
    · exact h ⟨ht.monotone (Fin.zero_le i), ht.monotone (Fin.le_last i)⟩
  let U : Set T := {x | ∃ i, uIcc (t i) x ⊆ Pᶜ}
  have hUP : U ⊆ Pᶜ := fun x ⟨i, h⟩ => h right_mem_uIcc
  have hU : ∀ i, t i ∈ U := fun i => ⟨i, by simpa using htP i⟩
  refine ⟨U, fun x hx => not_not.1 fun h => hUP hx (Or.inr h), hU, ?_, Subset.antisymm ?_ ?_⟩
  · ext i
    constructor
    · rintro ⟨x, hx, hxU⟩
      by_contra hi
      refine hxU ⟨i.castSucc, ?_⟩
      rw [uIcc_of_le hx.1.le]
      rintro y hy (⟨j, hj, rfl⟩ | h)
      · exact hi (sep j hj i _ le_rfl hy.1 (hy.2.trans_lt hx.2) ▸ hj)
      · exact h ⟨(ht.monotone (Fin.zero_le _)).trans hy.1,
          (hy.2.trans hx.2.le).trans (ht.monotone (Fin.le_last _))⟩
    · exact fun hi => ⟨p i, hp i hi, fun h => hUP h (Or.inl ⟨i, hi, rfl⟩)⟩
  · rintro _ ⟨x, ⟨i, hi⟩, rfl⟩
    refine ⟨t i, ⟨i, rfl⟩, ordConnectedComponent_eq fun y hy => ⟨i, ?_⟩⟩
    exact (uIcc_subset_uIcc_left hy).trans hi
  · exact image_mono (by rintro _ ⟨i, rfl⟩; exact hU i)

theorem exists_histories_iff (ht : StrictMono t) (𝒢 : Set (Set (Fin n))) :
    (∃ H : Set (Set T), (∀ U ∈ H, ∀ i, t i ∈ U) ∧ (gaps · t) '' H = 𝒢) ↔
      ∀ G ∈ 𝒢, ∀ i ∈ G, (Ioo (t i.castSucc) (t i.succ)).Nonempty := by
  constructor
  · rintro ⟨H, -, rfl⟩ _ ⟨U, -, rfl⟩ i ⟨x, hx, -⟩
    exact ⟨x, hx⟩
  · intro h
    refine ⟨{U | (∀ i, t i ∈ U) ∧ gaps U t ∈ 𝒢}, fun U hU => hU.1, Subset.antisymm ?_ fun G hG => ?_⟩
    · rintro _ ⟨U, hU, rfl⟩; exact hU.2
    · obtain ⟨U, -, hU, rfl, -⟩ := exists_gaps_eq ht (h G hG)
      exact ⟨U, ⟨hU, hG⟩, rfl⟩

theorem exists_short_runs_iff (ht : StrictMono t) {P : Set T → Prop} (hP : ∀ r s, r ⊆ s → P s → P r)
    (G : Set (Fin n)) :
    (∃ U : Set T, (∀ i, t i ∈ U) ∧ gaps U t = G ∧ ∀ r ∈ runs U, P r) ↔
      (∀ i ∈ G, (Ioo (t i.castSucc) (t i.succ)).Nonempty) ∧
        ∀ i j, i ≤ j → (∀ g ∈ G, ¬(i ≤ g.castSucc ∧ g.succ ≤ j)) → P (Icc (t i) (t j)) := by
  constructor
  · rintro ⟨U, hU, rfl, hr⟩
    refine ⟨fun i ⟨x, hx, _⟩ => ⟨x, hx⟩, fun i j hij h => hP _ _ ?_ (hr _ ⟨t i, hU i, rfl⟩)⟩
    rw [← uIcc_of_le (ht.monotone hij)]
    exact fun y hy => (uIcc_subset_uIcc_left hy).trans ((mem_run_iff ht hU hij).2 h)
  rintro ⟨hG, h⟩
  let U : Set T := {x | ∃ i j, (∀ g ∈ G, ¬(i ≤ g.castSucc ∧ g.succ ≤ j)) ∧ x ∈ Icc (t i) (t j)}
  have hU : ∀ i, t i ∈ U := fun i =>
    ⟨i, i, fun g _ hg => (hg.1.trans_lt g.castSucc_lt_succ).not_ge hg.2, le_rfl, le_rfl⟩
  have hg : gaps U t = G := by
    ext i
    constructor
    · rintro ⟨x, hx, hxU⟩
      by_contra hi
      refine hxU ⟨i.castSucc, i.succ, fun g hg h => hi ?_, hx.1.le, hx.2.le⟩
      rwa [← le_antisymm (Fin.succ_le_succ_iff.1 h.2) (Fin.castSucc_le_castSucc_iff.1 h.1)]
    · intro hi
      obtain ⟨x, hx⟩ := hG i hi
      exact ⟨x, hx, fun ⟨a, b, hab, hxab⟩ => hab i hi
        ⟨Fin.le_castSucc_iff.2 (ht.lt_iff_lt.1 (hxab.1.trans_lt hx.2)),
          Fin.castSucc_lt_iff_succ_le.1 (ht.lt_iff_lt.1 (hx.1.trans_le hxab.2))⟩⟩
  refine ⟨U, hU, hg, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  -- A run lies between its first observation and its last.
  have near : ∀ y ∈ U.ordConnectedComponent x, ∃ i j, t i ∈ U.ordConnectedComponent x ∧
      t j ∈ U.ordConnectedComponent x ∧ y ∈ Icc (t i) (t j) := by
    intro y hy
    obtain ⟨i, j, hij, hyi, hyj⟩ := ordConnectedComponent_subset hy
    rw [ordConnectedComponent_eq hy]
    refine ⟨i, j, fun z hz => ⟨i, j, hij, ?_⟩, fun z hz => ⟨i, j, hij, ?_⟩, hyi, hyj⟩
    · rw [uIcc_of_ge hyi] at hz; exact ⟨hz.1, hz.2.trans hyj⟩
    · rw [uIcc_of_le hyj] at hz; exact ⟨hyi.trans hz.1, hz.2⟩
  let S : Set (Fin (n + 1)) := {i | t i ∈ U.ordConnectedComponent x}
  obtain ⟨i₀, -, hi₀, -⟩ := near x (self_mem_ordConnectedComponent.2 hx)
  obtain ⟨i, hi, hil⟩ := S.toFinite.exists_minimal ⟨i₀, hi₀⟩
  obtain ⟨j, hj, hjl⟩ := S.toFinite.exists_maximal ⟨i₀, hi₀⟩
  have lo : ∀ k ∈ S, i ≤ k := fun k hk => (le_total i k).elim id (hil hk)
  have hi' : ∀ k ∈ S, k ≤ j := fun k hk => (le_total k j).elim id (hjl hk)
  refine hP _ (Icc (t i) (t j)) (fun y hy => ?_) (h i j (lo j hj) ?_)
  · obtain ⟨a, b, ha, hb, hab⟩ := near y hy
    exact ⟨(ht.monotone (lo a ha)).trans hab.1, hab.2.trans (ht.monotone (hi' b hb))⟩
  · rw [← hg, ← mem_run_iff ht hU (lo j hj), ← ordConnectedComponent_eq hi]
    exact hj

theorem exists_encard_runs_eq_iff [NoMaxOrder T] (ht : StrictMono t) (G : Set (Fin n)) (N : ℕ) :
    (∃ U : Set T, (∀ i, t i ∈ U) ∧ gaps U t = G ∧ (runs U).encard = N) ↔
      (∀ i ∈ G, (Ioo (t i.castSucc) (t i.succ)).Nonempty) ∧ 1 + G.encard ≤ N := by
  constructor
  · rintro ⟨U, hU, rfl, hN⟩
    exact ⟨fun i ⟨x, hx, _⟩ => ⟨x, hx⟩, by rw [← hN, encard_runs ht hU]; exact le_self_add⟩
  rintro ⟨hG, hN⟩
  -- A further run can be added after any bounded history.
  have add : ∀ m : ℕ, ∃ (U : Set T) (b : T), U ⊆ Iic b ∧ t (Fin.last n) ≤ b ∧ (∀ i, t i ∈ U) ∧ gaps U t = G ∧
      (runs U).encard = 1 + G.encard + m := by
    intro m
    induction m with
    | zero =>
      obtain ⟨U, hs, hU, rfl, hm⟩ := exists_gaps_eq ht hG
      exact ⟨U, _, fun x hx => (hs hx).2, le_rfl, hU, rfl, by simp [hm, encard_met ht hU]⟩
    | succ m ih =>
      obtain ⟨U, b, hb, htb, hU, hg, hr⟩ := ih
      obtain ⟨c, hc⟩ := exists_gt b
      obtain ⟨d, hd⟩ := exists_gt c
      have hcU : c ∉ insert d U := by
        rintro (h | h)
        exacts [hd.ne h, (hb h).not_gt hc]
      have old : ∀ x ∈ U, (insert d U).ordConnectedComponent x = U.ordConnectedComponent x := by
        intro x hx
        ext y
        refine ⟨fun h z hz => (h hz).resolve_left ?_, fun h => h.trans (subset_insert _ _)⟩
        rintro rfl
        refine hcU (h (uIcc_subset_uIcc_left hz ?_))
        exact mem_uIcc.2 (Or.inl ⟨(hb hx).trans hc.le, hd.le⟩)
      refine ⟨insert d U, d, insert_subset (mem_Iic.2 le_rfl) fun x hx => (hb hx).trans (hc.trans hd).le,
        htb.trans (hc.trans hd).le, fun i => Or.inr (hU i), ?_, ?_⟩
      · rw [← hg]
        ext i
        refine exists_congr fun x => and_congr_right fun hx => not_congr (or_iff_right ?_)
        exact ((hx.2.trans_le ((ht.monotone (Fin.le_last _)).trans htb)).trans (hc.trans hd)).ne
      · rw [runs, image_insert_eq, image_congr old, encard_insert_of_notMem, ← runs, hr]
        · push_cast; rw [add_assoc]
        · rintro ⟨x, hx, e⟩
          have : d ∈ U.ordConnectedComponent x := e ▸ self_mem_ordConnectedComponent.2 (mem_insert _ _)
          exact (hb (ordConnectedComponent_subset this)).not_gt (hc.trans hd)
  obtain ⟨m, hm⟩ := exists_add_of_le hN
  have hmt : m ≠ ⊤ := by rintro rfl; simp at hm
  lift m to ℕ using hmt
  obtain ⟨U, -, -, -, hU, hg, hr⟩ := add m
  exact ⟨U, hU, hg, hr.trans hm.symm⟩

theorem exists_pattern_offsets {t : Fin (n + 1) → ℤ} (ht : StrictMono t) {𝒢 : Set (Set (Fin n))}
    (h𝒢 : ∀ G ∈ 𝒢, ∀ i ∈ G, (Ioo (t i.castSucc) (t i.succ)).Nonempty) :
    ∃ P : Set ℤ, {G | ∃ o : ℤ, (∀ i, t i + o ∈ P) ∧ gaps {x | x + o ∈ P} t = G} = 𝒢 := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Set (Fin n))
  choose! U hs hU hg _ using fun G hG => exists_gaps_eq ht (h𝒢 G hG)
  set a := t 0
  set b := t (Fin.last n)
  have hab : a ≤ b := ht.monotone (Fin.zero_le _)
  let D : ℤ := 2 * (b - a) + 1
  -- Windows of the observed span, `D` apart, one for each member of the family.
  have far : ∀ (i j : ℕ), -D < D * (i - j : ℤ) → D * (i - j : ℤ) < D → i = j := by
    intro i j h1 h2
    have hD : 0 < D := by omega
    have h1' : -1 < (i - j : ℤ) := by by_contra h; nlinarith
    have h2' : (i - j : ℤ) < 1 := by by_contra h; nlinarith
    omega
  let P : Set ℤ := {y | ∃ G ∈ 𝒢, y - D * e G ∈ U G}
  have loc : ∀ G ∈ 𝒢, ∀ x ∈ Icc a b, (x + D * e G ∈ P ↔ x ∈ U G) := by
    intro G hG x hx
    refine ⟨fun ⟨G', hG', h⟩ => ?_, fun h => ⟨G, hG, by simpa using h⟩⟩
    have := hs G' hG' h
    have e1 := far (e G) (e G') (by rw [mul_sub]; have := this.1; have := hx.2; omega)
      (by rw [mul_sub]; have := this.2; have := hx.1; omega)
    cases he e1
    simpa using h
  have eqG : ∀ G ∈ 𝒢, gaps {x | x + D * e G ∈ P} t = G := by
    intro G hG
    conv_rhs => rw [← hg G hG]
    ext i
    refine exists_congr fun x => and_congr_right fun hx => not_congr (loc G hG x ?_)
    exact ⟨(ht.monotone (Fin.zero_le _)).trans hx.1.le, hx.2.le.trans (ht.monotone (Fin.le_last _))⟩
  refine ⟨P, Subset.antisymm ?_ fun G hG => ⟨D * e G, fun i => ?_, eqG G hG⟩⟩
  · rintro _ ⟨o, ho, rfl⟩
    obtain ⟨G, hG, h0⟩ := ho 0
    obtain ⟨G', hG', h1⟩ := ho (Fin.last n)
    have h0 := hs G hG h0
    have h1 := hs G' hG' h1
    rw [mem_Icc] at h0 h1
    have e1 := far (e G) (e G') (by rw [mul_sub]; omega) (by rw [mul_sub]; omega)
    cases he e1
    have : o = D * e G := by omega
    subst this
    rwa [eqG G hG]
  · exact (loc G hG _ ⟨ht.monotone (Fin.zero_le _), ht.monotone (Fin.le_last _)⟩).2 (hU G hG i)

end Cascade.Histories.RunGrouping
