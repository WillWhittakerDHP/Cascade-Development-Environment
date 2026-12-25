import CascadeMemory.Histories.RunGrouping.Runs

/-!
# Gap sets left by a window, a total, a minimum duration and a maximum off-time

Time is slots, and histories are on only within an interval `I` of them.  Suppose every run lasts at least `m ≥ 1`
slots, every off stretch within `I` at most `M` (`M ≥ 1`, or `⊤` for no limit), and the runs number `N`.  Then `G` is a
possible gap set exactly when `I` has at least `m` slots and `N - 1` separating slots can be chosen, more than `m`
apart, with `m` slots of `I` on each side of each, none at an observation, and lying in just the gaps of `G`
(`exists_separating_iff`).  This does not depend on `M`: runs can be lengthened until only single off slots separate
them.  A maximum duration is treated alone in `exists_short_runs_iff`, and together with a window, a total and a minimum
duration in `BoundedRuns`.

Two cases have closed forms.  In a window `A..B` without a minimum duration, the possible totals for `G` run from
`1 + |G|` up to that plus the most unmet runs that the interrupted gaps and the two ends can hold
(`exists_runs_window_iff`).  With free time on both sides, runs of at least `m` slots are possible exactly when, for
`g ≤ g'` in `G`, the span from gap `g` through gap `g'` has room for the runs forced between them
(`exists_long_runs_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.RunGrouping

open Set

variable {n : ℕ} {t : Fin (n + 1) → ℤ}

theorem run_lt_or_gt {T : Type*} [LinearOrder T] {U : Set T} {x y z : T} (hx : x ∉ U)
    (hz : z ∈ U.ordConnectedComponent y) (h : y < x) : z < x := by
  by_contra hh
  exact hx (hz (mem_uIcc.2 (Or.inl ⟨h.le, not_lt.1 hh⟩)))

theorem exists_separating_iff {I : Set ℤ} (hI : I.OrdConnected) (htI : ∀ i, t i ∈ I) {m : ℕ}
    (hm : 1 ≤ m) {M : ℕ∞} (hM : 1 ≤ M) (G : Set (Fin n)) (N : ℕ) :
    (∃ U ⊆ I, (∀ i, t i ∈ U) ∧ gaps U t = G ∧ (runs U).encard = N ∧ (∀ r ∈ runs U, (m : ℕ∞) ≤ r.encard) ∧
        ∀ a b, Icc a b ⊆ I \ U → (Icc a b).encard ≤ M) ↔
      (m : ℕ∞) ≤ I.encard ∧ ∃ P : Finset ℤ, P.card + 1 = N ∧ (∀ p ∈ P, ∀ q ∈ P, p < q → p + m < q) ∧
        (∀ p ∈ P, p - m ∈ I ∧ p + m ∈ I) ∧ (∀ i, t i ∉ P) ∧
        {i | ∃ p ∈ P, p ∈ Ioo (t i.castSucc) (t i.succ)} = G := by
  constructor
  · rintro ⟨U, hUI, hU, rfl, hN, hd, -⟩
    refine ⟨(hd _ ⟨t 0, hU 0, rfl⟩).trans (encard_le_encard (ordConnectedComponent_subset.trans hUI)), ?_⟩
    -- One time from each run, in order; the off times between them separate the runs.
    have hfin : (runs U).Finite := finite_of_encard_eq_coe hN
    choose! c hc using fun r (hr : r ∈ runs U) => hr
    have hinj : InjOn c (runs U) := fun r hr s hs e => by rw [← (hc r hr).2, ← (hc s hs).2, e]
    let S : Finset ℤ := (hfin.image c).toFinset
    have hSc : S.card = N := by
      have h1 : (S : Set ℤ).encard = N := by rw [Finite.coe_toFinset, hinj.encard_image, hN]
      rw [encard_coe_eq_coe_finsetCard] at h1
      exact_mod_cast h1
    have hN0 : N ≠ 0 := by
      rintro rfl
      have := encard_eq_zero.1 (by simpa using hN)
      have h : U.ordConnectedComponent (t 0) ∈ runs U := ⟨t 0, hU 0, rfl⟩
      rw [this] at h
      exact h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
    let s : Fin (k + 1) → ℤ := S.orderEmbOfFin hSc
    have hs : StrictMono s := (S.orderEmbOfFin hSc).strictMono
    have hsr : range s = c '' runs U := by simp [s, S]
    have hsU : ∀ j, s j ∈ U := fun j => by
      obtain ⟨r, hr, e⟩ : s j ∈ c '' runs U := hsr ▸ mem_range_self j
      exact e ▸ (hc r hr).1
    have hrep : ∀ x ∈ U, ∃ j, x ∈ U.ordConnectedComponent (s j) := fun x hx => by
      have hr : U.ordConnectedComponent x ∈ runs U := ⟨x, hx, rfl⟩
      obtain ⟨j, hj⟩ : c (U.ordConnectedComponent x) ∈ range s := hsr ▸ mem_image_of_mem c hr
      exact ⟨j, by rw [hj, (hc _ hr).2]; exact self_mem_ordConnectedComponent.2 hx⟩
    have hg : gaps U s = univ := by
      have hms : met U s = runs U := by
        refine Subset.antisymm (image_mono (by rintro _ ⟨j, rfl⟩; exact hsU j)) ?_
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨j, hj⟩ := hrep x hx
        exact ⟨s j, ⟨j, rfl⟩, ordConnectedComponent_eq hj⟩
      have h1 := encard_met hs hsU
      rw [hms, hN, ← (toFinite (gaps U s)).cast_ncard_eq] at h1
      have h1 : k + 1 = 1 + (gaps U s).ncard := by exact_mod_cast h1
      refine eq_of_subset_of_ncard_le (subset_univ _) ?_
      rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
    choose p hp hpU using fun j => (hg ▸ mem_univ j : j ∈ gaps U s)
    have hlt : ∀ i j, i < j → s i.succ < p j := fun i j h =>
      (hs.monotone (Fin.succ_le_castSucc_iff.2 h)).trans_lt (hp j).1
    have hpm : StrictMono p := fun i j h => (hp i).2.trans (hlt i j h)
    -- A run on one side of an off time has a slot at least `m` away.
    have long : ∀ x ∈ U, ∀ y, (∀ z ∈ U.ordConnectedComponent x, y < z) →
        ∃ z ∈ U.ordConnectedComponent x, y + m ≤ z := fun x hx y hy => by
      by_contra h
      push Not at h
      have h1 := (hd _ ⟨x, hx, rfl⟩).trans
        (encard_le_encard (t := (Finset.Ioo y (y + m) : Set ℤ)) fun z hz => by simpa using ⟨hy z hz, h z hz⟩)
      rw [encard_coe_eq_coe_finsetCard, Int.card_Ioo] at h1
      have := ENat.natCast_le_natCast.1 h1
      omega
    have long' : ∀ x ∈ U, ∀ y, (∀ z ∈ U.ordConnectedComponent x, z < y) →
        ∃ z ∈ U.ordConnectedComponent x, z ≤ y - m := fun x hx y hy => by
      by_contra h
      push Not at h
      have h1 := (hd _ ⟨x, hx, rfl⟩).trans
        (encard_le_encard (t := (Finset.Ioo (y - m) y : Set ℤ)) fun z hz => by simpa using ⟨h z hz, hy z hz⟩)
      rw [encard_coe_eq_coe_finsetCard, Int.card_Ioo] at h1
      have := ENat.natCast_le_natCast.1 h1
      omega
    have above : ∀ j, ∀ x, p j < x → ∀ z ∈ U.ordConnectedComponent x, p j < z := fun j x h z hz => by
      by_contra hh
      exact hpU j (hz (mem_uIcc.2 (Or.inr ⟨not_lt.1 hh, h.le⟩)))
    have below : ∀ j, ∀ x, x < p j → ∀ z ∈ U.ordConnectedComponent x, z < p j := fun j x h z hz =>
      run_lt_or_gt (hpU j) hz h
    have sub : ∀ x, U.ordConnectedComponent x ⊆ I := fun x => ordConnectedComponent_subset.trans hUI
    refine ⟨Finset.univ.image p, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hpm.injective]; simp
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
      obtain ⟨z, hz, h1⟩ := long _ (hsU i.succ) _ (above i _ (hp i).2)
      exact h1.trans_lt (below j _ (hlt i j (hpm.lt_iff_lt.1 h)) z hz)
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ ⟨j, rfl⟩
      obtain ⟨z, hz, h1⟩ := long _ (hsU j.succ) _ (above j _ (hp j).2)
      obtain ⟨w, hw, h2⟩ := long' _ (hsU j.castSucc) _ (below j _ (hp j).1)
      have hzI := sub _ hz
      have hwI := sub _ hw
      constructor <;> refine hI.out hwI hzI ⟨?_, ?_⟩ <;> omega
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro i ⟨j, h⟩
      exact hpU j (h ▸ hU i)
    · ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_ofPred_eq, exists_exists_eq_and]
      refine ⟨fun ⟨j, hj⟩ => ⟨_, hj, hpU j⟩, fun hi => ?_⟩
      obtain ⟨a, ha⟩ := hrep _ (hU i.castSucc)
      obtain ⟨b, hb⟩ := hrep _ (hU i.succ)
      obtain ⟨x, hx, hxU⟩ := hi
      have hax : s a < x := by
        by_contra h
        have := ordConnectedComponent_eq ha
        exact hxU ((this ▸ self_mem_ordConnectedComponent.2 (hsU a) : s a ∈ U.ordConnectedComponent (t i.castSucc))
          (mem_uIcc.2 (Or.inl ⟨hx.1.le, not_lt.1 h⟩)))
      have hbx : x < s b := by
        by_contra h
        exact hxU (hb (mem_uIcc.2 (Or.inl ⟨not_lt.1 h, hx.2.le⟩)))
      have hab : a < b := hs.lt_iff_lt.1 (hax.trans hbx)
      have hak : (a : ℕ) < k := by have := b.2; rw [Fin.lt_def] at hab; omega
      refine ⟨⟨a, hak⟩, below _ _ (hp ⟨a, hak⟩).1 _ ha, ?_⟩
      refine above _ _ ((hp ⟨a, hak⟩).2.trans_le (hs.monotone ?_)) _ hb
      rw [Fin.le_def]; rw [Fin.lt_def] at hab; simpa using hab
  · rintro ⟨hmI, P, rfl, hsp, hPI, htP, rfl⟩
    let U : Set ℤ := I \ P
    have hU : ∀ i, t i ∈ U := fun i => ⟨htI i, htP i⟩
    have up : ∀ p ∈ P, Ioc p (p + m) ⊆ U := fun p hp x hx => by
      refine ⟨hI.out (hPI p hp).1 (hPI p hp).2 ⟨by have := hx.1; omega, hx.2⟩, fun h => ?_⟩
      exact (hsp p hp x h hx.1).not_ge hx.2
    have dn : ∀ p ∈ P, Ico (p - m) p ⊆ U := fun p hp x hx => by
      refine ⟨hI.out (hPI p hp).1 (hPI p hp).2 ⟨hx.1, by have := hx.2; omega⟩, fun h => ?_⟩
      have := hsp x h p hp hx.2
      have := hx.1
      omega
    have len : ∀ a : ℤ, (Ioc a (a + m)).encard = m := fun a => by
      rw [← Finset.coe_Ioc, encard_coe_eq_coe_finsetCard]; simp
    have len' : ∀ a : ℤ, (Ico (a - m) a).encard = m := fun a => by
      rw [← Finset.coe_Ico, encard_coe_eq_coe_finsetCard]; simp
    have cc : ∀ J : Set ℤ, J.OrdConnected → J ⊆ U → ∀ x ∈ J, J ⊆ U.ordConnectedComponent x :=
      fun J hJ hJU x hx y hy => (hJ.uIcc_subset hx hy).trans hJU
    -- Every on time shares a run with the slot after the last separating slot before it, if there is one.
    have near : ∀ x ∈ U, (∀ p ∈ P, x < p) ∨ ∃ p ∈ P, p + 1 ∈ U.ordConnectedComponent x := fun x hx => by
      by_cases h : (P.filter (· < x)).Nonempty
      · right
        obtain ⟨p, hp, hmax⟩ := (P.filter (· < x)).exists_max_image id h
        obtain ⟨hpP, hpx⟩ := Finset.mem_filter.1 hp
        refine ⟨p, hpP, cc (Icc (p + 1) x) ordConnected_Icc (fun y hy => ⟨?_, fun hyP => ?_⟩) x
          ⟨by omega, le_rfl⟩ ⟨le_rfl, by omega⟩⟩
        · exact hI.out (up p hpP ⟨lt_add_one p, by omega⟩).1 hx.1 hy
        · have hyx : y < x := hy.2.lt_of_ne fun e => hx.2 (e ▸ hyP)
          have := hmax y (Finset.mem_filter.2 ⟨hyP, hyx⟩)
          have := hy.1
          simp only [id] at *; omega
      · left
        intro p hp
        have h1 : ¬p < x := fun hh => h ⟨p, Finset.mem_filter.2 ⟨hp, hh⟩⟩
        exact (not_lt.1 h1).lt_of_ne fun e => hx.2 (e ▸ hp)
    have first : ∃ x₀ ∈ U, (∀ p ∈ P, x₀ < p) := by
      by_cases h : P.Nonempty
      · refine ⟨P.min' h - 1, dn _ (P.min'_mem h) ⟨by omega, by omega⟩, fun p hp => ?_⟩
        have := P.min'_le p hp; omega
      · exact ⟨t 0, hU 0, fun p hp => (h ⟨p, hp⟩).elim⟩
    obtain ⟨x₀, hx₀, hx₀P⟩ := first
    have low : ∀ x ∈ U, (∀ p ∈ P, x < p) → U.ordConnectedComponent x = U.ordConnectedComponent x₀ :=
      fun x hx h => (ordConnectedComponent_eq (cc (uIcc x₀ x) ordConnected_uIcc (fun y hy =>
        ⟨hI.uIcc_subset hx₀.1 hx.1 hy, fun hyP => by
          have h1 := h y hyP; have h2 := hx₀P y hyP; rw [mem_uIcc] at hy; omega⟩) x₀ left_mem_uIcc right_mem_uIcc)).symm
    have hsucc : ∀ p ∈ P, p + 1 ∈ U := fun p hp => up p hp ⟨lt_add_one p, by omega⟩
    have hruns : runs U = insert (U.ordConnectedComponent x₀) ((fun p => U.ordConnectedComponent (p + 1)) '' P) := by
      ext r
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases near x hx with h | ⟨p, hp, h⟩
        exacts [Or.inl (low x hx h), Or.inr ⟨p, hp, (ordConnectedComponent_eq h).symm⟩]
      · rintro (rfl | ⟨p, hp, rfl⟩)
        exacts [⟨x₀, hx₀, rfl⟩, ⟨p + 1, hsucc p hp, rfl⟩]
    have sepr : ∀ p ∈ P, ∀ x < p, U.ordConnectedComponent x ≠ U.ordConnectedComponent (p + 1) := fun p hp x hx e => by
      have := run_lt_or_gt (U := U) (fun h => h.2 hp)
        (e ▸ self_mem_ordConnectedComponent.2 (hsucc p hp) : p + 1 ∈ U.ordConnectedComponent x) hx
      omega
    refine ⟨U, diff_subset, hU, ?_, ?_, ?_, ?_⟩
    · ext i
      constructor
      · rintro ⟨x, hx, hxU⟩
        exact ⟨x, by_contra fun h => hxU ⟨hI.out (htI _) (htI _) ⟨hx.1.le, hx.2.le⟩, h⟩, hx⟩
      · rintro ⟨x, hxP, hx⟩
        exact ⟨x, hx, fun h => h.2 hxP⟩
    · rw [hruns, encard_insert_of_notMem, InjOn.encard_image, encard_coe_eq_coe_finsetCard]
      · push_cast; rfl
      · intro p hp q hq e
        rcases lt_trichotomy p q with h | h | h
        · exact absurd e (sepr q hq _ (by have := hsp p hp q hq h; omega))
        · exact h
        · exact absurd e.symm (sepr p hp _ (by have := hsp q hq p hp h; omega))
      · rintro ⟨p, hp, e⟩
        exact sepr p hp x₀ (hx₀P p hp) e.symm
    · rw [hruns]
      rintro r (rfl | ⟨p, hp, rfl⟩)
      · by_cases h : P.Nonempty
        · have hp := P.min'_mem h
          rw [← len' (P.min' h)]
          refine encard_le_encard (?_ : _ ⊆ U.ordConnectedComponent x₀)
          rw [← low (P.min' h - 1) (dn _ hp ⟨by omega, by omega⟩) fun q hq => by have := P.min'_le q hq; omega]
          exact cc _ ordConnected_Ico (dn _ hp) _ ⟨by omega, by omega⟩
        · refine hmI.trans (encard_le_encard (cc I hI (fun x hx => ⟨hx, fun hp => h ⟨x, hp⟩⟩) x₀ hx₀.1))
      · rw [← len p]
        exact encard_le_encard (cc _ ordConnected_Ioc (up p hp) _ ⟨lt_add_one p, by omega⟩)
    · intro a b h
      refine le_trans ?_ hM
      rw [encard_le_one_iff]
      have hP : ∀ x ∈ Icc a b, x ∈ P := fun x hx => by_contra fun hh => (h hx).2 ⟨(h hx).1, hh⟩
      have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ¬x < y := fun x hx y hy hxy => by
        have := hsp x (hP x hx) (x + 1) (hP _ ⟨by have := hx.1; omega, by have := hy.2; omega⟩) (by omega)
        omega
      intro x y hx hy
      exact le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

/-! ### Closed forms -/

theorem card_mul_le_of_spaced {Q : Finset ℤ} {m : ℕ} (hQ : ∀ p ∈ Q, ∀ q ∈ Q, p < q → p + m < q) {a b : ℤ}
    (hab : a ≤ b) (h : ∀ q ∈ Q, a ≤ q ∧ q + m < b) : (Q.card : ℤ) * (m + 1) ≤ b - a := by
  have h1 : (Q.biUnion fun q => Finset.Ico q (q + m + 1)).card = Q.card * (m + 1) := by
    rw [Finset.card_biUnion]
    · simp [add_assoc]
    · intro p hp q hq hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hy
      rw [Finset.mem_Ico] at hx hy
      rcases lt_or_gt_of_ne hne with h | h
      · have := hQ p hp q hq h; omega
      · have := hQ q hq p hp h; omega
  have h2 : (Q.biUnion fun q => Finset.Ico q (q + m + 1)) ⊆ Finset.Ico a b := by
    intro x hx
    obtain ⟨q, hq, hx⟩ := Finset.mem_biUnion.1 hx
    have := h q hq
    rw [Finset.mem_Ico] at hx ⊢; omega
  have h3 := Finset.card_le_card h2
  rw [h1, Int.card_Ico] at h3
  have h4 : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  rw [← h4]
  exact_mod_cast h3

theorem exists_long_runs_iff (ht : StrictMono t) {m : ℕ} (hm : 1 ≤ m) (G : Finset (Fin n)) (N : ℕ) :
    (∃ U : Set ℤ, (∀ i, t i ∈ U) ∧ gaps U t = G ∧ (runs U).encard = N ∧ ∀ r ∈ runs U, (m : ℕ∞) ≤ r.encard) ↔
      1 + G.card ≤ N ∧ ∀ g ∈ G, ∀ g' ∈ G, g ≤ g' →
        t g.castSucc + 1 + (G.filter fun h => g ≤ h ∧ h < g').card * (m + 1) < t g'.succ := by
  have key := exists_separating_iff (t := t) (I := univ) ordConnected_univ (fun _ => mem_univ _) hm le_top
    (G : Set (Fin n)) N
  have hlt : ∀ g g' : Fin n, g < g' → t g.succ ≤ t g'.castSucc := fun g g' h =>
    ht.monotone (Fin.succ_le_castSucc_iff.2 h)
  constructor
  · rintro ⟨U, hU, hg, hN, hd⟩
    have hle : 1 + G.card ≤ N := by
      have h := encard_runs ht hU
      rw [hN, hg, encard_coe_eq_coe_finsetCard] at h
      exact_mod_cast h ▸ (le_self_add : 1 + (G.card : ℕ∞) ≤ _)
    refine ⟨hle, ?_⟩
    obtain ⟨-, P, -, hsp, -, -, hPG⟩ := key.1 ⟨U, subset_univ _, hU, hg, hN, hd, fun _ _ _ => le_top⟩
    have hG : ∀ g ∈ G, ∃ p ∈ P, p ∈ Ioo (t g.castSucc) (t g.succ) := fun g h => by
      have : g ∈ (G : Set (Fin n)) := h
      rwa [← hPG] at this
    choose! p hpP hp using hG
    have hmono : ∀ g ∈ G, ∀ g' ∈ G, g < g' → p g < p g' := fun g hg g' hg' h =>
      (hp g hg).2.trans_le ((hlt g g' h).trans (hp g' hg').1.le)
    intro g hg g' hg' hgg
    let F := G.filter fun h => g ≤ h ∧ h < g'
    have hF : ∀ h ∈ F, h ∈ G ∧ g ≤ h ∧ h < g' := fun h hh => Finset.mem_filter.1 hh
    have hle' : ∀ h ∈ G, g ≤ h → p g ≤ p h := fun h hh hl =>
      hl.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => (hmono g hg h hh l).le
    have hc := card_mul_le_of_spaced (Q := F.image p) (m := m) (a := p g) (b := p g') ?_ (hle' g' hg' hgg) ?_
    · rw [Finset.card_image_of_injOn] at hc
      · have h1 := (hp g hg).1
        have h2 := (hp g' hg').2
        change _ + 1 + (F.card : ℤ) * _ < _
        linarith
      · intro x hx y hy e
        rcases lt_trichotomy x y with h | h | h
        exacts [absurd e (hmono x (hF x hx).1 y (hF y hy).1 h).ne, h,
          absurd e (hmono y (hF y hy).1 x (hF x hx).1 h).ne']
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      exact hsp _ (hpP a (hF a ha).1) _ (hpP b (hF b hb).1)
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨h1, h2, h3⟩ := hF a ha
      exact ⟨hle' a h1 h2, hsp _ (hpP a h1) _ (hpP g' hg') (hmono a h1 g' hg' h3)⟩
  · rintro ⟨hN, h⟩
    -- Each separating slot is the earliest that leaves room for the runs before it.
    let c : Fin n → Fin n → ℤ := fun g g' => ((G.filter fun h => g ≤ h ∧ h < g').card : ℤ) * (m + 1)
    let f : Fin n → Finset ℤ := fun g' => (G.filter (· ≤ g')).image fun g => t g.castSucc + 1 + c g g'
    have hf : ∀ g' ∈ G, (f g').Nonempty := fun g' hg' =>
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hg', le_rfl⟩)⟩
    have hq : ∀ g' ∈ G, ∃ q, t g'.castSucc < q ∧ q < t g'.succ ∧ q ∈ f g' ∧ ∀ y ∈ f g', y ≤ q := fun g' hg' => by
      refine ⟨(f g').max' (hf g' hg'), ?_, ?_, Finset.max'_mem _ _, fun y hy => Finset.le_max' _ _ hy⟩
      · have : t g'.castSucc + 1 + c g' g' ≤ _ :=
          Finset.le_max' (f g') _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hg', le_rfl⟩))
        have h0 : 0 ≤ c g' g' := by positivity
        omega
      · obtain ⟨g, hg, e⟩ := Finset.mem_image.1 (Finset.max'_mem (f g') (hf g' hg'))
        rw [← e]
        exact h g (Finset.mem_filter.1 hg).1 g' hg' (Finset.mem_filter.1 hg).2
    choose! q hq1 hq2 hq3 hq4 using hq
    have hqs : ∀ a ∈ G, ∀ b ∈ G, a < b → q a + m < q b := fun a ha b hb hab => by
      obtain ⟨g, hg, e⟩ := Finset.mem_image.1 (hq3 a ha)
      obtain ⟨hgG, hga⟩ := Finset.mem_filter.1 hg
      have h1 := hq4 b hb _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hgG, hga.trans hab.le⟩))
      have h2 : (G.filter fun h => g ≤ h ∧ h < a).card + 1 ≤ (G.filter fun h => g ≤ h ∧ h < b).card := by
        refine Finset.card_lt_card ⟨fun x hx => ?_, fun hh => ?_⟩
        · simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.trans hab⟩
        · have := hh (Finset.mem_filter.2 ⟨ha, hga, hab⟩)
          exact lt_irrefl _ (Finset.mem_filter.1 this).2.2
      have h3 : c g a + (m + 1) ≤ c g b := by
        have : ((G.filter fun h => g ≤ h ∧ h < a).card : ℤ) + 1 ≤ (G.filter fun h => g ≤ h ∧ h < b).card := by
          exact_mod_cast h2
        simp only [c]; nlinarith
      omega
    have hqi : InjOn q G := fun a ha b hb e => by
      rcases lt_trichotomy a b with h | h | h
      · have := hqs a ha b hb h; omega
      · exact h
      · have := hqs b hb a ha h; omega
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hN
    let z : ℤ := t (Fin.last n)
    let x : ℕ → ℤ := fun j => z + (j + 1) * (m + 1)
    have hx : ∀ i j : ℕ, i < j → x i + m < x j := fun i j h => by
      have : (i : ℤ) + 1 ≤ j := by exact_mod_cast h
      simp only [x]; nlinarith
    have hxz : ∀ j, z + m < x j := fun j => by simp only [x]; nlinarith [Int.natCast_nonneg j]
    have hxi : Function.Injective x :=
      (strictMono_nat_of_lt_succ fun j => by have := hx j (j + 1) j.lt_succ_self; omega).injective
    have hz : ∀ i, t i ≤ z := fun i => ht.monotone (Fin.le_last i)
    refine (fun h => let ⟨U, _, h1, h2, h3, h4, _⟩ := key.2 h; ⟨U, h1, h2, h3, h4⟩) ⟨by simp,
      G.image q ∪ (Finset.range e).image x, ?_, ?_, fun _ _ => ⟨trivial, trivial⟩, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn hqi, Finset.card_image_of_injective _ hxi,
        Finset.card_range]
      · omega
      · rw [Finset.disjoint_left]
        intro y hy hy'
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨j, -, e⟩ := Finset.mem_image.1 hy'
        have := hq2 g hg; have := hz g.succ; have := hxz j; omega
    · intro a ha b hb hab
      simp only [Finset.mem_union, Finset.mem_image] at ha hb
      rcases ha with ⟨g, hg, rfl⟩ | ⟨i, -, rfl⟩ <;> rcases hb with ⟨g', hg', rfl⟩ | ⟨j, -, rfl⟩
      · rcases lt_trichotomy g g' with h | h | h
        · exact hqs g hg g' hg' h
        · subst h; exact absurd hab (lt_irrefl _)
        · have := hqs g' hg' g hg h; omega
      · have := hq2 g hg; have := hz g.succ; have := hxz j; omega
      · have := hq2 g' hg'; have := hz g'.succ; have := hxz i; omega
      · rcases lt_trichotomy i j with h | h | h
        · exact hx i j h
        · subst h; exact absurd hab (lt_irrefl _)
        · have := hx j i h; omega
    · intro i hi
      simp only [Finset.mem_union, Finset.mem_image] at hi
      rcases hi with ⟨g, hg, e⟩ | ⟨j, -, e⟩
      · have a := ht.lt_iff_lt.1 (e ▸ hq1 g hg)
        have b := ht.lt_iff_lt.1 (e ▸ hq2 g hg)
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at a b
        omega
      · have := hxz j; have := hz i; omega
    · ext i
      constructor
      · rintro ⟨y, hy, hi⟩
        simp only [Finset.mem_union, Finset.mem_image] at hy
        rcases hy with ⟨g, hg, rfl⟩ | ⟨j, -, rfl⟩
        · have : i = g := by
            rcases lt_trichotomy i g with h | h | h
            · have := hlt i g h; have := hi.2; have := hq1 g hg; omega
            · exact h
            · have := hlt g i h; have := hi.1; have := hq2 g hg; omega
          exact this ▸ hg
        · have := hxz j; have := hz i.succ; have := hi.2; omega
      · exact fun hi => ⟨q i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), hq1 i hi, hq2 i hi⟩

theorem exists_runs_window_iff (ht : StrictMono t) {A B : ℤ} (hA : A ≤ t 0) (hB : t (Fin.last n) ≤ B)
    (G : Finset (Fin n)) (N : ℕ) :
    (∃ U ⊆ Icc A B, (∀ i, t i ∈ U) ∧ gaps U t = G ∧ (runs U).encard = N) ↔
      (∀ g ∈ G, t g.castSucc + 1 < t g.succ) ∧ 1 + G.card ≤ N ∧
        N ≤ 1 + G.card + ∑ g ∈ G, (t g.succ - t g.castSucc - 2).toNat / 2 +
          (t 0 - A).toNat / 2 + (B - t (Fin.last n)).toNat / 2 := by
  have h0 : ∀ i, t 0 ≤ t i := fun i => ht.monotone (Fin.zero_le i)
  have hz : ∀ i, t i ≤ t (Fin.last n) := fun i => ht.monotone (Fin.le_last i)
  have hlt : ∀ g g' : Fin n, g < g' → t g.succ ≤ t g'.castSucc := fun g g' h =>
    ht.monotone (Fin.succ_le_castSucc_iff.2 h)
  have key := exists_separating_iff (t := t) (I := Icc A B) ordConnected_Icc
    (fun i => ⟨hA.trans (h0 i), (hz i).trans hB⟩)
    le_rfl le_top (G : Set (Fin n)) N
  constructor
  · rintro ⟨U, hUI, hU, hg, hN⟩
    obtain ⟨-, P, hPc, hsp, hPI, htP, hPG⟩ := key.1 ⟨U, hUI, hU, hg, hN, by
      rintro _ ⟨x, hx, rfl⟩
      exact one_le_encard_iff_nonempty.2 ⟨x, self_mem_ordConnectedComponent.2 hx⟩, fun _ _ _ => le_top⟩
    have hgap : ∀ g ∈ G, t g.castSucc + 1 < t g.succ := fun g h => by
      have : g ∈ (G : Set (Fin n)) := h
      rw [← hPG] at this
      obtain ⟨p, -, h1, h2⟩ := this
      omega
    have hle : 1 + G.card ≤ N := by
      have h := encard_runs ht hU
      rw [hN, hg, encard_coe_eq_coe_finsetCard] at h
      exact_mod_cast h ▸ (le_self_add : 1 + (G.card : ℕ∞) ≤ _)
    refine ⟨hgap, hle, ?_⟩
    have bound : ∀ a b : ℤ, a ≤ b → (P.filter fun p => a < p ∧ p < b).card * 2 ≤ (b - a).toNat := fun a b hab => by
      have := card_mul_le_of_spaced (Q := P.filter fun p => a < p ∧ p < b) (m := 1) (a := a + 1) (b := b + 1)
        (fun p hp q hq => hsp p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1) (by omega)
        fun q hq => by have := (Finset.mem_filter.1 hq).2; push_cast; omega
      push_cast at this
      omega
    have cover : P ⊆ (P.filter fun p => A < p ∧ p < t 0) ∪ (P.filter fun p => t (Fin.last n) < p ∧ p < B) ∪
        G.biUnion fun g => P.filter fun p => t g.castSucc < p ∧ p < t g.succ := fun p hp => by
      have hI := hPI p hp
      simp only [mem_Icc, Nat.cast_one] at hI
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
      have hr : p ∉ range t := by rintro ⟨i, rfl⟩; exact htP i hp
      rcases lt_or_gt_of_ne (fun e => hr ⟨0, e.symm⟩ : p ≠ t 0) with h | h
      · exact Or.inl (Or.inl ⟨hp, by omega, h⟩)
      · rcases lt_or_gt_of_ne (fun e => hr ⟨_, e.symm⟩ : p ≠ t (Fin.last n)) with h' | h'
        · obtain ⟨g, hg⟩ := exists_gap h hr _ h'
          have : g ∈ (G : Set (Fin n)) := hPG ▸ ⟨p, hp, hg⟩
          exact Or.inr ⟨g, this, hp, hg⟩
        · exact Or.inl (Or.inr ⟨hp, h', by omega⟩)
    have h1 := (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
      (add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le))
    have h2 : ∑ g ∈ G, (P.filter fun p => t g.castSucc < p ∧ p < t g.succ).card ≤
        G.card + ∑ g ∈ G, (t g.succ - t g.castSucc - 2).toNat / 2 := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun g hg => ?_
      have := bound (t g.castSucc) (t g.succ) (by have := hgap g hg; omega)
      have := hgap g hg
      omega
    have h3 := bound _ _ hA
    have h4 := bound _ _ hB
    omega
  · rintro ⟨hgap, h1, h2⟩
    -- Every second slot, starting two after an observation or the end of the window.
    let S : ℤ → ℤ → Finset ℤ := fun a b => (Finset.range ((b - a).toNat / 2)).image fun j : ℕ => a + 1 + 2 * j
    have mS : ∀ a b x, x ∈ S a b ↔ a < x ∧ x < b ∧ (x - a) % 2 = 1 := fun a b x => by
      simp only [S, Finset.mem_image, Finset.mem_range]
      exact ⟨by rintro ⟨j, hj, rfl⟩; omega, fun h => ⟨((x - a - 1) / 2).toNat, by omega, by omega⟩⟩
    have cS : ∀ a b, (S a b).card = (b - a).toNat / 2 := fun a b => by
      rw [Finset.card_image_of_injective _ fun i j h => by simpa using h, Finset.card_range]
    let Q := S A (t 0) ∪ S (t (Fin.last n)) B ∪ G.biUnion fun g => S (t g.castSucc) (t g.succ)
    have hQc : Q.card = (t 0 - A).toNat / 2 + (B - t (Fin.last n)).toNat / 2 +
        (G.card + ∑ g ∈ G, (t g.succ - t g.castSucc - 2).toNat / 2) := by
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_biUnion, cS, cS,
        Finset.card_eq_sum_ones G, ← Finset.sum_add_distrib]
      · congr 1
        refine Finset.sum_congr rfl fun g hg => ?_
        have := hgap g hg
        rw [cS]; omega
      · intro g _ g' _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx hx'
        rw [mS] at hx hx'
        rcases lt_or_gt_of_ne hne with h | h
        · have := hlt g g' h; omega
        · have := hlt g' g h; omega
      · rw [Finset.disjoint_left]
        intro x hx hx'
        rw [mS] at hx hx'
        have := h0 (Fin.last n); omega
      · rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨g, -, hx'⟩ := Finset.mem_biUnion.1 hx'
        rw [Finset.mem_union, mS, mS] at hx
        rw [mS] at hx'
        have := h0 g.castSucc; have := hz g.succ; omega
    have hGQ : G.image (fun g => t g.castSucc + 1) ⊆ Q := fun x hx => by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, (mS _ _ _).2 ?_⟩)
      have := hgap g hg; omega
    have hGc : (G.image fun g => t g.castSucc + 1).card = G.card :=
      Finset.card_image_of_injective _ fun g g' h =>
        Fin.castSucc_injective _ (ht.injective (add_right_cancel h))
    obtain ⟨P, hGP, hPQ, hPc⟩ := Finset.exists_subsuperset_card_eq hGQ (n := N - 1) (by omega) (by omega)
    have hQ : ∀ x ∈ Q, A < x ∧ x < B ∧ ((x < t 0 ∧ (x - A) % 2 = 1) ∨
        (t (Fin.last n) < x ∧ (x - t (Fin.last n)) % 2 = 1) ∨
        ∃ g ∈ G, t g.castSucc < x ∧ x < t g.succ ∧ (x - t g.castSucc) % 2 = 1) := fun x hx => by
      simp only [Q, Finset.mem_union, Finset.mem_biUnion, mS] at hx
      have := h0 (Fin.last n)
      rcases hx with (h | h) | ⟨g, hg, h⟩
      · exact ⟨h.1, by omega, Or.inl h.2⟩
      · exact ⟨by omega, h.2.1, Or.inr (Or.inl ⟨h.1, h.2.2⟩)⟩
      · have := h0 g.castSucc; have := hz g.succ
        exact ⟨by omega, by omega, Or.inr (Or.inr ⟨g, hg, h⟩)⟩
    refine (fun h => let ⟨U, hUI, hU, hg, hN, _⟩ := key.2 h; ⟨U, hUI, hU, hg, hN⟩)
      ⟨?_, P, by omega, ?_, ?_, ?_, ?_⟩
    · exact one_le_encard_iff_nonempty.2 ⟨t 0, hA, (h0 _).trans hB⟩
    · intro p hp q hq hpq
      obtain ⟨-, -, hp⟩ := hQ p (hPQ hp)
      obtain ⟨-, -, hq⟩ := hQ q (hPQ hq)
      have := h0 (Fin.last n)
      push_cast
      rcases hp with hp | hp | ⟨g, -, hp⟩ <;> rcases hq with hq | hq | ⟨g', -, hq⟩
      · omega
      · omega
      · have := h0 g'.castSucc; omega
      · omega
      · omega
      · have := hz g'.succ; omega
      · have := h0 g.castSucc; omega
      · have := hz g.succ; omega
      · rcases lt_trichotomy g g' with h | h | h
        · have := hlt g g' h; omega
        · subst h; omega
        · have := hlt g' g h; omega
    · intro p hp
      obtain ⟨h1, h2, -⟩ := hQ p (hPQ hp)
      simp only [mem_Icc, Nat.cast_one]
      omega
    · intro i hi
      obtain ⟨-, -, h | h | ⟨g, -, h⟩⟩ := hQ _ (hPQ hi)
      · have := h0 i; omega
      · have := hz i; omega
      · have a := ht.lt_iff_lt.1 h.1
        have b := ht.lt_iff_lt.1 h.2.1
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at a b
        omega
    · ext i
      constructor
      · rintro ⟨p, hp, hi⟩
        rw [mem_Ioo] at hi
        have := h0 i.castSucc; have := hz i.succ
        obtain ⟨-, -, h | h | ⟨g, hg, h⟩⟩ := hQ _ (hPQ hp)
        · omega
        · omega
        · have : i = g := by
            rcases lt_trichotomy i g with h | h | h
            · have := hlt i g h; omega
            · exact h
            · have := hlt g i h; omega
          exact this ▸ hg
      · exact fun hi => ⟨_, hGP (Finset.mem_image_of_mem _ hi), lt_add_one _, hgap i hi⟩

end Cascade.Histories.RunGrouping
