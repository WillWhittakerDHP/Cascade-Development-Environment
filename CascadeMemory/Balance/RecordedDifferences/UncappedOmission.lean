import CascadeMemory.Balance.RecordedDifferences.ContributorCounts

/-!
# Records with unrestricted outflow, and what changes the verdict on a record

`IsHistory m L U r h s h` puts no cap on the omitted outflow. Such a history exists iff the bands are nonempty and
`L b - U a ≤ R r a b` for `a < b ≤ m` (`exists_uncapped_iff`); with at least one interval the total omissions then
fill the interval from the window bound to `U 0 - L m + R r 0 m` (`omitted_uncapped`). A record that fits without
caps can fail under them (`cap_below_forced_omission`), and with caps `k * c i` the surplus of a window over the sum of
its `c i`, if that sum is positive, bounds `k` from below (`IsHistory.surplus_div_le`). Histories of integer data round
down to integer histories, one of which has the least omission (`exists_int_history_omitted`). Over finitely many
admissible records, each with a history, the least omission is the least of theirs, and an omission is forced iff each
record has a window of positive surplus (`isLeast_omitted_family`); one window need not serve for all
(`no_common_window`). The bands and the recorded differences are taken as accurate. In the four-interval record,
raising the later upper bounds from `3` to `4` or lowering the second difference by `1` leaves a history that omits
nothing, and lowering the last difference by `1` leaves no history, even with the first level free
(`Examples.FourIntervals.repairs_and_failure`).
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.RecordedDifferences

section General

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {m : ℕ} {L U r cap s h c : ℕ → F}

omit [IsStrictOrderedRing F] in
theorem omittedBound_le_iff {x : F} : omittedBound m L U r ≤ x ↔
    0 ≤ x ∧ ∀ a b, a < b → b ≤ m → R r a b + L a - U b ≤ x := by
  simp only [omittedBound, max'_le_iff, forall_mem_insert, forall_mem_image, pairSet, mem_filter, mem_product,
    mem_range, Prod.forall]
  exact and_congr_right fun _ => forall₂_congr fun a b =>
    ⟨fun H hab hb => H ⟨⟨by omega, by omega⟩, hab⟩, fun H h => H h.2 (by omega)⟩

omit [IsStrictOrderedRing F] in
theorem omittedBound_pos_iff :
    0 < omittedBound m L U r ↔ ∃ a b, a < b ∧ b ≤ m ∧ 0 < R r a b + L a - U b := by
  rw [← not_le, omittedBound_le_iff]
  push_neg
  exact ⟨fun H => H le_rfl, fun H _ => H⟩

theorem exists_uncapped_iff : (∃ s h : ℕ → F, IsHistory m L U r h s h) ↔
    (∀ i, i ≤ m → L i ≤ U i) ∧ ∀ a b, a < b → b ≤ m → L b - U a ≤ R r a b := by
  refine ⟨fun ⟨s, h, H⟩ => ?_, fun ⟨h1, h2⟩ =>
    ⟨lowEnv m L r, fun i => r i - lowEnv m L r i + lowEnv m L r (i - 1), fun i hi => ⟨?_, ?_⟩, fun i hi hm => ?_⟩⟩
  · have W := windowCondition_of_history H
    exact ⟨W.1, fun a b hab hb => (W.2 a b hab hb).1⟩
  · simpa [R_self] using le_lowEnv (L := L) (r := r) le_rfl hi
  · refine lowEnv_le hi fun b hb hm => ?_
    rcases hb.eq_or_lt with rfl | hb
    · simpa [R_self] using h1 _ hi
    · linarith [h2 i b hb hm]
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have : lowEnv m L r (k + 1) ≤ lowEnv m L r k + r (k + 1) := lowEnv_le hm fun b hb hm => by
      linarith [le_lowEnv (L := L) (r := r) (show k ≤ b by omega) hm,
        R_succ_left (r := r) (show k < b by omega)]
    exact ⟨by simp only [Nat.add_sub_cancel]; linarith, le_rfl, by ring⟩

theorem omitted_uncapped (hm : 1 ≤ m) (hfeas : ∃ s h : ℕ → F, IsHistory m L U r h s h) :
    {x | ∃ s h : ℕ → F, IsHistory m L U r h s h ∧ x = R h 0 m} =
      Set.Icc (omittedBound m L U r) (U 0 - L m + R r 0 m) := by
  ext x
  constructor
  · rintro ⟨s, h, H, rfl⟩
    refine ⟨omittedBound_le_iff.2 H.omitted_lower, ?_⟩
    linarith [H.omitted_eq, R_self r 0, (H.band 0 (by omega)).2, (H.band m le_rfl).1]
  · rintro ⟨hx, hx'⟩
    obtain ⟨s, h, H⟩ := hfeas
    obtain ⟨⟨s, h, H, e⟩, -⟩ := isLeast_omitted ⟨s, h, H⟩
    have e' := H.omitted_eq
    rw [R_self] at e'
    -- a share `t` of the way from the least history to the one from `U 0` to `L m`
    obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : F, 0 ≤ t ∧ t ≤ 1 ∧ x = R h 0 m + t * ((U 0 - s 0) + (s m - L m)) := by
      rcases hx.eq_or_lt with h' | h'
      · exact ⟨0, le_rfl, zero_le_one, by rw [← h', e]; ring⟩
      · have : 0 < (U 0 - s 0) + (s m - L m) := by linarith
        exact ⟨(x - R h 0 m) / _, div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith), by
          rw [div_mul_cancel₀ _ this.ne']; ring⟩
    have b0 := H.band 0 (by omega)
    have bm := H.band m le_rfl
    have p0 : 0 ≤ t * (U 0 - s 0) := mul_nonneg ht0 (by linarith)
    have p0' : t * (U 0 - s 0) ≤ U 0 - s 0 := mul_le_of_le_one_left (by linarith) ht1
    have pm : 0 ≤ t * (s m - L m) := mul_nonneg ht0 (by linarith)
    have pm' : t * (s m - L m) ≤ s m - L m := mul_le_of_le_one_left (by linarith) ht1
    let s' : ℕ → F := fun i => if i = 0 then s 0 + t * (U 0 - s 0) else if i = m then s m - t * (s m - L m) else s i
    have H' : IsHistory m L U r (fun i => r i - s' i + s' (i - 1)) s' fun i => r i - s' i + s' (i - 1) := by
      refine ⟨fun i hi => ?_, fun i hi him => ⟨?_, le_rfl, by ring⟩⟩
      · simp only [s']
        split_ifs with h1 h2
        · subst h1; constructor <;> linarith
        · subst h2; constructor <;> linarith
        · exact H.band i hi
      · have g1 : s' i ≤ s i := by simp only [s', show i ≠ 0 by omega, if_false]; split_ifs with h2 <;> simp_all
        have g2 : s (i - 1) ≤ s' (i - 1) := by
          simp only [s', show i - 1 ≠ m by omega, if_false]; split_ifs with h2 <;> simp_all
        linarith [H.step i hi him]
    refine ⟨s', _, H', ?_⟩
    rw [H'.omitted_eq, R_self, ht]
    simp only [s', if_true, show m ≠ 0 by omega, if_false]
    linarith

theorem IsHistory.surplus_div_le {k : F} (H : IsHistory m L U r (fun i => k * c i) s h) {a b : ℕ} (hab : a < b)
    (hb : b ≤ m) (hc : 0 < R c a b) : (R r a b + L a - U b) / R c a b ≤ k := by
  have h1 := ((windowCondition_of_history H).2 a b hab hb).2
  have h2 : R (fun i => k * c i) a b = k * R c a b := (mul_sum _ _ _).symm
  exact (div_le_iff₀ hc).2 (by linarith)

theorem IsHistory.floor [FloorRing F] {L U r cap : ℕ → ℤ}
    (H : IsHistory m (fun i => (L i : F)) (fun i => (U i : F)) (fun i => (r i : F)) (fun i => (cap i : F)) s h) :
    IsHistory m (fun i => (L i : F)) (fun i => (U i : F)) (fun i => (r i : F)) (fun i => (cap i : F))
      (fun i => (⌊s i⌋ : F)) fun i => ((r i - ⌊s i⌋ + ⌊s (i - 1)⌋ : ℤ) : F) := by
  refine ⟨fun i hi => ?_, fun i h1 hm => ?_⟩
  · exact ⟨by exact_mod_cast Int.le_floor.2 (H.band i hi).1, (Int.floor_le _).trans (H.band i hi).2⟩
  · obtain ⟨p, q, e⟩ := H.step i h1 hm
    have a1 : ⌊s i⌋ ≤ ⌊s (i - 1)⌋ + r i := by
      rw [← Int.floor_add_intCast]; exact Int.floor_le_floor (by linarith)
    have a2 : ⌊s (i - 1)⌋ + (r i - cap i) ≤ ⌊s i⌋ := by
      rw [← Int.floor_add_intCast]; exact Int.floor_le_floor (by push_cast; linarith)
    exact ⟨by exact_mod_cast (by linarith : 0 ≤ r i - ⌊s i⌋ + ⌊s (i - 1)⌋),
      by exact_mod_cast (by linarith : r i - ⌊s i⌋ + ⌊s (i - 1)⌋ ≤ cap i), by push_cast; ring⟩

theorem exists_int_history_omitted [FloorRing F] {L U r cap : ℕ → ℤ} (hfeas : ∃ s h : ℕ → F,
      IsHistory m (fun i => (L i : F)) (fun i => (U i : F)) (fun i => (r i : F)) (fun i => (cap i : F)) s h) :
    ∃ s h : ℕ → ℤ, IsHistory m (fun i => (L i : F)) (fun i => (U i : F)) (fun i => (r i : F))
        (fun i => (cap i : F)) (fun i => (s i : F)) (fun i => (h i : F)) ∧
      R (fun i => (h i : F)) 0 m = omittedBound m (fun i => (L i : F)) (fun i => (U i : F)) fun i => (r i : F) := by
  obtain ⟨⟨s, h, H, e⟩, low⟩ := isLeast_omitted hfeas
  refine ⟨_, _, H.floor, le_antisymm ?_ (low ⟨_, _, H.floor, rfl⟩)⟩
  have cR : ∀ (f : ℕ → ℤ) a b, R (fun i => (f i : F)) a b = ((∑ i ∈ Ioc a b, f i : ℤ) : F) := fun f a b => by simp [R]
  -- rounding down adds less than 1 to the total, and both totals are integers
  have lt : R (fun i => ((r i - ⌊s i⌋ + ⌊s (i - 1)⌋ : ℤ) : F)) 0 m < R h 0 m + 1 := by
    rw [H.floor.omitted_eq, H.omitted_eq]
    linarith [Int.floor_le (s 0), Int.lt_floor_add_one (s m)]
  obtain ⟨z, hz⟩ : ∃ z : ℤ, R h 0 m = z := by
    obtain ⟨-, s₁, h₁, H₁, h' | ⟨a, b, hab, hb, h'⟩⟩ := least_omitted hfeas
    all_goals have e₁ : R h 0 m ≤ R h₁ 0 m := e ▸ low ⟨_, _, H₁, rfl⟩
    · exact ⟨0, by simpa using le_antisymm (e₁.trans h'.le) H.omitted_lower.1⟩
    · refine ⟨∑ i ∈ Ioc a b, r i + L a - U b, (le_antisymm (e₁.trans h'.le) (H.omitted_lower.2 a b hab hb)).trans ?_⟩
      rw [cR]; push_cast; rfl
  rw [e, hz]
  rw [hz, cR] at lt
  rw [cR]
  exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast lt)

theorem isLeast_omitted_family {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) {m : ι → ℕ} {L U r : ι → ℕ → F}
    {K : ι → Set (ℕ → F)} (H : ∀ j ∈ J, ∃ cap ∈ K j, ∃ s h, IsHistory (m j) (L j) (U j) (r j) cap s h) :
    let S := {x | ∃ j ∈ J, ∃ cap ∈ K j, ∃ s h, IsHistory (m j) (L j) (U j) (r j) cap s h ∧ x = R h 0 (m j)}
    IsLeast S (J.inf' hJ fun j => omittedBound (m j) (L j) (U j) (r j)) ∧
      (0 ∉ S ↔ ∀ j ∈ J, ∃ a b, a < b ∧ b ≤ m j ∧ 0 < R (r j) a b + L j a - U j b) := by
  intro S
  have low : IsLeast S (J.inf' hJ fun j => omittedBound (m j) (L j) (U j) (r j)) := by
    refine ⟨?_, fun x ⟨j, hj, cap, _, s, h, hh, e⟩ =>
      (inf'_le _ hj).trans ((isLeast_omitted ⟨s, h, hh⟩).2 ⟨s, h, hh, e⟩)⟩
    obtain ⟨j, hj, e⟩ := J.exists_mem_eq_inf' hJ fun j => omittedBound (m j) (L j) (U j) (r j)
    obtain ⟨cap, hc, hf⟩ := H j hj
    exact e ▸ ⟨j, hj, cap, hc, (isLeast_omitted hf).1⟩
  refine ⟨low, ?_⟩
  simp only [← omittedBound_pos_iff]
  rw [← lt_inf'_iff hJ]
  refine ⟨fun h0 => lt_of_le_of_ne (le_inf' _ _ fun j _ => (omittedBound_le_iff.1 le_rfl).1) fun e => h0 (e ▸ low.1),
    fun h h0 => (low.2 h0).not_gt h⟩

end General

theorem cap_below_forced_omission :
    (∃ s h : ℕ → ℚ, IsHistory 1 (fun _ => 0) (fun _ => 0) (fun _ => 2) h s h) ∧
      (∀ s h : ℕ → ℚ, IsHistory 1 (fun _ => 0) (fun _ => 0) (fun _ => 2) h s h → h 1 = 2) ∧
      ¬ ∃ s h : ℕ → ℚ, IsHistory 1 (fun _ => 0) (fun _ => 0) (fun _ => 2) (fun _ => 1) s h := by
  have key : ∀ cap s h : ℕ → ℚ, IsHistory 1 (fun _ => 0) (fun _ => 0) (fun _ => 2) cap s h → h 1 = 2 :=
    fun cap s h H => by
      have := H.band 0 (by norm_num); have := H.band 1 le_rfl; have := (H.step 1 le_rfl le_rfl).2.2
      norm_num at *; linarith
  refine ⟨⟨fun _ => 0, fun _ => 2, fun _ _ => by simp, fun _ _ _ => by norm_num⟩, fun s h => key h s h,
    fun ⟨s, h, H⟩ => ?_⟩
  linarith [key _ s h H, (H.step 1 le_rfl le_rfl).2.1]

theorem no_common_window :
    let r₁ : ℕ → ℚ := fun i => if i = 3 then -3 else 2
    let r₂ : ℕ → ℚ := fun i => if i = 1 then -3 else 2
    (∀ r ∈ [r₁, r₂], (∃ s h : ℕ → ℚ, IsHistory 3 (fun _ => 0) (fun _ => 3) r h s h) ∧
      omittedBound 3 (fun _ => 0) (fun _ => 3) r = 1) ∧
      R r₁ 0 2 + 0 - 3 = 1 ∧ R r₂ 1 3 + 0 - 3 = 1 ∧
      ∀ a b, a < b → b ≤ 3 → R r₁ a b + 0 - 3 ≤ 0 ∨ R r₂ a b + 0 - 3 ≤ 0 := by
  intro r₁ r₂
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, exists_uncapped_iff]
  have low := fun r : ℕ → ℚ =>
    (omittedBound_le_iff.1 (le_refl (omittedBound 3 (fun _ => 0) (fun _ => 3) r))).2
  refine ⟨⟨⟨⟨by norm_num, fun a b hab hb => ?_⟩,
      le_antisymm (omittedBound_le_iff.2 ⟨by norm_num, fun a b hab hb => ?_⟩) ?_⟩,
    ⟨by norm_num, fun a b hab hb => ?_⟩,
      le_antisymm (omittedBound_le_iff.2 ⟨by norm_num, fun a b hab hb => ?_⟩) ?_⟩,
    by norm_num [R, sum_Ioc_succ_top, r₁], by norm_num [R, sum_Ioc_succ_top, r₂], fun a b hab hb => ?_⟩
  case refine_3 =>
    have := low r₁ 0 2 (by norm_num) (by norm_num)
    norm_num [R, sum_Ioc_succ_top, r₁] at this ⊢; linarith
  case refine_6 =>
    have := low r₂ 1 3 (by norm_num) (by norm_num)
    norm_num [R, sum_Ioc_succ_top, r₂] at this ⊢; linarith
  all_goals interval_cases b <;> interval_cases a <;> norm_num [R, sum_Ioc_succ_top, r₁, r₂]

namespace Examples.FourIntervals

theorem omitted_free_start :
    ((∀ i < 4, R r i (i + 1) + Lb i - Ub (i + 1) ≤ 0) ∧ R r 0 4 = 0 ∧ R r 1 3 + Lb 1 - Ub 3 = 1) ∧
      (∀ cap s h : ℕ → ℚ, IsHistory 4 Lb Ub r cap s h → R h 0 4 = s 0 ∧ s 4 = 0) ∧
      {x | ∃ s h : ℕ → ℚ, IsHistory 4 Lb Ub r h s h ∧ x = R h 0 4} = Set.Icc 1 3 := by
  have e : R r 0 4 = 0 := by norm_num [R, sum_Ioc_succ_top, r]
  have e' : R r 1 3 + Lb 1 - Ub 3 = 1 := by norm_num [R, sum_Ioc_succ_top, r, Lb, Ub]
  refine ⟨⟨fun i hi => ?_, e, e'⟩, fun cap s h H => ?_, ?_⟩
  · interval_cases i <;> norm_num [R, r, Lb, Ub]
  · have : s 4 = 0 := (free_start H).2.1
    exact ⟨by rw [H.omitted_eq, e, this, R_self]; ring, this⟩
  · rw [omitted_uncapped (by norm_num) ⟨sw, hw, witness_b.band, fun i h1 h2 =>
      ⟨(witness_b.step i h1 h2).1, le_rfl, (witness_b.step i h1 h2).2.2⟩⟩, e]
    congr 1
    · refine le_antisymm (omittedBound_le_iff.2 ⟨by norm_num, fun a b hab hb => ?_⟩)
        (e' ▸ (omittedBound_le_iff.1 le_rfl).2 1 3 (by norm_num) (by norm_num))
      interval_cases b <;> interval_cases a <;> norm_num [R, sum_Ioc_succ_top, r, Lb, Ub]
    · norm_num [Lb, Ub]

theorem repairs_and_failure :
    (∃ s : ℕ → ℚ, IsHistory 4 La (fun i => if i = 0 then 1 else 4) r (fun _ => 0) s fun _ => 0) ∧
      (∃ s : ℕ → ℚ, IsHistory 4 La Ua (Function.update r 2 1) (fun _ => 0) s fun _ => 0) ∧
      ¬ ∃ cap s h : ℕ → ℚ, IsHistory 4 Lb Ub (Function.update r 4 (-4)) cap s h := by
  refine ⟨⟨fun i => if i = 1 then 0 else if i = 2 then 2 else if i = 3 then 4 else 1,
      fun i hi => ?_, fun i h1 hi => ?_⟩,
    ⟨fun i => if i = 0 ∨ i = 2 then 1 else if i = 3 then 3 else 0, fun i hi => ?_, fun i h1 hi => ?_⟩, ?_⟩
  · interval_cases i <;> norm_num [La]
  · interval_cases i <;> norm_num [r]
  · interval_cases i <;> norm_num [La, Ua]
  · interval_cases i <;> norm_num [r, Function.update]
  · rintro ⟨cap, s, h, H⟩
    have := ((windowCondition_of_history H).2 3 4 (by norm_num) le_rfl).1
    norm_num [R, Lb, Ub] at this

end Examples.FourIntervals

end Cascade.Balance.RecordedDifferences
