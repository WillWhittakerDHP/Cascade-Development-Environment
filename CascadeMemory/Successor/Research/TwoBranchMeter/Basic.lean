import Mathlib

/-!
# A two-branch meter: an unknown constant plus a driven decaying branch

Readings `s k = q + b k`, with an unknown constant `q ≥ 0` and a branch
`b (k+1) = a * b k + u k`, `b 0 ≥ 0`, inputs `u k ≥ 0` of total at most `4`.

* Part A (rate `a = 1/2` known): the budget identity, the exact field of `q`,
  two concrete histories, constant readings.
* Part B (rate unknown): finite-horizon versus infinite-horizon consistency,
  and a compact-fibre lemma saying when projection commutes with a decreasing
  intersection.
-/

open Finset

namespace TwoBranchMeter

/-- Readings `s 0, …, s t` are produced by constant `q`, branch `b`, rate `a`
and inputs `u`. -/
def Produces (a q : ℝ) (s b u : ℕ → ℝ) (t : ℕ) : Prop :=
  (∀ k ≤ t, s k = q + b k) ∧ (∀ k < t, b (k + 1) = a * b k + u k)

/-- `q` is consistent with the readings `s 0, …, s t` at rate `a`: `q ≥ 0` and
some `b 0 ≥ 0` and inputs `u k ≥ 0` (`k < t`) of total `≤ 4` produce them. -/
def Consistent (a : ℝ) (s : ℕ → ℝ) (t : ℕ) (q : ℝ) : Prop :=
  0 ≤ q ∧ ∃ b u : ℕ → ℝ, 0 ≤ b 0 ∧ (∀ k < t, 0 ≤ u k) ∧
    (∑ k ∈ range t, u k ≤ 4) ∧ Produces a q s b u t

/-- `q` is consistent with the whole infinite history `s` at rate `a`. -/
def ConsistentForever (a : ℝ) (s : ℕ → ℝ) (q : ℝ) : Prop :=
  0 ≤ q ∧ ∃ b u : ℕ → ℝ, 0 ≤ b 0 ∧ (∀ k, 0 ≤ u k) ∧
    (∀ t, ∑ k ∈ range t, u k ≤ 4) ∧ (∀ k, s k = q + b k) ∧
    (∀ k, b (k + 1) = a * b k + u k)

/-- The field of `q` after readings `s 0, …, s t` at rate `a`. -/
def field (a : ℝ) (s : ℕ → ℝ) (t : ℕ) : Set ℝ := {q | Consistent a s t q}

/-- The input forced at step `k` once `q` is fixed: `b k = s k - q`. -/
def forcedInput (a q : ℝ) (s : ℕ → ℝ) (k : ℕ) : ℝ := (s (k + 1) - q) - a * (s k - q)

/-- Consistency reduces to conditions on the forced inputs (any rate `a`). -/
theorem consistent_iff (a : ℝ) (s : ℕ → ℝ) (t : ℕ) (q : ℝ) :
    Consistent a s t q ↔ 0 ≤ q ∧ q ≤ s 0 ∧ (∀ k < t, 0 ≤ forcedInput a q s k) ∧
      ∑ k ∈ range t, forcedInput a q s k ≤ 4 := by
  constructor
  · rintro ⟨hq, b, u, hb0, hu, hsum, hs, hrec⟩
    have hu' : ∀ k < t, u k = forcedInput a q s k := by
      intro k hk
      unfold forcedInput
      rw [hs k hk.le, hs (k + 1) hk, hrec k hk]; ring
    refine ⟨hq, ?_, fun k hk => hu' k hk ▸ hu k hk, ?_⟩
    · have := hs 0 (Nat.zero_le _); linarith
    · rwa [← Finset.sum_congr rfl fun k hk => hu' k (Finset.mem_range.mp hk)]
  · rintro ⟨hq, hq0, hu, hsum⟩
    refine ⟨hq, fun k => s k - q, forcedInput a q s, by simpa using hq0, hu, hsum,
      fun k _ => by ring, fun k _ => by unfold forcedInput; ring⟩

/-- Consistency for one more step implies consistency for fewer steps. -/
theorem Consistent.mono {a : ℝ} {s : ℕ → ℝ} {t t' : ℕ} {q : ℝ} (h : t ≤ t')
    (hc : Consistent a s t' q) : Consistent a s t q := by
  rw [consistent_iff] at hc ⊢
  obtain ⟨hq, hq0, hu, hsum⟩ := hc
  refine ⟨hq, hq0, fun k hk => hu k (lt_of_lt_of_le hk h), le_trans ?_ hsum⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun k hk _ => hu k (Finset.mem_range.mp hk)

/-- The infinite history is consistent iff every finite horizon is. -/
theorem consistentForever_iff (a : ℝ) (s : ℕ → ℝ) (q : ℝ) :
    ConsistentForever a s q ↔ ∀ t, Consistent a s t q := by
  constructor
  · rintro ⟨hq, b, u, hb0, hu, hsum, hs, hrec⟩ t
    exact ⟨hq, b, u, hb0, fun k _ => hu k, hsum t, fun k _ => hs k, fun k _ => hrec k⟩
  · intro h
    have h0 := (consistent_iff a s 0 q).mp (h 0)
    refine ⟨h0.1, fun k => s k - q, forcedInput a q s, by simpa using h0.2.1,
      fun k => ((consistent_iff a s (k + 1) q).mp (h (k + 1))).2.2.1 k (Nat.lt_succ_self k),
      fun t => ((consistent_iff a s t q).mp (h t)).2.2.2,
      fun k => by ring, fun k => by unfold forcedInput; ring⟩

/-! ## Part A: known rate `a = 1/2` -/

/-- `ρ_t = 4 - ∑_{k<t} (s (k+1) - s k / 2)`: depends on the readings only. -/
noncomputable def remainingBudget (s : ℕ → ℝ) (t : ℕ) : ℝ := 4 - ∑ k ∈ range t, (s (k + 1) - s k / 2)

/-- A1. At rate `1/2`, the total input equals `∑ (s (k+1) - s k / 2) - t q / 2`. -/
theorem sum_inputs_eq {q : ℝ} {s b u : ℕ → ℝ} {t : ℕ} (h : Produces (1 / 2) q s b u t) :
    ∑ k ∈ range t, u k = ∑ k ∈ range t, (s (k + 1) - s k / 2) - t * q / 2 := by
  obtain ⟨hs, hrec⟩ := h
  have hu : ∀ k ∈ range t, u k = (s (k + 1) - s k / 2) - q / 2 := by
    intro k hk
    have hk := Finset.mem_range.mp hk
    rw [hs k hk.le, hs (k + 1) hk, hrec k hk]; ring
  rw [Finset.sum_congr rfl hu, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

/-- A1. At rate `1/2`, the unspent budget is `ρ_t + t q / 2`. -/
theorem remainingBudget_eq {q : ℝ} {s b u : ℕ → ℝ} {t : ℕ} (h : Produces (1 / 2) q s b u t) :
    4 - ∑ k ∈ range t, u k = remainingBudget s t + t * q / 2 := by
  rw [sum_inputs_eq h, remainingBudget]; ring

theorem sum_forcedInput_half (q : ℝ) (s : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ range t, forcedInput (1 / 2) q s k =
      ∑ k ∈ range t, (s (k + 1) - s k / 2) - t * q / 2 := by
  have hu : ∀ k ∈ range t, forcedInput (1 / 2) q s k = (s (k + 1) - s k / 2) - q / 2 :=
    fun k _ => by unfold forcedInput; ring
  rw [Finset.sum_congr rfl hu, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

/-- A2. The exact field at rate `1/2`. -/
theorem field_half_eq (s : ℕ → ℝ) (t : ℕ) :
    field (1 / 2) s t = {q | 0 ≤ q ∧ q ≤ s 0 ∧ (∀ k < t, q ≤ 2 * s (k + 1) - s k) ∧
      0 ≤ remainingBudget s t + t * q / 2} := by
  ext q
  simp only [field, Set.mem_setOf_eq, consistent_iff, sum_forcedInput_half, remainingBudget]
  have hk : ∀ k, 0 ≤ forcedInput (1 / 2) q s k ↔ q ≤ 2 * s (k + 1) - s k := by
    intro k; unfold forcedInput; constructor <;> intro h <;> linarith
  simp only [hk]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, by linarith⟩

/-! ### A3: the histories `(4,6,7)` and `(8,6,7)` -/

/-- Readings `4, 6, 7, 7, …` -/
def histLow : ℕ → ℝ := fun k => if k = 0 then 4 else if k = 1 then 6 else 7

/-- Readings `8, 6, 7, 7, …` -/
def histHigh : ℕ → ℝ := fun k => if k = 0 then 8 else if k = 1 then 6 else 7

/-- Pairs `(q, b t)` reachable after readings `s 0, …, s t`. -/
def currentPairs (a : ℝ) (s : ℕ → ℝ) (t : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ ∃ b u : ℕ → ℝ, 0 ≤ b 0 ∧ (∀ k < t, 0 ≤ u k) ∧
    (∑ k ∈ range t, u k ≤ 4) ∧ Produces a p.1 s b u t ∧ p.2 = b t}

theorem mem_currentPairs_iff (a : ℝ) (s : ℕ → ℝ) (t : ℕ) (p : ℝ × ℝ) :
    p ∈ currentPairs a s t ↔ p.1 ∈ field a s t ∧ p.2 = s t - p.1 := by
  constructor
  · rintro ⟨hq, b, u, hb0, hu, hsum, hP, hp⟩
    refine ⟨⟨hq, b, u, hb0, hu, hsum, hP⟩, ?_⟩
    rw [hp, hP.1 t le_rfl]; ring
  · rintro ⟨⟨hq, b, u, hb0, hu, hsum, hP⟩, hp⟩
    refine ⟨hq, b, u, hb0, hu, hsum, hP, ?_⟩
    rw [hp, hP.1 t le_rfl]; ring

theorem histLow_zero : histLow 0 = 4 := by simp [histLow]
theorem histLow_one : histLow 1 = 6 := by simp [histLow]
theorem histLow_two : histLow 2 = 7 := by simp [histLow]
theorem histHigh_zero : histHigh 0 = 8 := by simp [histHigh]
theorem histHigh_one : histHigh 1 = 6 := by simp [histHigh]
theorem histHigh_two : histHigh 2 = 7 := by simp [histHigh]

theorem field_histLow_one : field (1 / 2) histLow 1 = Set.Icc 0 4 := by
  ext q
  rw [field_half_eq]
  simp only [Set.mem_setOf_eq, Set.mem_Icc, remainingBudget, Nat.lt_one_iff,
    forall_eq, Finset.sum_range_one, histLow_zero, histLow_one, Nat.cast_one, zero_add]
  constructor
  · rintro ⟨h1, h2, _, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2, by linarith, by linarith⟩

theorem field_histHigh_one : field (1 / 2) histHigh 1 = Set.Icc 0 4 := by
  ext q
  rw [field_half_eq]
  simp only [Set.mem_setOf_eq, Set.mem_Icc, remainingBudget, Nat.lt_one_iff,
    forall_eq, Finset.sum_range_one, histHigh_zero, histHigh_one, Nat.cast_one, zero_add]
  constructor
  · rintro ⟨h1, _, h3, _⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, by linarith, by linarith⟩

/-- A3. Both histories leave the same current pairs `{(q, 6 - q) | 0 ≤ q ≤ 4}`. -/
theorem currentPairs_histLow :
    currentPairs (1 / 2) histLow 1 = {p | 0 ≤ p.1 ∧ p.1 ≤ 4 ∧ p.2 = 6 - p.1} := by
  ext p
  rw [mem_currentPairs_iff, field_histLow_one]
  simp [histLow, and_assoc]

theorem currentPairs_histHigh :
    currentPairs (1 / 2) histHigh 1 = {p | 0 ≤ p.1 ∧ p.1 ≤ 4 ∧ p.2 = 6 - p.1} := by
  ext p
  rw [mem_currentPairs_iff, field_histHigh_one]
  simp [histHigh, and_assoc]

/-- A3. After `(4,6)`, any producing evolution has `q / 2` of budget left. -/
theorem remaining_histLow {q : ℝ} {b u : ℕ → ℝ} (h : Produces (1 / 2) q histLow b u 1) :
    4 - ∑ k ∈ range 1, u k = q / 2 := by
  rw [remainingBudget_eq h]; simp [remainingBudget, histLow]; norm_num

/-- A3. After `(8,6)`, any producing evolution has `2 + q / 2` of budget left. -/
theorem remaining_histHigh {q : ℝ} {b u : ℕ → ℝ} (h : Produces (1 / 2) q histHigh b u 1) :
    4 - ∑ k ∈ range 1, u k = 2 + q / 2 := by
  rw [remainingBudget_eq h]; simp [remainingBudget, histHigh]; norm_num

/-- A3. After `(4,6,7)` the field is `{4}`. -/
theorem field_histLow_two : field (1 / 2) histLow 2 = {4} := by
  ext q
  rw [field_half_eq]
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, remainingBudget, Finset.sum_range_succ,
    Finset.sum_range_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have := h3 0 (by norm_num)
    simp [histLow] at h2 h4 this
    norm_num at h4
    linarith
  · rintro rfl
    refine ⟨by norm_num, by simp [histLow], fun k hk => ?_, by simp [histLow]; norm_num⟩
    interval_cases k <;> simp [histLow] <;> norm_num

/-- A3. After `(8,6,7)` the field is `[2, 4]`. -/
theorem field_histHigh_two : field (1 / 2) histHigh 2 = Set.Icc 2 4 := by
  ext q
  rw [field_half_eq]
  simp only [Set.mem_setOf_eq, Set.mem_Icc, remainingBudget, Finset.sum_range_succ,
    Finset.sum_range_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have := h3 0 (by norm_num)
    simp [histHigh] at h2 h4 this
    norm_num at h4 this
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, by simp [histHigh]; linarith, fun k hk => ?_,
      by simp [histHigh]; norm_num; linarith⟩
    interval_cases k <;> simp [histHigh] <;> norm_num <;> linarith

/-! ### A4: constant readings, and the width bound -/

/-- A4. Constant reading `c` for `t ≥ 1` transitions: the field is
`[max 0 (c - 8/t), c]`. -/
theorem field_after_constant (c : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    field (1 / 2) (fun _ => c) t = Set.Icc (max 0 (c - 8 / t)) c := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  set w : ℝ := 8 / t with hw
  have htw : (t : ℝ) * w = 8 := by rw [hw]; field_simp
  ext q
  rw [field_half_eq]
  simp only [Set.mem_setOf_eq, Set.mem_Icc, max_le_iff, remainingBudget, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  constructor
  · rintro ⟨h1, h2, _, h4⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    by_contra hlt'
    have hlt := not_le.mp hlt'
    nlinarith
  · rintro ⟨⟨h1, h3⟩, h2⟩
    refine ⟨h1, h2, fun k _ => by linarith, ?_⟩
    nlinarith

/-- A4 corollary. For any readings and `t ≥ 1`, the field lies in `[m - 8/t, m]`,
`m` the average of `2 s (k+1) - s k` over `k < t`. -/
theorem field_subset_average (s : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    field (1 / 2) s t ⊆
      Set.Icc ((∑ k ∈ range t, (2 * s (k + 1) - s k)) / t - 8 / t)
        ((∑ k ∈ range t, (2 * s (k + 1) - s k)) / t) := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  intro q hq
  rw [field_half_eq] at hq
  obtain ⟨_, _, h3, h4⟩ := hq
  set S := ∑ k ∈ range t, (2 * s (k + 1) - s k) with hS
  have hρ : remainingBudget s t = 4 - S / 2 := by
    rw [remainingBudget, hS, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hup : t * q ≤ S := by
    have := Finset.sum_le_sum fun k hk => h3 k (Finset.mem_range.mp hk)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact this
  rw [hρ] at h4
  constructor
  · rw [← sub_div, div_le_iff₀ htpos]; nlinarith
  · rw [le_div_iff₀ htpos]; linarith

/-! ## Part B: unknown rate -/

theorem forcedInput_const (a q c : ℝ) (k : ℕ) :
    forcedInput a q (fun _ => c) k = (1 - a) * (c - q) := by
  unfold forcedInput; ring

theorem consistent_const_iff (a c : ℝ) (t : ℕ) (q : ℝ) :
    Consistent a (fun _ => c) t q ↔ 0 ≤ q ∧ q ≤ c ∧ (t ≠ 0 → 0 ≤ (1 - a) * (c - q)) ∧
      t * ((1 - a) * (c - q)) ≤ 4 := by
  rw [consistent_iff]
  simp only [forcedInput_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun ht => h3 0 (Nat.pos_of_ne_zero ht), h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun k hk => h3 (Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le k) hk)), h4⟩

/-- B1. Constant reading `c`, any finite horizon `t`: every `q ∈ [0, c]` is
consistent with some rate `a ∈ [0, 1)`. -/
theorem exists_rate_consistent_const (c : ℝ) (t : ℕ) {q : ℝ} (hq : q ∈ Set.Icc 0 c) :
    ∃ a, 0 ≤ a ∧ a < 1 ∧ Consistent a (fun _ => c) t q := by
  obtain ⟨hq0, hqc⟩ := hq
  have hc : 0 ≤ c := le_trans hq0 hqc
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  set D : ℝ := 4 + t * c with hD
  have hDpos : 0 < D := by rw [hD]; positivity
  set w : ℝ := 4 / D with hw
  have hwD : w * D = 4 := by rw [hw]; field_simp
  have hwpos : 0 < w := by rw [hw]; positivity
  have hw1 : w ≤ 1 := by nlinarith [mul_nonneg ht hc]
  refine ⟨1 - w, by linarith, by linarith, ?_⟩
  rw [consistent_const_iff]
  have h1a : 1 - (1 - w) = w := by ring
  rw [h1a]
  refine ⟨hq0, hqc, fun _ => mul_nonneg hwpos.le (by linarith), ?_⟩
  have : (t : ℝ) * (w * (c - q)) ≤ t * (w * c) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hwpos.le) ht
  nlinarith [mul_nonneg ht hc]

/-- B2. For the infinite constant history `c ≥ 0` and a fixed rate `a ∈ [0, 1)`,
the only consistent `q` is `c`. -/
theorem consistentForever_const_eq (c : ℝ) (hc : 0 ≤ c) {a : ℝ} (ha1 : a < 1) :
    {q | ConsistentForever a (fun _ => c) q} = {c} := by
  ext q
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, consistentForever_iff,
    consistent_const_iff]
  constructor
  · intro h
    obtain ⟨_, hqc, _, _⟩ := h 0
    by_contra hne
    have hlt : q < c := lt_of_le_of_ne hqc hne
    have hx : 0 < (1 - a) * (c - q) := mul_pos (by linarith) (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt (4 / ((1 - a) * (c - q)))
    have := (h n).2.2.2
    rw [div_lt_iff₀ hx] at hn
    linarith
  · rintro rfl t
    simp [hc]

/-- B3. At rate `a = 1`, every `q ∈ [0, c]` is consistent with the infinite
constant history. -/
theorem consistentForever_const_rate_one (c : ℝ) {q : ℝ} (hq : q ∈ Set.Icc 0 c) :
    ConsistentForever 1 (fun _ => c) q := by
  rw [consistentForever_iff]
  intro t
  rw [consistent_const_iff]
  exact ⟨hq.1, hq.2, fun _ => by simp, by simp⟩

/-! ### B5: projection commutes with decreasing intersections of compact fibres -/

/-- B5. If `K t ⊆ X × P` decreases and every fibre `{p | (x, p) ∈ K t}` is
compact (in a Hausdorff `P`), then the intersection of the projections equals
the projection of the intersection. -/
theorem projection_iInter_comm_of_compact_fibres {X P : Type*} [TopologicalSpace P]
    [T2Space P] (K : ℕ → Set (X × P)) (hK : ∀ t, K (t + 1) ⊆ K t)
    (hc : ∀ t x, IsCompact {p | (x, p) ∈ K t}) :
    ⋂ t, Prod.fst '' K t = Prod.fst '' ⋂ t, K t := by
  ext x
  simp only [Set.mem_iInter, Set.mem_image]
  constructor
  · intro h
    have hne : ∀ t, ({p | (x, p) ∈ K t} : Set P).Nonempty := by
      intro t
      obtain ⟨y, hy, rfl⟩ := h t
      exact ⟨y.2, hy⟩
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun t => {p | (x, p) ∈ K t}) (fun t _ hp => hK t hp) hne (hc 0 x)
      (fun t => (hc t x).isClosed)
    exact ⟨(x, p), fun t => Set.mem_iInter.mp hp t, rfl⟩
  · rintro ⟨y, hy, rfl⟩ t
    exact ⟨y, hy t, rfl⟩

/-! ### B4: intersection of projected fields versus projection of the infinite set -/

/-- Pairs `(q, a)` with rate `a ∈ A` consistent with `s 0, …, s t`. -/
def finiteSet (A : Set ℝ) (s : ℕ → ℝ) (t : ℕ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ A ∧ Consistent p.2 s t p.1}

/-- Pairs `(q, a)` with rate `a ∈ A` consistent with the infinite history `s`. -/
def foreverSet (A : Set ℝ) (s : ℕ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ A ∧ ConsistentForever p.2 s p.1}

theorem foreverSet_eq_iInter (A : Set ℝ) (s : ℕ → ℝ) :
    foreverSet A s = ⋂ t, finiteSet A s t := by
  ext p
  simp only [foreverSet, finiteSet, Set.mem_setOf_eq, Set.mem_iInter, consistentForever_iff]
  exact ⟨fun h t => ⟨h.1, h.2 t⟩, fun h => ⟨(h 0).1, fun t => (h t).2⟩⟩

theorem finiteSet_succ_subset (A : Set ℝ) (s : ℕ → ℝ) (t : ℕ) :
    finiteSet A s (t + 1) ⊆ finiteSet A s t :=
  fun _ hp => ⟨hp.1, hp.2.mono (Nat.le_succ t)⟩

theorem isClosed_setOf_consistent (s : ℕ → ℝ) (t : ℕ) (q : ℝ) :
    IsClosed {a : ℝ | Consistent a s t q} := by
  have hset : {a : ℝ | Consistent a s t q} = {_a : ℝ | 0 ≤ q ∧ q ≤ s 0} ∩
      ({a | ∀ k < t, 0 ≤ forcedInput a q s k} ∩
        {a | ∑ k ∈ range t, forcedInput a q s k ≤ 4}) := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, consistent_iff, and_assoc]
  rw [hset]
  refine IsClosed.inter isClosed_const (IsClosed.inter ?_ ?_)
  · simp_rw [Set.setOf_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by unfold forcedInput; fun_prop)
  · exact isClosed_le (by unfold forcedInput; fun_prop) continuous_const

/-- For a compact set of admitted rates, the intersection over horizons of the
projected fields equals the projection of the infinite-horizon set (any readings). -/
theorem iInter_fields_eq_forever_of_isCompact {A : Set ℝ} (hA : IsCompact A) (s : ℕ → ℝ) :
    ⋂ t, Prod.fst '' finiteSet A s t = Prod.fst '' foreverSet A s := by
  rw [foreverSet_eq_iInter]
  refine projection_iInter_comm_of_compact_fibres _ (finiteSet_succ_subset A s) fun t q => ?_
  exact hA.inter_right (isClosed_setOf_consistent s t q)

theorem iInter_fields_const_rates_Ico (c : ℝ) :
    ⋂ t, Prod.fst '' finiteSet (Set.Ico 0 1) (fun _ => c) t = Set.Icc 0 c := by
  ext q
  simp only [Set.mem_iInter, Set.mem_image, finiteSet, Set.mem_setOf_eq, Prod.exists,
    exists_and_right, exists_eq_right, Set.mem_Ico]
  constructor
  · intro h
    obtain ⟨a, _, hc⟩ := h 0
    rw [consistent_const_iff] at hc
    exact ⟨hc.1, hc.2.1⟩
  · intro hq t
    obtain ⟨a, ha0, ha1, hc⟩ := exists_rate_consistent_const c t hq
    exact ⟨a, ⟨ha0, ha1⟩, hc⟩

theorem image_fst_foreverSet_const_Ico (c : ℝ) (hc : 0 ≤ c) :
    Prod.fst '' foreverSet (Set.Ico 0 1) (fun _ => c) = {c} := by
  ext q
  simp only [Set.mem_image, foreverSet, Set.mem_setOf_eq, Prod.exists, exists_and_right,
    exists_eq_right, Set.mem_Ico, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ⟨_, ha1⟩, h⟩
    have := consistentForever_const_eq c hc ha1
    have hq : q ∈ {q | ConsistentForever a (fun _ => c) q} := h
    rw [this] at hq
    exact hq
  · intro hqc
    rw [hqc]
    refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    have hq : c ∈ {q | ConsistentForever 0 (fun _ => c) q} := by
      rw [consistentForever_const_eq c hc (by norm_num : (0 : ℝ) < 1)]; rfl
    exact hq

/-- B4. Constant reading `c > 0`, rates in `[0, 1)`: the intersection over
horizons of the projected fields is `[0, c]`, the projection of the
infinite-horizon set is `{c}`, and these differ. -/
theorem iInter_fields_ne_forever_Ico (c : ℝ) (hc : 0 < c) :
    ⋂ t, Prod.fst '' finiteSet (Set.Ico 0 1) (fun _ => c) t = Set.Icc 0 c ∧
    Prod.fst '' foreverSet (Set.Ico 0 1) (fun _ => c) = {c} ∧
    ⋂ t, Prod.fst '' finiteSet (Set.Ico 0 1) (fun _ => c) t ≠
      Prod.fst '' foreverSet (Set.Ico 0 1) (fun _ => c) := by
  refine ⟨iInter_fields_const_rates_Ico c, image_fst_foreverSet_const_Ico c hc.le, ?_⟩
  rw [iInter_fields_const_rates_Ico, image_fst_foreverSet_const_Ico c hc.le]
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc 0 c := ⟨le_rfl, hc.le⟩
  rw [h, Set.mem_singleton_iff] at h0
  linarith

/-- B4. Constant reading `c ≥ 0`, rates in `[0, 1]`: the intersection over
horizons of the projected fields and the projection of the infinite-horizon
set are both `[0, c]`. -/
theorem iInter_fields_eq_forever_Icc (c : ℝ) :
    ⋂ t, Prod.fst '' finiteSet (Set.Icc 0 1) (fun _ => c) t = Set.Icc 0 c ∧
    Prod.fst '' foreverSet (Set.Icc 0 1) (fun _ => c) = Set.Icc 0 c := by
  have hproj : Prod.fst '' foreverSet (Set.Icc 0 1) (fun _ => c) = Set.Icc 0 c := by
    ext q
    simp only [Set.mem_image, foreverSet, Set.mem_setOf_eq, Prod.exists, exists_and_right,
      exists_eq_right]
    constructor
    · rintro ⟨a, _, h⟩
      have := ((consistent_const_iff a c 0 q).mp ((consistentForever_iff _ _ _).mp h 0))
      exact ⟨this.1, this.2.1⟩
    · intro hq
      exact ⟨1, ⟨by norm_num, le_rfl⟩, consistentForever_const_rate_one c hq⟩
  refine ⟨?_, hproj⟩
  rw [iInter_fields_eq_forever_of_isCompact isCompact_Icc, hproj]

end TwoBranchMeter
