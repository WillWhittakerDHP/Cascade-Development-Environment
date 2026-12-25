import CascadeMemory.Balance.Meter.Basic
import CascadeMemory.Inquiry.Horizons.IntersectionImages

/-!
# The two-branch meter when the rate is open

After `t ≥ 1` steps a known rate `a < 1` leaves a field of width at most `4 / ((1 - a) t)`
(`field_subset_Icc_of_rate_lt_one`), and rate `1` never narrows it while it is nonempty (`field_rate_one`). For a
nonempty set of rates up to `1` and a positive constant record, the finite fields determine what the infinite record
determines exactly when the admitted rates do not approach `1` without containing it
(`iInter_fields_const_eq_forever_iff`). For a constant `c > 0` and the rates `[0, 1)`, the finite fields intersect in
`[0, c]` and the infinite record leaves only `c`; for the rates `[0, 1]`, both give `[0, c]`.
At each fixed rate in `[0, 1)` the readings of a consistent infinite record converge to the constant
(`ConsistentForever.tendsto`), at no speed uniform in the rate (`no_uniform_convergence_date`).
-/

set_option autoImplicit false

open Finset Filter Topology

namespace Cascade.Balance.Meter

theorem Produces.branch_nonneg {a q : ℝ} {s b u : ℕ → ℝ} {t : ℕ} (h : Produces a q s b u t)
    (ha : 0 ≤ a) (hb : 0 ≤ b 0) (hu : ∀ k < t, 0 ≤ u k) : ∀ k ≤ t, 0 ≤ b k := by
  intro k
  induction k with
  | zero => exact fun _ => hb
  | succ k ih =>
    intro hk
    rw [h.2 k hk]
    exact add_nonneg (mul_nonneg ha (ih (by omega))) (hu k hk)

/-! ## Known rate -/

theorem field_subset_Icc_of_rate_lt_one {a : ℝ} (ha : a < 1) (s : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    field a s t ⊆ Set.Icc
      ((∑ k ∈ range t, (s (k + 1) - a * s k)) / ((1 - a) * t) - 4 / ((1 - a) * t))
      ((∑ k ∈ range t, (s (k + 1) - a * s k)) / ((1 - a) * t)) := by
  intro q hq
  have hpos : 0 < (1 - a) * t := mul_pos (by linarith) (by exact_mod_cast ht)
  obtain ⟨-, -, h3, h4⟩ := (consistent_iff a s t q).1 hq
  have h5 := Finset.sum_nonneg fun k hk => h3 k (Finset.mem_range.1 hk)
  rw [sum_forcedInput] at h4 h5
  constructor
  · rw [← sub_div, div_le_iff₀ hpos]; linarith
  · rw [le_div_iff₀ hpos]; linarith

theorem field_const_eq_Icc {a : ℝ} (ha : a < 1) (c : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    field a (fun _ => c) t = Set.Icc (max 0 (c - 4 / ((1 - a) * t))) c := by
  have hpos : 0 < (1 - a) * t := mul_pos (by linarith) (by exact_mod_cast ht)
  ext q
  simp only [field, Set.mem_setOf_eq, consistent_const_iff, Set.mem_Icc, max_le_iff]
  have key : t * ((1 - a) * (c - q)) ≤ 4 ↔ c - 4 / ((1 - a) * t) ≤ q := by
    rw [sub_le_comm, le_div_iff₀ hpos]
    constructor <;> intro h <;> linarith
  rw [key]
  constructor
  · rintro ⟨h1, h2, -, h4⟩; exact ⟨⟨h1, h4⟩, h2⟩
  · rintro ⟨⟨h1, h4⟩, h2⟩
    exact ⟨h1, h2, fun _ => mul_nonneg (by linarith) (by linarith), h4⟩

theorem field_rate_one {s : ℕ → ℝ} {t : ℕ} (h : (field 1 s t).Nonempty) :
    field 1 s t = Set.Icc 0 (s 0) := by
  have hf : ∀ q q' k, forcedInput 1 q s k = forcedInput 1 q' s k := by
    intro q q' k; unfold forcedInput; ring
  obtain ⟨p, hp⟩ := h
  obtain ⟨-, -, h3, h4⟩ := (consistent_iff 1 s t p).1 hp
  ext q
  simp only [field, Set.mem_setOf_eq, consistent_iff, Set.mem_Icc]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun k hk => hf p q k ▸ h3 k hk, ?_⟩⟩
  rwa [Finset.sum_congr rfl fun k _ => hf q p k]

theorem consistentForever_subsingleton {a : ℝ} (ha : a < 1) (s : ℕ → ℝ) :
    {q | ConsistentForever a s q}.Subsingleton := by
  have key : ∀ p q, ConsistentForever a s p → ConsistentForever a s q → p ≤ q := by
    intro p q hp hq
    by_contra hlt
    have hx : 0 < (1 - a) * (p - q) := mul_pos (by linarith) (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt (4 / ((1 - a) * (p - q)))
    have h0 : 0 < 4 / ((1 - a) * (p - q)) := by positivity
    have hn0 : (0 : ℝ) < n := h0.trans hn
    have hn1 : 1 ≤ n := by exact_mod_cast hn0
    have hpos : 0 < (1 - a) * n := mul_pos (by linarith) hn0
    have h1 := (field_subset_Icc_of_rate_lt_one ha s hn1 ((consistentForever_iff a s p).1 hp n)).2
    have h2 := (field_subset_Icc_of_rate_lt_one ha s hn1 ((consistentForever_iff a s q).1 hq n)).1
    have h3 : p - q ≤ 4 / ((1 - a) * n) := by linarith
    rw [le_div_iff₀ hpos] at h3
    rw [div_lt_iff₀ hx] at hn
    linarith
  exact fun p hp q hq => le_antisymm (key p q hp hq) (key q p hq hp)

/-! ## Convergence at a fixed rate -/

theorem tendsto_zero_of_bounded_inputs {a B : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {b u : ℕ → ℝ}
    (hb : 0 ≤ b 0) (hu : ∀ k, 0 ≤ u k) (hB : ∀ t, ∑ k ∈ range t, u k ≤ B)
    (h : ∀ k, b (k + 1) = a * b k + u k) : Tendsto b atTop (𝓝 0) := by
  have hb' : ∀ k, 0 ≤ b k := by
    intro k
    induction k with
    | zero => exact hb
    | succ k ih => rw [h]; exact add_nonneg (mul_nonneg ha0 ih) (hu k)
  have hs : ∀ n, (1 - a) * ∑ k ∈ range n, b k + b n = b 0 + ∑ k ∈ range n, u k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, h]; linarith
  refine (summable_of_sum_range_le (c := (b 0 + B) / (1 - a)) hb' fun n => ?_).tendsto_atTop_zero
  rw [le_div_iff₀ (by linarith)]
  linarith [hs n, hB n, hb' n]

theorem ConsistentForever.tendsto {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {s : ℕ → ℝ} {q : ℝ}
    (h : ConsistentForever a s q) : Tendsto s atTop (𝓝 q) := by
  obtain ⟨-, b, u, hb, hu, hB, hs, hr⟩ := h
  rw [funext hs]
  simpa using (tendsto_zero_of_bounded_inputs ha0 ha1 hb hu hB hr).const_add q

theorem no_uniform_convergence_date (N : ℕ) {ε : ℝ} (hε : ε < 1) :
    ∃ a ∈ Set.Ico (0 : ℝ) 1, ∃ s : ℕ → ℝ, s 0 = 1 ∧ ConsistentForever a s 0 ∧ ε < s N := by
  have hc : Tendsto (fun a : ℝ => a ^ N) (𝓝[<] 1) (𝓝 1) := by
    simpa using ((continuous_pow N).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  obtain ⟨a, h1, h2⟩ := ((hc.eventually (lt_mem_nhds hε)).and
    (Ico_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  exact ⟨a, h2, fun k => a ^ k, pow_zero a, ⟨le_rfl, fun k => a ^ k, fun _ => 0, by simp, by simp,
    by simp, by simp, fun k => by simp [pow_succ, mul_comm]⟩, h1⟩

/-! ## Open rate, constant record -/

theorem rates_const_eq_Ico {c q : ℝ} (hq : 0 ≤ q) (hqc : q < c) {t : ℕ} (ht : 1 ≤ t) :
    {a | a ∈ Set.Ico (0 : ℝ) 1 ∧ Consistent a (fun _ => c) t q} =
      Set.Ico (max 0 (1 - 4 / (t * (c - q)))) 1 := by
  have hpos : 0 < t * (c - q) := mul_pos (by exact_mod_cast ht) (by linarith)
  ext a
  simp only [Set.mem_setOf_eq, consistent_const_iff, Set.mem_Ico, max_le_iff]
  have key : t * ((1 - a) * (c - q)) ≤ 4 ↔ 1 - 4 / (t * (c - q)) ≤ a := by
    rw [sub_le_comm, le_div_iff₀ hpos]
    constructor <;> intro h <;> linarith
  rw [key]
  constructor
  · rintro ⟨⟨h1, h2⟩, -, -, -, h4⟩; exact ⟨⟨h1, h4⟩, h2⟩
  · rintro ⟨⟨h1, h4⟩, h2⟩
    exact ⟨⟨h1, h2⟩, hq, hqc.le, fun _ => mul_nonneg (by linarith) (by linarith), h4⟩

theorem rates_const_decrease_to_empty {c q : ℝ} (hq : 0 ≤ q) (hqc : q < c) :
    let F : ℕ → Set ℝ := fun t => {a | a ∈ Set.Ico (0 : ℝ) 1 ∧ Consistent a (fun _ => c) t q}
    Antitone F ∧ (∀ t, (F t).Nonempty) ∧ (∀ t, ¬ IsCompact (F t)) ∧ ⋂ t, F t = ∅ := by
  intro F
  have hanti : Antitone F := fun _ _ h _ ha => ⟨ha.1, ha.2.mono h⟩
  have hne : ∀ t, (F t).Nonempty := fun t => by
    refine Set.Nonempty.mono (hanti t.le_succ) ?_
    have : 0 < ((t + 1 : ℕ) : ℝ) * (c - q) := mul_pos (by positivity) (sub_pos.2 hqc)
    simp only [F, rates_const_eq_Ico hq hqc t.succ_pos, Set.nonempty_Ico]
    exact max_lt one_pos (sub_lt_self _ (by positivity))
  have hempty : ⋂ t, F t = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun a ha => ?_
    rw [Set.mem_iInter] at ha
    have h : q ∈ {q | ConsistentForever a (fun _ => c) q} :=
      (consistentForever_iff _ _ _).2 fun t => (ha t).2
    rw [consistentForever_const_eq c (hq.trans hqc.le) (ha 0).1.2] at h
    exact hqc.ne h
  refine ⟨hanti, hne, fun t hc => ?_, hempty⟩
  have hF : F t = {a | a ∈ Set.Ico (0 : ℝ) 1 ∧ Consistent a (fun _ => c) t q} := rfl
  -- a compact set of rates has a greatest one, and any rate between it and `1` is also admitted
  obtain ⟨m, hm, hmax⟩ := hc.exists_isGreatest (hne t)
  have hm' := (consistent_const_iff _ _ _ _).1 hm.2
  have hm1 := hm.1.2
  have hm0 := hm.1.1
  have : (m + 1) / 2 ∈ F t := by
    refine ⟨⟨by linarith, by linarith⟩, (consistent_const_iff _ _ _ _).2 ⟨hq, hqc.le,
      fun _ => mul_nonneg (by linarith) (by linarith), le_trans ?_ hm'.2.2.2⟩⟩
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (Nat.cast_nonneg t)
  linarith [hmax this]

theorem fields_const_subset_of_rate_le {A : Set ℝ} {r : ℝ} (hr : r < 1) (hA : ∀ a ∈ A, a ≤ r)
    (c : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    Prod.fst '' finiteSet A (fun _ => c) t ⊆ Set.Icc (c - 4 / ((1 - r) * t)) c := by
  rintro _ ⟨⟨q, a⟩, ⟨ha, h⟩, rfl⟩
  have har := hA a ha
  have h' : q ∈ field a (fun _ => c) t := h
  rw [field_const_eq_Icc (by linarith) c ht] at h'
  refine ⟨le_trans ?_ ((le_max_right _ _).trans h'.1), h'.2⟩
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h1 : 0 < (1 - r) * t := mul_pos (by linarith) ht'
  have : 4 / ((1 - a) * t) ≤ 4 / ((1 - r) * t) :=
    div_le_div_of_nonneg_left (by norm_num) h1 (mul_le_mul_of_nonneg_right (by linarith) ht'.le)
  linarith

theorem iInter_fields_const_of_one_mem_closure {A : Set ℝ} (hA : ∀ a ∈ A, a ≤ 1)
    (h1 : 1 ∈ closure A) (c : ℝ) :
    ⋂ t, Prod.fst '' finiteSet A (fun _ => c) t = Set.Icc 0 c := by
  ext q
  rw [Set.mem_iInter]
  constructor
  · intro h
    obtain ⟨⟨_, a⟩, ⟨-, h0⟩, rfl⟩ := h 0
    have := (consistent_const_iff _ _ _ _).1 h0
    exact ⟨this.1, this.2.1⟩
  · rintro ⟨hq, hqc⟩ t
    have hT : 0 < t * (c - q) + 1 := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (sub_nonneg.2 hqc); linarith
    obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 h1 (4 / (t * (c - q) + 1)) (by positivity)
    have ha1 := hA a ha
    rw [Real.dist_eq, abs_of_nonneg (by linarith), lt_div_iff₀ hT] at hd
    refine ⟨(q, a), ⟨ha, (consistent_const_iff _ _ _ _).2 ⟨hq, hqc,
      fun _ => mul_nonneg (by linarith) (by linarith), ?_⟩⟩, rfl⟩
    linarith

theorem iInter_fields_const_of_one_notMem_closure {A : Set ℝ} (hA : ∀ a ∈ A, a ≤ 1)
    (hne : A.Nonempty) (h1 : 1 ∉ closure A) {c : ℝ} (hc : 0 ≤ c) :
    ⋂ t, Prod.fst '' finiteSet A (fun _ => c) t = {c} := by
  obtain ⟨ε, hε, h⟩ : ∃ ε > 0, ∀ a ∈ A, ε ≤ dist 1 a := by
    simpa [Metric.mem_closure_iff] using h1
  have hr : ∀ a ∈ A, a ≤ 1 - ε := fun a ha => by
    have := h a ha
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hA a ha])] at this
    linarith
  ext q
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hq
    have hqc : q ≤ c := (fields_const_subset_of_rate_le (by linarith) hr c le_rfl (hq 1)).2
    by_contra hlt
    have hx : 0 < ε * (c - q) := mul_pos hε (sub_pos.2 (lt_of_le_of_ne hqc hlt))
    obtain ⟨n, hn⟩ := exists_nat_gt (4 / (ε * (c - q)))
    have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
    have := (fields_const_subset_of_rate_le (by linarith) hr c (by exact_mod_cast hn0) (hq n)).1
    rw [sub_le_comm, le_div_iff₀ (by simpa using mul_pos hε hn0)] at this
    rw [div_lt_iff₀ hx] at hn
    linarith
  · rintro rfl t
    obtain ⟨a, ha⟩ := hne
    exact ⟨(q, a), ⟨ha, (consistent_const_iff _ _ _ _).2 ⟨hc, le_rfl, by simp, by simp⟩⟩, rfl⟩

theorem fields_const_forever {A : Set ℝ} (hA : ∀ a ∈ A, a ≤ 1) (hne : A.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) [Decidable (1 ∈ A)] :
    Prod.fst '' foreverSet A (fun _ => c) = if 1 ∈ A then Set.Icc 0 c else {c} := by
  split_ifs with h1
  · refine Set.Subset.antisymm ?_ fun q hq => ⟨(q, 1), ⟨h1, consistentForever_const_rate_one c hq⟩, rfl⟩
    rintro _ ⟨⟨q, a⟩, ⟨-, h⟩, rfl⟩
    have := (consistent_const_iff _ _ _ _).1 ((consistentForever_iff _ _ _).1 h 0)
    exact ⟨this.1, this.2.1⟩
  · have key : ∀ a ∈ A, {q | ConsistentForever a (fun _ => c) q} = {c} := fun a ha =>
      consistentForever_const_eq c hc (lt_of_le_of_ne (hA a ha) fun h => h1 (h ▸ ha))
    ext q
    constructor
    · rintro ⟨⟨q, a⟩, ⟨ha, h⟩, rfl⟩
      exact (key a ha).subset h
    · rintro rfl
      obtain ⟨a, ha⟩ := hne
      exact ⟨(q, a), ⟨ha, (key a ha).superset rfl⟩, rfl⟩

theorem iInter_fields_const_eq_forever_iff {A : Set ℝ} (hA : ∀ a ∈ A, a ≤ 1) (hne : A.Nonempty)
    {c : ℝ} (hc : 0 < c) :
    ⋂ t, Prod.fst '' finiteSet A (fun _ => c) t = Prod.fst '' foreverSet A (fun _ => c) ↔
      (1 ∈ closure A → 1 ∈ A) := by
  classical
  rw [fields_const_forever hA hne hc.le]
  by_cases h1 : 1 ∈ closure A
  · rw [iInter_fields_const_of_one_mem_closure hA h1]
    by_cases h : 1 ∈ A
    · simp [h]
    · simp only [h, if_false, h1, true_imp_iff, iff_false]
      intro e
      exact hc.ne (e.subset (⟨le_rfl, hc.le⟩ : (0 : ℝ) ∈ Set.Icc 0 c))
  · rw [iInter_fields_const_of_one_notMem_closure hA hne h1 hc.le,
      if_neg fun h => h1 (subset_closure h)]
    simp [h1]

/-! ## Open claims over compact rates -/

theorem isCompact_finiteSet {A : Set ℝ} (hA : IsCompact A) (s : ℕ → ℝ) (t : ℕ) :
    IsCompact (finiteSet A s t) := by
  have hf : ∀ k, Continuous fun p : ℝ × ℝ => forcedInput p.2 p.1 s k := fun k => by
    unfold forcedInput; fun_prop
  have h : finiteSet A s t = (Set.Icc 0 (s 0) ×ˢ A) ∩
      ({p | ∀ k < t, 0 ≤ forcedInput p.2 p.1 s k} ∩
        {p | ∑ k ∈ range t, forcedInput p.2 p.1 s k ≤ 4}) := by
    ext p
    simp only [finiteSet, consistent_iff, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_Icc]
    tauto
  rw [h]
  refine (isCompact_Icc.prod hA).inter_right (IsClosed.inter ?_ ?_)
  · simp_rw [Set.setOf_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_le continuous_const (hf k)
  · exact isClosed_le (by fun_prop) continuous_const

theorem fields_forever_subset_iff {A : Set ℝ} (hA : IsCompact A) (s : ℕ → ℝ) {C : Set ℝ}
    (hC : IsOpen C) : Prod.fst '' foreverSet A s ⊆ C ↔ ∃ t, Prod.fst '' finiteSet A s t ⊆ C := by
  rw [foreverSet_eq_iInter]
  exact Inquiry.Horizons.IntersectionImages.image_iInter_subset_iff_of_isCompact
    (antitone_nat_of_succ_le (finiteSet_succ_subset A s)).directed_ge
    (isCompact_finiteSet hA s) (fun t => (isCompact_finiteSet hA s t).isClosed) continuous_fst hC

end Cascade.Balance.Meter
