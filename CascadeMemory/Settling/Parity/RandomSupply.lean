import CascadeMemory.Inquiry.Wanted
import CascadeMemory.Settling.Parity.ForcedReadings

/-!
# Parity and OR when the supply is random

Let `m` be the number of relevant unread switches, and let every relevant switch already read be off when the question
is OR.  Within `b` readings, parity and OR both need access to all `m` and `m ≤ b` (`settleable_iff`,
`or_settleable_iff`).

If each test is accessible with chance `p`, independently, either is therefore settleable with chance `p ^ m` when
`m ≤ b`, and never otherwise (`chance_access`).  As `m` grows the chance rises from `ε` to `1` within a distance
`log (1 / ε) / m` of `p = 1` (`one_sub_le_of_le_pow`).

If all tests are accessible and each switch is left unread with chance `r`, independently, parity is settleable with
the chance that at most `b` of the `m` are left unread (`chance_parity_unread`): at distance `δ` from `r = b / m` it is
within `r * (1 - r) / (m * δ ^ 2)` of `0` or `1` (`parity_unread_threshold`).  For OR it depends on the case.  With `w`
of the `m` switches on, one of them is read with chance `1 - r ^ w` and settles OR at once, and otherwise again at most
`b` may be left unread (`chance_or_unread`); with none on, OR has the chance parity has.

`Cascade.Settling.Parity.symmetric_supply_sharp` states the sharp threshold theorem of Friedgut and Kalai (SRC-0315), as
reported by SRC-0339, arXiv 1608.03314v5, Proposition 2.3 (p. 4), without its rate `log (1 / 2ε) / log n`: for an upper
set of sets of tests whose symmetries take any test to any other, the interval of `p` on which its chance lies between
`ε` and `1 - ε` has width at most `δ` once the number of tests exceeds a bound depending only on `ε` and `δ`.
-/

set_option autoImplicit false

namespace Cascade.Settling.Parity

open BlockSensitivity MeasureTheory ProbabilityTheory unitInterval Finset

section

variable {κ : Type}

/-- Is some switch of `S` on? -/
def SomeOn (S : Finset κ) (x : κ → Bool) (b : Bool) : Prop := b = true ↔ ∃ i ∈ S, x i = true

theorem chance_access {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {Γ : Set X} {n : ℕ} {B : Finset ι}
    (h : ∀ A : Set ι, Settleable R t A n Γ ↔ ↑B ⊆ A ∧ B.card ≤ n) (p : I) :
    setBer(Set.univ, p).real {A | Settleable R t A n Γ} = if B.card ≤ n then (p : ℝ) ^ B.card else 0 := by
  split_ifs with hB
  · have e : (fun P : ι → Prop => {i | P i}) ⁻¹' {A | Settleable R t A n Γ} = (B : Set ι).pi fun _ => {True} := by
      ext P; simp [h, hB, Set.subset_def, Set.pi]
    rw [measureReal_def, setBernoulli_apply', e, Measure.infinitePi_pi _ (by simp)]
    simp
  · simp [h, hB]

theorem one_sub_le_of_le_pow {p ε : ℝ} {m : ℕ} (hε : 0 < ε) (hm : m ≠ 0) (hp : 0 ≤ p) (h : ε ≤ p ^ m) :
    1 - p ≤ Real.log (1 / ε) / m := by
  have hm' : (0 : ℝ) < m := by positivity
  have hp' : 0 < p := hp.lt_of_ne (by rintro rfl; simp [hm] at h; linarith)
  have h1 := Real.log_le_log hε h
  rw [Real.log_pow] at h1
  rw [one_div, Real.log_inv, le_div_iff₀ hm']
  nlinarith [Real.log_le_sub_one_of_pos hp']

variable [DecidableEq κ]

theorem or_settleable_iff {S U : Finset κ} {v : κ → Bool} (hv : ∀ i ∈ S \ U, v i = false) (A : Set κ) (n : ℕ) :
    Settleable (SomeOn S) sw A n (live U v) ↔ ↑(S ∩ U) ⊆ A ∧ (S ∩ U).card ≤ n := by
  refine settleable_iff_of_sensitive (fun x hx => ⟨decide (∃ i ∈ S, x i = true), fun x' hx' h => ?_⟩)
    (x := fun i => if i ∈ U then false else v i) (fun i hi => by simp [hi]) fun i hi => ?_
  · have : ∀ i ∈ S, x' i = x i := fun i hi => by
      by_cases hU : i ∈ U
      · exact h i (mem_inter.2 ⟨hi, hU⟩)
      · rw [hx i hU, hx' i hU]
    simp only [SomeOn, decide_eq_true_eq]
    exact exists_congr fun i => and_congr_right fun hi => by rw [this i hi]
  · obtain ⟨hS, hU⟩ := mem_inter.1 hi
    refine ⟨Function.update _ i true, fun k hk => ?_, fun k hk => Function.update_of_ne hk _ _, fun y ⟨h, h'⟩ => ?_⟩
    · rw [Function.update_of_ne (by rintro rfl; exact hk hU)]; simp [sw, hk]
    · obtain ⟨k, hk, hk'⟩ := h.1 (h'.2 ⟨i, hS, by simp⟩)
      by_cases hkU : k ∈ U
      · simp [hkU] at hk'
      · simp [hkU, hv k (mem_sdiff.2 ⟨hk, hkU⟩)] at hk'

theorem chance_contains [Countable κ] {W M : Finset κ} (hW : W ⊆ M) (K : Set ℕ) (r : I) :
    setBer((M : Set κ), r).real {N | ↑W ⊆ N ∧ N.ncard ∈ K} =
      (r : ℝ) ^ W.card * Bin((M \ W).card, r).real {k | W.card + k ∈ K} := by
  classical
  have hd {T : Finset κ} (hT : T ∈ (M \ W).powerset) : Disjoint W T :=
    disjoint_of_subset_right (mem_powerset.1 hT) disjoint_sdiff
  have e : {N : Set κ | N ∈ {N : Set κ | ↑W ⊆ N ∧ N.ncard ∈ K} ∧ N ⊆ ↑M} =
      ⋃ T ∈ (M \ W).powerset.filter fun T => W.card + T.card ∈ K, {((W ∪ T : Finset κ) : Set κ)} := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff, mem_filter, exists_prop]
    constructor
    · rintro ⟨⟨hN, hK⟩, hM⟩
      lift N to Finset κ using M.finite_toSet.subset hM
      have hN := coe_subset.1 hN
      refine ⟨N \ W, ⟨mem_powerset.2 (sdiff_subset_sdiff (coe_subset.1 hM) subset_rfl), ?_⟩,
        by rw [union_sdiff_of_subset hN]⟩
      rwa [card_sdiff_of_subset hN, Nat.add_sub_cancel' (card_le_card hN), ← Set.ncard_coe_finset]
    · rintro ⟨T, ⟨hT, hK⟩, rfl⟩
      refine ⟨⟨by simp, by rwa [Set.ncard_coe_finset, card_union_of_disjoint (hd hT)]⟩, ?_⟩
      exact coe_subset.2 (union_subset hW ((mem_powerset.1 hT).trans sdiff_subset))
  rw [measureReal_def, setBernoulli_apply_eq_apply_subsets, ← measureReal_def, e,
    measureReal_biUnion_finset ?_ (by simp),
    ← integral_indicator_one .of_discrete, integral_binomial, sum_filter, mul_sum]
  · have := sum_powerset_apply_card (x := M \ W) fun k => if W.card + k ∈ K then
      (r : ℝ) ^ (W.card + k) * (1 - r) ^ ((M \ W).card - k) else 0
    rw [show Finset.Iic (M \ W).card = range ((M \ W).card + 1) from (Nat.range_succ_eq_Iic _).symm]
    refine (sum_congr rfl fun T hT => ?_).trans (this.trans (sum_congr rfl fun k _ => ?_))
    · have hs : W ∪ T ⊆ M := union_subset hW ((mem_powerset.1 hT).trans sdiff_subset)
      rw [setBernoulli_real_singleton _ (coe_subset.2 hs) M.finite_toSet, ← coe_sdiff, Set.ncard_coe_finset,
        Set.ncard_coe_finset, card_union_of_disjoint (hd hT), ← _root_.sdiff_sdiff_left,
        card_sdiff_of_subset (mem_powerset.1 hT)]
    · by_cases hk : W.card + k ∈ K <;> simp [Set.indicator, hk, pow_add]; ring
  · intro T hT T' hT' hne
    simp only [Function.onFun, Set.disjoint_singleton, ne_eq, coe_inj]
    refine fun h => hne ?_
    rw [← union_sdiff_cancel_left (hd (mem_filter.1 hT).1), h, union_sdiff_cancel_left (hd (mem_filter.1 hT').1)]

omit [DecidableEq κ] in
theorem map_inter_setBernoulli [Countable κ] (u M : Set κ) (r : I) : setBer(u, r).map (· ∩ M) = setBer(u ∩ M, r) := by
  classical
  have h (i : κ) : (Ber(i ∈ u, False, r)).map (fun P => P ∧ i ∈ M) = Ber(i ∈ u ∩ M, False, r) := by
    rw [bernoulliMeasure_def, Measure.map_add _ _ .of_discrete,
      Measure.map_smul _ .of_discrete, Measure.map_smul _ .of_discrete,
      Measure.map_dirac' .of_discrete, Measure.map_dirac' .of_discrete, bernoulliMeasure_def]
    simp
  rw [setBernoulli_eq_map, setBernoulli_eq_map, Measure.map_map (by fun_prop) (by fun_prop)]
  simp_rw [← h]
  rw [← Measure.infinitePi_map_pi _ fun _ => .of_discrete, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

open Classical in
theorem chance_parity_unread [Fintype κ] (S U : Finset κ) (v : κ → Bool) (b : ℕ) (r : I) :
    setBer((U : Set κ), r).real {N | Settleable (R S) sw Set.univ b (live N.toFinset v)} =
      Bin((S ∩ U).card, r).real (Set.Iic b) := by
  have e : {N : Set κ | Settleable (R S) sw Set.univ b (live N.toFinset v)} =
      (· ∩ (S : Set κ)) ⁻¹' {N | ↑(∅ : Finset κ) ⊆ N ∧ N.ncard ∈ Set.Iic b} := by
    ext N
    simp [settleable_iff, ← Set.ncard_coe_finset, Set.inter_comm]
  rw [e, ← map_measureReal_apply .of_discrete .of_discrete, map_inter_setBernoulli, ← coe_inter, inter_comm U,
    chance_contains (empty_subset _)]
  simp [Set.Iic]

open Classical in
theorem chance_or_unread [Fintype κ] (S U : Finset κ) (v : κ → Bool) (hv : ∀ i ∈ S \ U, v i = false) (b : ℕ) (r : I) :
    let W := S.filter fun i => v i = true
    setBer((U : Set κ), r).real {N | Settleable (SomeOn S) sw Set.univ b (live N.toFinset v)} =
      1 - (r : ℝ) ^ W.card * Bin(((S ∩ U) \ W).card, r).real {k | b < W.card + k} := by
  intro W
  have hW : W ⊆ S ∩ U := fun i hi => by
    obtain ⟨hS, hi⟩ := mem_filter.1 hi
    refine mem_inter.2 ⟨hS, by_contra fun hU => ?_⟩
    simp [hv i (mem_sdiff.2 ⟨hS, hU⟩)] at hi
  have e : {N : Set κ | Settleable (SomeOn S) sw Set.univ b (live N.toFinset v)} =
      ((· ∩ (S : Set κ)) ⁻¹' {N | ↑W ⊆ N ∧ N.ncard ∈ Set.Ioi b})ᶜ := by
    ext N
    have hS : (W : Set κ) ⊆ S := coe_subset.2 (filter_subset _ _)
    by_cases h : (W : Set κ) ⊆ N
    · have hv' : ∀ i ∈ S \ N.toFinset, v i = false := fun i hi => by
        by_contra hi'
        exact (mem_sdiff.1 hi).2 (Set.mem_toFinset.2 (h (by simp [W, (mem_sdiff.1 hi).1, hi'])))
      simp [or_settleable_iff hv', ← Set.ncard_coe_finset, Set.inter_comm, h, hS]
    · obtain ⟨i, hi, hN⟩ := Set.not_subset.1 h
      obtain ⟨hiS, hi⟩ := mem_filter.1 (mem_coe.1 hi)
      refine iff_of_true (settleable_mono _ _ subset_rfl b.zero_le subset_rfl ((settleable_zero_iff ..).2 ⟨true, ?_⟩))
        fun h' => h (h'.1.trans Set.inter_subset_left)
      exact fun x hx => ⟨fun _ => ⟨i, hiS, (hx i (by simpa using hN)).trans hi⟩, fun _ => rfl⟩
  rw [e, probReal_compl_eq_one_sub .of_discrete, ← map_measureReal_apply .of_discrete .of_discrete,
    map_inter_setBernoulli,
    ← coe_inter, inter_comm U, chance_contains hW]
  rfl

end

theorem binomial_deviation {m : ℕ} (hm : m ≠ 0) (r : I) {δ : ℝ} (hδ : 0 < δ) :
    Bin(m, r).real {k | δ ≤ |(r : ℝ) - (k : ℝ) / m|} ≤ (r : ℝ) * (1 - r) / (m * δ ^ 2) := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := Bin(m, r)) (f := fun k : ℕ => (r - (k : ℝ) / m) ^ 2)
    (.of_forall fun _ => sq_nonneg _) (integrable_binomial _) (δ ^ 2)
  have hv := bernstein.variance hm r
  rw [integral_binomial, ← Nat.range_succ_eq_Iic, sum_range] at h
  simp only [bernstein_apply, bernstein.z] at hv
  simp only [smul_eq_mul, mul_comm _ ((_ - _) ^ 2), hv] at h
  have e : {k : ℕ | δ ≤ |(r : ℝ) - (k : ℝ) / m|} = {k : ℕ | δ ^ 2 ≤ ((r : ℝ) - (k : ℝ) / m) ^ 2} := by
    ext k; simp [sq_le_sq, abs_of_pos hδ]
  rw [e, ← div_div, le_div_iff₀ (by positivity), mul_comm]
  exact h

theorem parity_unread_threshold {m b : ℕ} (hm : m ≠ 0) (r : I) {δ : ℝ} (hδ : 0 < δ) :
    ((b : ℝ) / m ≤ r - δ → Bin(m, r).real (Set.Iic b) ≤ (r : ℝ) * (1 - r) / (m * δ ^ 2)) ∧
      (r + δ ≤ (b : ℝ) / m → 1 - (r : ℝ) * (1 - r) / (m * δ ^ 2) ≤ Bin(m, r).real (Set.Iic b)) := by
  have hd := binomial_deviation hm r hδ
  refine ⟨fun h => (measureReal_mono fun k hk => ?_).trans hd, fun h => ?_⟩
  · have : (k : ℝ) / m ≤ b / m := by gcongr; exact hk
    exact (by linarith : δ ≤ r - (k : ℝ) / m).trans (le_abs_self _)
  · have := (measureReal_mono (μ := Bin(m, r)) (s₁ := (Set.Iic b)ᶜ)
        (s₂ := {k | δ ≤ |(r : ℝ) - (k : ℝ) / m|}) fun k hk => ?_).trans hd
    · rw [probReal_compl_eq_one_sub .of_discrete] at this; linarith
    · have : (b : ℝ) / m ≤ k / m := by gcongr; exact (not_le.1 hk).le
      exact (by linarith : δ ≤ -(r - (k : ℝ) / m)).trans (neg_le_abs _)

/-- `𝒰` is an upper set of sets of tests, carried to itself by permutations that take any test to any other. -/
def symmetric_supply_sharp : Cascade.Wanted :=
  ⟨∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ m : ℕ, ∀ (ι : Type) [Fintype ι], m ≤ Fintype.card ι → ∀ 𝒰 : Set (Set ι), IsUpperSet 𝒰 →
    (∀ i j, ∃ e : Equiv.Perm ι, e i = j ∧ ∀ A, e '' A ∈ 𝒰 ↔ A ∈ 𝒰) →
      ∀ p q : I, ε ≤ setBer(Set.univ, p).real 𝒰 → setBer(Set.univ, q).real 𝒰 ≤ 1 - ε → (q : ℝ) - p ≤ δ⟩

end Cascade.Settling.Parity
