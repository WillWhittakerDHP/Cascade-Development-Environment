import CascadeMemory.Balance.RecordedDifferences.WindowFeasibility
import CascadeMemory.Balance.RecordedDifferences.RepeatedContributors

/-!
# The number of branches that a recorded balance forces to contribute throughout

The omitted outflow is passed by `k` branches, a contributing one passing between `a i` and `c i` in interval `i`.
When `0 < a i ≤ c i`, a history with exactly `n i` contributors in interval `i` exists iff the
numbers `n i` meet window inequalities (`exists_card_eq_iff`). For `0 ≤ a i ≤ c i`, the least number of
branches contributing in every interval of `I` is `Q - (|I| - 1) k`, or `0` if that is negative, where `Q` is the
least sum over `I` of numbers meeting them (`isLeast_contributors`). With `a = 0` these are covering constraints.
With positive least shares they also bound the numbers from above (`least_shares_not_covering`), and with different
`c i` their real relaxation can have a smaller optimum (`relaxation_not_integral`).

If each branch keeps one rate throughout `I`, the inequalities do not give the least number, even where such
histories exist (`constant_rates_not_covering`). For such rates with total `η`, and `c` the least cap on `I`, it is
`⌈η / c⌉`, if there are that many branches and `⌈η / c⌉ * a i ≤ η` on `I` (`isLeast_constant_contributors`).
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.RecordedDifferences

section General

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {m k : ℕ} {L U r cap s h a c : ℕ → F}

theorem IsHistory.surplus_le (H : IsHistory m L U r cap s h) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    R r i j + L i - U j ≤ R h i j := by
  linarith [H.diff hij hj, (H.band i (hij.trans hj)).1, (H.band j hj).2]

theorem isHistory_and_le_iff {e : ℕ → F} (he : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ e i) :
    (IsHistory m L U r cap s h ∧ ∀ i, 1 ≤ i → i ≤ m → e i ≤ h i) ↔
      IsHistory m L U (fun i => r i - e i) (fun i => cap i - e i) s (fun i => h i - e i) := by
  refine ⟨fun ⟨H, hh⟩ => ⟨H.band, fun i h1 h2 => ?_⟩,
    fun H => ⟨⟨H.band, fun i h1 h2 => ?_⟩, fun i h1 h2 => by linarith [(H.step i h1 h2).1]⟩⟩
  · obtain ⟨_, _, _⟩ := H.step i h1 h2
    exact ⟨by linarith [hh i h1 h2], by linarith, by linarith⟩
  · obtain ⟨_, _, _⟩ := H.step i h1 h2
    exact ⟨by linarith [he i h1 h2], by linarith, by linarith⟩

/-- A history together with the share `x i j` that branch `j` of `k` passes in interval `i`: at most `c i`, and at
least `a i` if it contributes at all. Shares are otherwise free from interval to interval. If branches may be
replaced between readings, `j` numbers a place and not a branch, and counts of contributors are counts of places. -/
def BranchHistory (m k : ℕ) (L U r a c s h : ℕ → F) (x : ℕ → Fin k → F) : Prop :=
  IsHistory m L U r (fun i => k * c i) s h ∧
    ∀ i ∈ Ioc 0 m, x i ∈ Shares k (c i) (h i) ∧ ∀ j, 0 < x i j → a i ≤ x i j

/-- The numbers `n i ≤ k` of contributors meet the window inequalities: for `i < j`, the surplus
`R r i j + L i - U j` is at most the sum of `n c` over the window and the sum of `n a` is at most
`R r i j + U i - L j`. For `a = 0` the first is a covering constraint and `n` does not enter the second. -/
def CountsFit (m k : ℕ) (L U r a c : ℕ → F) (n : ℕ → ℕ) : Prop :=
  (∀ i ∈ Ioc 0 m, n i ≤ k) ∧
    WindowCondition m L U (fun i => r i - n i * a i) (fun i => n i * (c i - a i))

theorem countsFit_iff (hac : ∀ i ∈ Ioc 0 m, 0 ≤ a i ∧ a i ≤ c i) {n : ℕ → ℕ} :
    CountsFit m k L U r a c n ↔ (∀ i ∈ Ioc 0 m, n i ≤ k) ∧ ∃ s h : ℕ → F,
      IsHistory m L U r (fun i => n i * c i) s h ∧ ∀ i, 1 ≤ i → i ≤ m → n i * a i ≤ h i := by
  have hm : ∀ i, 1 ≤ i → i ≤ m → i ∈ Ioc 0 m := fun i h1 h2 => mem_Ioc.2 ⟨h1, h2⟩
  have e : (fun i => (n i : F) * (c i - a i)) = fun i => n i * c i - n i * a i :=
    funext fun i => mul_sub _ _ _
  refine and_congr_right fun _ => ?_
  rw [← window_feasibility fun i h1 h2 => mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.2 (hac i (hm i h1 h2)).2), e]
  have key := fun s h : ℕ → F => isHistory_and_le_iff (L := L) (U := U) (r := r)
    (cap := fun i => n i * c i) (s := s) (h := h) (e := fun i => n i * a i)
    fun i h1 h2 => mul_nonneg (Nat.cast_nonneg _) (hac i (hm i h1 h2)).1
  constructor
  · rintro ⟨s, h, H⟩
    exact ⟨s, fun i => h i + n i * a i, (key _ _).2 (by simpa using H)⟩
  · rintro ⟨s, h, H⟩
    exact ⟨s, _, (key s h).1 H⟩

theorem BranchHistory.countsFit {x : ℕ → Fin k → F} (hac : ∀ i ∈ Ioc 0 m, 0 ≤ a i ∧ a i ≤ c i)
    (H : BranchHistory m k L U r a c s h x) :
    CountsFit m k L U r a c fun i => #{j | 0 < x i j} := by
  refine (countsFit_iff hac).2 ⟨fun i _ => (card_le_univ _).trans (by simp), s, h, ⟨H.1.band, ?_⟩, ?_⟩
  all_goals
    intro i h1 h2
    obtain ⟨hx, ha⟩ := H.2 i (mem_Ioc.2 ⟨h1, h2⟩)
    have b := card_contributors_bounds hx ha
  · exact ⟨(H.1.step i h1 h2).1, b.2, (H.1.step i h1 h2).2.2⟩
  · exact b.1

theorem CountsFit.exists_branchHistory (hac : ∀ i ∈ Ioc 0 m, 0 ≤ a i ∧ a i ≤ c i) {A : ℕ → Finset (Fin k)}
    (hA : CountsFit m k L U r a c fun i => #(A i)) :
    ∃ (s h : ℕ → F) (x : ℕ → Fin k → F), BranchHistory m k L U r a c s h x ∧
      (∀ i ∈ Ioc 0 m, #(A i) * a i ≤ h i) ∧ ∀ i ∈ Ioc 0 m, ∀ j, 0 < x i j ↔ j ∈ A i ∧ 0 < h i := by
  obtain ⟨hk, s, h, H, hh⟩ := (countsFit_iff hac).1 hA
  have ex : ∀ i, ∃ x : Fin k → F, i ∈ Ioc 0 m → x ∈ Shares k (c i) (h i) ∧
      (∀ j, 0 < x j → a i ≤ x j) ∧ ∀ j, 0 < x j ↔ j ∈ A i ∧ 0 < h i := fun i => by
    by_cases hi : i ∈ Ioc 0 m
    · have hi' := mem_Ioc.1 hi
      have st := H.step i hi'.1 hi'.2
      obtain ⟨x, hx⟩ := equal_shares ((hac i hi).1.trans (hac i hi).2) st.1 (hh i hi'.1 hi'.2) st.2.1
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using ex
  refine ⟨s, h, x, ⟨⟨H.band, fun i h1 h2 => ?_⟩, fun i hi => ⟨(hx i hi).1, (hx i hi).2.1⟩⟩,
    fun i hi => hh i (mem_Ioc.1 hi).1 (mem_Ioc.1 hi).2, fun i hi => (hx i hi).2.2⟩
  have hi : i ∈ Ioc 0 m := mem_Ioc.2 ⟨h1, h2⟩
  obtain ⟨p, q, e⟩ := H.step i h1 h2
  exact ⟨p, q.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk i hi)
    ((hac i hi).1.trans (hac i hi).2)), e⟩

omit [IsStrictOrderedRing F] in
theorem CountsFit.congr {n n' : ℕ → ℕ} (h : CountsFit m k L U r a c n) (e : ∀ i ∈ Ioc 0 m, n i = n' i) :
    CountsFit m k L U r a c n' := by
  have eR : ∀ i j (f : ℕ → ℕ → F), j ≤ m →
      R (fun l => f l (n l)) i j = R (fun l => f l (n' l)) i j := fun i j f hj =>
    sum_congr rfl fun l hl => by
      rw [mem_Ioc] at hl; dsimp only; rw [e l (mem_Ioc.2 ⟨by omega, by omega⟩)]
  refine ⟨fun i hi => e i hi ▸ h.1 i hi, h.2.1, fun i j hij hj => ?_⟩
  have := h.2.2 i j hij hj
  rwa [eR i j (fun l n => r l - n * a l) hj, eR i j (fun l n => n * (c l - a l)) hj] at this

theorem exists_card_eq (n : ℕ → ℕ) (hn : ∀ i ∈ Ioc 0 m, n i ≤ k) :
    ∃ A : ℕ → Finset (Fin k), ∀ i ∈ Ioc 0 m, n i = #(A i) := by
  have : ∀ i, ∃ A : Finset (Fin k), i ∈ Ioc 0 m → n i = #A := fun i => by
    by_cases hi : i ∈ Ioc 0 m
    · obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (by simpa using hn i hi)
      exact ⟨A, fun _ => hA.symm⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose A hA using this
  exact ⟨A, hA⟩

theorem exists_card_eq_iff (hac : ∀ i ∈ Ioc 0 m, 0 < a i ∧ a i ≤ c i) {n : ℕ → ℕ} :
    (∃ (s h : ℕ → F) (x : ℕ → Fin k → F), BranchHistory m k L U r a c s h x ∧
      ∀ i ∈ Ioc 0 m, #{j | 0 < x i j} = n i) ↔ CountsFit m k L U r a c n := by
  have hac' := fun i hi => And.intro (hac i hi).1.le (hac i hi).2
  refine ⟨fun ⟨s, h, x, H, e⟩ => (H.countsFit hac').congr e, fun H => ?_⟩
  obtain ⟨A, hA⟩ := exists_card_eq n H.1
  obtain ⟨s, h, x, H', hle, hx⟩ := (H.congr hA).exists_branchHistory hac'
  refine ⟨s, h, x, H', fun i hi => ?_⟩
  rw [hA i hi]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, hx i hi, and_iff_left_iff_imp]
  exact fun hj => (mul_pos (by exact_mod_cast card_pos.2 ⟨j, hj⟩) (hac i hi).1).trans_le (hle i hi)

theorem isLeast_constant_contributors [FloorRing F] {ι : Type*} {I : Finset ι} (hI : I.Nonempty) {a c : ι → F} {η : F}
    (hc : ∀ i ∈ I, 0 < c i) (hη : 0 ≤ η) (hk : ⌈η / I.inf' hI c⌉₊ ≤ k) (ha : ∀ i ∈ I, ⌈η / I.inf' hI c⌉₊ * a i ≤ η) :
    IsLeast {t | ∃ x : Fin k → F, (∀ i ∈ I, x ∈ Shares k (c i) η ∧ ∀ j, 0 < x j → a i ≤ x j) ∧ #{j | 0 < x j} = t}
      ⌈η / I.inf' hI c⌉₊ := by
  obtain ⟨i₀, hi₀, e⟩ := I.exists_mem_eq_inf' hI c
  have h0 : 0 < I.inf' hI c := e ▸ hc i₀ hi₀
  have lower : ∀ x : Fin k → F, (∀ i ∈ I, x ∈ Shares k (c i) η ∧ ∀ j, 0 < x j → a i ≤ x j) →
      ⌈η / I.inf' hI c⌉₊ ≤ #{j | 0 < x j} := fun x hx => by
    rw [Nat.ceil_le, div_le_iff₀ h0, e]
    exact (card_contributors_bounds (hx i₀ hi₀).1 (hx i₀ hi₀).2).2
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n := ⌈η / I.inf' hI c⌉₊)
    (by simpa using hk)
  obtain ⟨j₀, hj₀, e'⟩ := I.exists_mem_eq_sup' hI a
  obtain ⟨x, hx, hxa, hxS⟩ := equal_shares (a := I.sup' hI a) (S := S) h0.le hη (by rw [hS, e']; exact ha j₀ hj₀)
    (by rw [hS, ← div_le_iff₀ h0]; exact Nat.le_ceil _)
  have hx' : ∀ i ∈ I, x ∈ Shares k (c i) η ∧ ∀ j, 0 < x j → a i ≤ x j := fun i hi =>
    ⟨⟨fun j => ⟨(hx.1 j).1, (hx.1 j).2.trans (I.inf'_le c hi)⟩, hx.2⟩, fun j hj => (I.le_sup' a hi).trans (hxa j hj)⟩
  refine ⟨⟨x, hx', le_antisymm ?_ (lower x hx')⟩, fun t ⟨y, hy, e⟩ => e ▸ lower y hy⟩
  exact hS ▸ card_le_card fun j hj => ((hxS j).1 (mem_filter.1 hj).2).1

theorem isLeast_contributors (hac : ∀ i ∈ Ioc 0 m, 0 ≤ a i ∧ a i ≤ c i) {I : Finset ℕ}
    (hI : I ⊆ Ioc 0 m) {Q : ℕ}
    (hQ : IsLeast {N | ∃ n, CountsFit m k L U r a c n ∧ ∑ i ∈ I, n i = N} Q) :
    IsLeast {t | ∃ (s h : ℕ → F) (x : ℕ → Fin k → F), BranchHistory m k L U r a c s h x ∧
      #{j | ∀ i ∈ I, 0 < x i j} = t} (Q + k - #I * k) := by
  have lower : ∀ (s h : ℕ → F) (x : ℕ → Fin k → F), BranchHistory m k L U r a c s h x →
      Q + k - #I * k ≤ #{j | ∀ i ∈ I, 0 < x i j} := fun s h x H => by
    have h1 := hQ.2 ⟨_, H.countsFit hac, rfl⟩
    have h2 := card_inf_ge I fun i => ({j | 0 < x i j} : Finset (Fin k))
    have e : (I.inf fun i => ({j | 0 < x i j} : Finset (Fin k))) =
        ({j | ∀ i ∈ I, 0 < x i j} : Finset (Fin k)) := by
      ext j; simp [mem_inf]
    rw [e, sub_mul, one_mul] at h2
    zify at h1
    have : (Q : ℤ) + k ≤ #{j | ∀ i ∈ I, 0 < x i j} + #I * k := by linarith
    rw [Nat.sub_le_iff_le_add]
    exact_mod_cast this
  obtain ⟨⟨n, hn, hs⟩, -⟩ := hQ
  obtain ⟨A₀, hA₀⟩ := exists_card_eq n hn.1
  obtain ⟨B, hB, e⟩ := exists_sharp_inter I n fun i hi => hn.1 i (hI hi)
  obtain ⟨s, h, x, H, -, hx⟩ := (hn.congr (n' := fun i => #(if i ∈ I then B i else A₀ i)) fun i hi => by
    split_ifs with h
    exacts [(hB i h).symm, hA₀ i hi]).exists_branchHistory hac
  refine ⟨⟨s, h, x, H, le_antisymm ?_ (lower s h x H)⟩, fun t ⟨s, h, x, H, e⟩ => e ▸ lower s h x H⟩
  rw [← hs, ← e]
  exact card_le_card fun j hj => mem_inf.2 fun i hi => by
    simpa [hi] using ((hx i (hI hi) j).1 ((mem_filter.1 hj).2 i hi)).1

end General

/-! ### Counterexamples, and the tank record -/

theorem least_shares_not_covering :
    CountsFit 1 2 (fun _ => 0) (fun _ => 0) (fun _ => (1 : ℚ)) (fun _ => 1) (fun _ => 1) (fun _ => 1) ∧
      ¬ CountsFit 1 2 (fun _ => 0) (fun _ => 0) (fun _ => (1 : ℚ)) (fun _ => 1) (fun _ => 1) fun _ => 2 := by
  refine ⟨⟨fun _ _ => by norm_num, fun _ _ => le_rfl, fun i j hij hj => ?_⟩, fun h => ?_⟩
  · simp [R]
  · have := (h.2.2 0 1 (by norm_num) le_rfl).1
    norm_num [R] at this

theorem constant_rates_not_covering :
    IsLeast {t | ∃ (s h : ℕ → ℚ) (x : ℕ → Fin 2 → ℚ),
      BranchHistory 2 2 (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1) s h x ∧
        #{j | ∀ i ∈ ({1, 2} : Finset ℕ), 0 < x i j} = t} 0 ∧
    IsLeast {t | ∃ (s h : ℕ → ℚ) (x : ℕ → Fin 2 → ℚ),
      BranchHistory 2 2 (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1) s h x ∧
        x 1 = x 2 ∧ #{j | ∀ i ∈ ({1, 2} : Finset ℕ), 0 < x i j} = t} 1 := by
  have mk : ∀ x : ℕ → Fin 2 → ℚ, (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) → (∀ i, ∑ j, x i j = 1) →
      BranchHistory 2 2 (fun _ => 0) (fun _ => 0) (fun _ => (1 : ℚ)) (fun _ => 0) (fun _ => 1)
        (fun _ => 0) (fun _ => 1) x := fun x h1 h2 =>
    ⟨⟨fun _ _ => by simp, fun _ _ _ => by norm_num⟩, fun i _ => ⟨⟨h1 i, h2 i⟩, fun _ h => h.le⟩⟩
  refine ⟨⟨⟨_, _, fun i j => if (i = 1 ↔ j = 0) then 1 else 0, mk _ (fun i j => ?_) (fun i => ?_), ?_⟩,
    fun _ _ => Nat.zero_le _⟩, ⟨_, _, fun _ j => if j = 0 then 1 else 0, mk _ (fun i j => ?_) (fun i => ?_), rfl, ?_⟩,
    ?_⟩
  · split_ifs <;> norm_num
  · by_cases h : i = 1 <;> simp [h]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro j _ h
    have h1 := h 1 (by simp)
    have h2 := h 2 (by simp)
    fin_cases j <;> simp at h1 h2
  · split_ifs <;> norm_num
  · simp
  · rw [card_eq_one]
    exact ⟨0, by ext j; fin_cases j <;> simp⟩
  · rintro t ⟨s, h, x, H, e, rfl⟩
    have s1 := (H.2 1 (by simp)).1
    have t1 := (H.1.step 1 le_rfl (by norm_num)).2.2
    have b0 := H.1.band 0 (by norm_num)
    have b1 := H.1.band 1 (by norm_num)
    norm_num at t1 b0 b1
    have : 0 < ∑ j, x 1 j := by rw [s1.2]; linarith
    obtain ⟨j, _, hj⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℚ)) (g := x 1) (by simpa using this)
    exact card_pos.2 ⟨j, by simp [← e, hj]⟩

theorem relaxation_not_integral :
    let U : ℕ → ℚ := fun i => if i = 1 then 10 else 0
    let r : ℕ → ℚ := fun i => if i = 1 then 4 else 0
    let c : ℕ → ℚ := fun i => if i = 1 then 2 else 3
    IsLeast {N | ∃ n, CountsFit 2 2 (fun _ => 0) U r (fun _ => 0) c n ∧ ∑ i ∈ Ioc 0 2, n i = N} 2 ∧
      ∃ q : ℕ → ℚ, (∀ i, 0 ≤ q i ∧ q i ≤ 2) ∧ WindowCondition 2 (fun _ => 0) U r (fun i => q i * c i) ∧
        ∑ i ∈ Ioc 0 2, q i = 4 / 3 := by
  intro U r c
  refine ⟨⟨⟨fun i => if i = 1 then 0 else 2, ⟨fun i _ => ?_, fun i _ => ?_, fun i j hij hj => ?_⟩, rfl⟩, ?_⟩,
    fun i => if i = 1 then 0 else 4 / 3, fun i => ?_, ⟨fun i _ => ?_, fun i j hij hj => ?_⟩, ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp only [U]; split_ifs <;> norm_num
  · interval_cases j <;> interval_cases i <;> norm_num [R, sum_Ioc_succ_top, U, r, c]
  · rintro N ⟨n, h, rfl⟩
    have := (h.2.2 0 2 (by norm_num) le_rfl).2
    norm_num [R, sum_Ioc_succ_top, U, r, c] at this
    norm_num [sum_Ioc_succ_top]
    have : 4 ≤ n 1 * 2 + n 2 * 3 := by exact_mod_cast this
    omega
  · dsimp only; split_ifs <;> norm_num
  · simp only [U]; split_ifs <;> norm_num
  · interval_cases j <;> interval_cases i <;> norm_num [R, sum_Ioc_succ_top, U, r, c]
  · norm_num [sum_Ioc_succ_top]

namespace Examples.FourIntervals

theorem countsFit_two_branches (p : ℕ) (hp : p = 1 ∨ p = 2) :
    CountsFit 4 2 La Ua r (fun _ => 0) (fun _ => 1 / 3) fun i => if i = 2 then p else 3 - p := by
  refine ⟨fun i _ => by dsimp only; split_ifs <;> omega, fun i _ => ?_, fun i j hij hj => ?_⟩
  · simp only [La, Ua]; split_ifs <;> norm_num
  · rcases hp with rfl | rfl <;> interval_cases j <;> interval_cases i <;>
      norm_num [R, sum_Ioc_succ_top, La, Ua, r]

theorem isLeast_counts_two_branches :
    IsLeast {N | ∃ n, CountsFit 4 2 La Ua r (fun _ => 0) (fun _ => 1 / 3) n ∧ ∑ i ∈ {2, 3}, n i = N} 3 := by
  refine ⟨⟨_, countsFit_two_branches 1 (.inl rfl), by simp⟩, ?_⟩
  rintro N ⟨n, h, rfl⟩
  have := (h.2.2 1 3 (by norm_num) (by norm_num)).2
  norm_num [R, sum_Ioc_succ_top, La, Ua, r] at this
  rw [sum_pair (by norm_num)]
  have : (3 : ℚ) ≤ n 2 + n 3 := by linarith
  exact_mod_cast this

theorem isLeast_repeated_two_branches :
    IsLeast {t | ∃ s h x, BranchHistory 4 2 La Ua r (fun _ => 0) (fun _ => 1 / 3) s h x ∧
      #{j | ∀ i ∈ ({2, 3} : Finset ℕ), 0 < x i j} = t} 1 :=
  isLeast_contributors (fun _ _ => by norm_num) (by decide) isLeast_counts_two_branches

end Examples.FourIntervals

end Cascade.Balance.RecordedDifferences
