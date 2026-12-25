import CascadeMemory.Balance.Meter.Basic

/-!
# Several linear budgets on the inputs at a known rate

The two-branch meter whose inputs obey a family of linear constraints. The field of the constant, the current
reading and one residual per constraint, affine in the constant, fix the field after every continuation
(`linearField_add_eq`). At a nonzero rate and for a nonempty field they are the least such record when each constraint
is at some later date the only one with a positive coefficient (`linearField_continued_eq_iff`). They need not be the
least otherwise: the residual of a constraint that another implies does not show in the field
(`implied_constraint_residual_unseen`). If each constraint is isolated in that way among the next `M` dates, and `M` is
at least `1`, then equal fields under all continuations of at most `M` further readings give the same record
(`same_record_of_le`) and so equal fields under every continuation (`linearField_continued_iff_of_le`). The meter with one summed budget is the case of one constraint
(`field_eq_linearField`).
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.Meter

variable {J : Type*}

/-- The constants consistent with `s 0, …, s t` at rate `a` when the nonnegative inputs satisfy
`∑ k < n, c j k * u k ≤ B j` for every constraint `j` at every date `n ≤ t`. -/
def linearField (a : ℝ) (c : J → ℕ → ℝ) (B : J → ℝ) (s : ℕ → ℝ) (t : ℕ) : Set ℝ :=
  {q | 0 ≤ q ∧ ∃ b u : ℕ → ℝ, 0 ≤ b 0 ∧ (∀ k < t, 0 ≤ u k) ∧
    (∀ j, ∀ n ≤ t, ∑ k ∈ range n, c j k * u k ≤ B j) ∧ Produces a q s b u t}

/-- What constraint `j` leaves unspent after `s 0, …, s t` if the constant is `q`. -/
def linearResidual (a : ℝ) (c : J → ℕ → ℝ) (B : J → ℝ) (s : ℕ → ℝ) (t : ℕ) (j : J) (q : ℝ) : ℝ :=
  B j - ∑ k ∈ range t, c j k * forcedInput a q s k

theorem linearResidual_eq_affine (a : ℝ) (c : J → ℕ → ℝ) (B : J → ℝ) (s : ℕ → ℝ) (t : ℕ) (j : J)
    (q : ℝ) : linearResidual a c B s t j q =
      (B j - ∑ k ∈ range t, c j k * (s (k + 1) - a * s k)) + ((1 - a) * ∑ k ∈ range t, c j k) * q := by
  rw [linearResidual, mul_assoc, Finset.sum_mul, Finset.mul_sum, sub_add, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by unfold forcedInput; ring

theorem mem_linearField_iff {a : ℝ} {c : J → ℕ → ℝ} {B : J → ℝ} {s : ℕ → ℝ} {t : ℕ} {q : ℝ} :
    q ∈ linearField a c B s t ↔ 0 ≤ q ∧ q ≤ s 0 ∧ (∀ k < t, 0 ≤ forcedInput a q s k) ∧
      ∀ j, ∀ n ≤ t, 0 ≤ linearResidual a c B s n j q := by
  simp only [linearResidual, sub_nonneg]
  constructor
  · rintro ⟨hq, b, u, hb0, hu, hB, hP⟩
    refine ⟨hq, by linarith [hP.1 0 (Nat.zero_le _)], fun k hk => hP.input_eq hk ▸ hu k hk, fun j n hn => ?_⟩
    refine (Finset.sum_le_sum fun k hk => ?_).trans (hB j n hn)
    rw [hP.input_eq ((Finset.mem_range.1 hk).trans_le hn)]
  · rintro ⟨hq, hq0, hu, hB⟩
    exact ⟨hq, fun k => s k - q, forcedInput a q s, by simpa using hq0, hu, hB,
      fun k _ => by ring, fun k _ => by unfold forcedInput; ring⟩

theorem linearResidual_add (a : ℝ) (c : J → ℕ → ℝ) (B : J → ℝ) (s : ℕ → ℝ) (t n : ℕ) (j : J)
    (q : ℝ) : linearResidual a c B s (t + n) j q = linearResidual a c B s t j q -
      ∑ i ∈ range n, c j (t + i) * forcedInput a q s (t + i) := by
  rw [linearResidual, linearResidual, Finset.sum_range_add]; ring

theorem mem_linearField_add_iff {a : ℝ} {c : J → ℕ → ℝ} {B : J → ℝ} {s : ℕ → ℝ} {t n : ℕ} {q : ℝ} :
    q ∈ linearField a c B s (t + n) ↔ q ∈ linearField a c B s t ∧
      (∀ i < n, 0 ≤ forcedInput a q s (t + i)) ∧
      ∀ j, ∀ m ≤ n, ∑ i ∈ range m, c j (t + i) * forcedInput a q s (t + i) ≤
        linearResidual a c B s t j q := by
  rw [mem_linearField_iff, mem_linearField_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, h2, fun k hk => h3 k (by omega), fun j m hm => h4 j m (by omega)⟩,
      fun i hi => h3 _ (by omega), fun j m hm => ?_⟩
    have := h4 j (t + m) (by omega)
    rw [linearResidual_add] at this
    linarith
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
    refine ⟨h1, h2, fun k hk => ?_, fun j m hm => ?_⟩
    · rcases lt_or_ge k t with h | h
      · exact h3 k h
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
        exact h5 i (by omega)
    · rcases le_total m t with h | h
      · exact h4 j m h
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [linearResidual_add]
        linarith [h6 j i (by omega)]

section Records

variable {a : ℝ} {c₁ c₂ : J → ℕ → ℝ} {B₁ B₂ : J → ℝ} {s₁ s₂ : ℕ → ℝ} {t₁ t₂ : ℕ}

theorem linearField_add_eq (hc : ∀ j k, c₁ j (t₁ + k) = c₂ j (t₂ + k))
    (hs : a * s₁ t₁ = a * s₂ t₂)
    (hQ : linearField a c₁ B₁ s₁ t₁ = linearField a c₂ B₂ s₂ t₂)
    (hr : ∀ q ∈ linearField a c₁ B₁ s₁ t₁, ∀ j,
      linearResidual a c₁ B₁ s₁ t₁ j q = linearResidual a c₂ B₂ s₂ t₂ j q)
    (hnext : ∀ k, s₁ (t₁ + k + 1) = s₂ (t₂ + k + 1)) (n : ℕ) :
    linearField a c₁ B₁ s₁ (t₁ + n) = linearField a c₂ B₂ s₂ (t₂ + n) := by
  have hf : ∀ q i, forcedInput a q s₁ (t₁ + i) = forcedInput a q s₂ (t₂ + i) := by
    intro q i
    unfold forcedInput
    cases i with
    | zero => have := hnext 0; simp only [Nat.add_zero] at this ⊢; rw [this]; linarith
    | succ i => rw [hnext (i + 1), show t₁ + (i + 1) = t₁ + i + 1 from rfl, hnext i]; rfl
  ext q
  rw [mem_linearField_add_iff, mem_linearField_add_iff, ← hQ]
  simp only [hf, hc]
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨h, h1, fun j m hm => hr q h j ▸ h2 j m hm⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨h, h1, fun j m hm => (hr q h j).symm ▸ h2 j m hm⟩

/-- The readings `s 0, …, s t` followed by `σ 0, σ 1, …`. -/
def continued (s : ℕ → ℝ) (t : ℕ) (σ : ℕ → ℝ) : ℕ → ℝ := fun k => if k ≤ t then s k else σ (k - t - 1)

theorem continued_of_le (s σ : ℕ → ℝ) {t k : ℕ} (h : k ≤ t) : continued s t σ k = s k := if_pos h

theorem continued_add (s σ : ℕ → ℝ) (t k : ℕ) : continued s t σ (t + k + 1) = σ k := by
  rw [continued, if_neg (by omega), show t + k + 1 - t - 1 = k by omega]

theorem linearResidual_continued (a : ℝ) (c : J → ℕ → ℝ) (B : J → ℝ) (s σ : ℕ → ℝ) {t n : ℕ}
    (hn : n ≤ t) (j : J) (q : ℝ) :
    linearResidual a c B (continued s t σ) n j q = linearResidual a c B s n j q := by
  unfold linearResidual
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [forcedInput, forcedInput, continued_of_le _ _ (by omega), continued_of_le _ _ (by omega)]

theorem linearField_continued (a : ℝ) (c : J → ℕ → ℝ) (B : J → ℝ) (s σ : ℕ → ℝ) (t : ℕ) :
    linearField a c B (continued s t σ) t = linearField a c B s t := by
  ext q
  rw [mem_linearField_iff, mem_linearField_iff, continued_of_le _ _ (Nat.zero_le _)]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · refine forall₂_congr fun k hk => ?_
    rw [forcedInput, forcedInput, continued_of_le _ _ hk, continued_of_le _ _ hk.le]
  · exact forall_congr' fun j => forall₂_congr fun n hn => by rw [linearResidual_continued a c B s σ hn]

private theorem last_reading_le (M : ℕ)
    (h : ∀ σ n, n ≤ M → linearField a c₁ B₁ (continued s₁ t₁ σ) (t₁ + n) =
      linearField a c₂ B₂ (continued s₂ t₂ σ) (t₂ + n)) (hM : 1 ≤ M)
    {q : ℝ} (hq : q ∈ linearField a c₁ B₁ s₁ t₁) : a * s₂ t₂ ≤ a * s₁ t₁ := by
  have hm : q ∈ linearField a c₁ B₁ (continued s₁ t₁ fun _ => a * s₁ t₁ + (1 - a) * q) (t₁ + 1) := by
    have h0 : forcedInput a q (continued s₁ t₁ fun _ => a * s₁ t₁ + (1 - a) * q) t₁ = 0 := by
      have := continued_add s₁ (fun _ => a * s₁ t₁ + (1 - a) * q) t₁ 0
      rw [Nat.add_zero] at this
      rw [forcedInput, this, continued_of_le _ _ le_rfl]; ring
    rw [mem_linearField_add_iff, linearField_continued]
    refine ⟨hq, fun i hi => ?_, fun j m hm => ?_⟩
    · obtain rfl : i = 0 := by omega
      exact h0.ge
    · rw [linearResidual_continued _ _ _ _ _ le_rfl]
      refine le_trans (le_of_eq (Finset.sum_eq_zero fun i hi => ?_)) ((mem_linearField_iff.1 hq).2.2.2 j t₁ le_rfl)
      obtain rfl : i = 0 := by have := Finset.mem_range.1 hi; omega
      rw [Nat.add_zero, h0, mul_zero]
  rw [h _ 1 hM, mem_linearField_add_iff] at hm
  have h1 := hm.2.1 0 Nat.one_pos
  have := continued_add s₂ (fun _ => a * s₁ t₁ + (1 - a) * q) t₂ 0
  rw [Nat.add_zero] at this h1
  rw [forcedInput, this, continued_of_le _ _ le_rfl] at h1
  linarith

/-- Spend nothing for `m` steps, then `v`. -/
private def pulse (a q x v : ℝ) (m : ℕ) : ℕ → ℝ :=
  fun k => q + a ^ k * (a * (x - q)) + if k = m then v else 0

private theorem forcedInput_pulse (s : ℕ → ℝ) (t : ℕ) (q x v : ℝ) (hx : a * s t = a * x) {m i : ℕ}
    (hi : i ≤ m) : forcedInput a q (continued s t (pulse a q x v m)) (t + i) = if i = m then v else 0 := by
  rw [forcedInput, continued_add]
  cases i with
  | zero =>
    rw [Nat.add_zero, continued_of_le _ _ le_rfl]
    simp only [pulse, pow_zero]
    linarith
  | succ i =>
    rw [show t + (i + 1) = t + i + 1 from rfl, continued_add]
    simp only [pulse, ite_eq_right (show i ≠ m by omega), pow_succ]
    ring

private theorem residual_le (M : ℕ)
    (hc : ∀ j k, c₁ j (t₁ + k) = c₂ j (t₂ + k))
    (h : ∀ σ n, n ≤ M → linearField a c₁ B₁ (continued s₁ t₁ σ) (t₁ + n) =
      linearField a c₂ B₂ (continued s₂ t₂ σ) (t₂ + n))
    (hs : a * s₁ t₁ = a * s₂ t₂) {q : ℝ} (hq : q ∈ linearField a c₁ B₁ s₁ t₁) {j : J} {m : ℕ} (hmM : m + 1 ≤ M)
    (hj : 0 < c₁ j (t₁ + m)) (hi : ∀ i ≠ j, c₁ i (t₁ + m) ≤ 0) :
    linearResidual a c₁ B₁ s₁ t₁ j q ≤ linearResidual a c₂ B₂ s₂ t₂ j q := by
  set v := linearResidual a c₁ B₁ s₁ t₁ j q / c₁ j (t₁ + m) with hv
  have hr := fun i => (mem_linearField_iff.1 hq).2.2.2 i t₁ le_rfl
  have hv0 : 0 ≤ v := div_nonneg (hr j) hj.le
  have hcv : c₁ j (t₁ + m) * v = linearResidual a c₁ B₁ s₁ t₁ j q := by rw [hv]; field_simp
  have hmem : q ∈ linearField a c₁ B₁ (continued s₁ t₁ (pulse a q (s₁ t₁) v m)) (t₁ + (m + 1)) := by
    rw [mem_linearField_add_iff, linearField_continued]
    refine ⟨hq, fun i hi => ?_, fun i n hn => ?_⟩
    · rw [forcedInput_pulse s₁ t₁ q _ v rfl (by omega)]; split_ifs <;> simp [hv0]
    · rw [linearResidual_continued _ _ _ _ _ le_rfl, Finset.sum_congr rfl fun k hk => by
        rw [forcedInput_pulse s₁ t₁ q _ v rfl (by have := Finset.mem_range.1 hk; omega)]]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs
      · by_cases hij : i = j
        · rw [hij, hcv]
        · exact (mul_nonpos_of_nonpos_of_nonneg (hi i hij) hv0).trans (hr i)
      · exact hr i
  rw [h _ (m + 1) hmM, mem_linearField_add_iff] at hmem
  have := hmem.2.2 j (m + 1) le_rfl
  rw [linearResidual_continued _ _ _ _ _ le_rfl, Finset.sum_congr rfl fun k hk => by
    rw [forcedInput_pulse s₂ t₂ q _ v hs.symm (by have := Finset.mem_range.1 hk; omega)]] at this
  simpa [← hc, hcv] using this

theorem same_record_of_le (M : ℕ) (hM : 1 ≤ M) (ha : a ≠ 0) (hc : ∀ j k, c₁ j (t₁ + k) = c₂ j (t₂ + k))
    (hne : (linearField a c₁ B₁ s₁ t₁).Nonempty)
    (h : ∀ σ n, n ≤ M → linearField a c₁ B₁ (continued s₁ t₁ σ) (t₁ + n) =
      linearField a c₂ B₂ (continued s₂ t₂ σ) (t₂ + n)) :
    s₁ t₁ = s₂ t₂ ∧ linearField a c₁ B₁ s₁ t₁ = linearField a c₂ B₂ s₂ t₂ ∧
      ∀ q ∈ linearField a c₁ B₁ s₁ t₁, ∀ j, (∃ m, m + 1 ≤ M ∧ 0 < c₁ j (t₁ + m) ∧ ∀ i ≠ j, c₁ i (t₁ + m) ≤ 0) →
        linearResidual a c₁ B₁ s₁ t₁ j q = linearResidual a c₂ B₂ s₂ t₂ j q := by
  have hQ : linearField a c₁ B₁ s₁ t₁ = linearField a c₂ B₂ s₂ t₂ := by
    simpa [linearField_continued] using h 0 0 (Nat.zero_le _)
  obtain ⟨p, hp⟩ := hne
  have hs : a * s₁ t₁ = a * s₂ t₂ :=
    le_antisymm (last_reading_le M (fun σ n hn => (h σ n hn).symm) hM (hQ ▸ hp)) (last_reading_le M h hM hp)
  refine ⟨mul_left_cancel₀ ha hs, hQ, fun q hq j ⟨m, hmM, hj, hi⟩ => ?_⟩
  refine le_antisymm (residual_le M hc h hs hq hmM hj hi) (residual_le M (fun j k => (hc j k).symm)
    (fun σ n hn => (h σ n hn).symm) hs.symm (hQ ▸ hq) (m := m) hmM (hc j m ▸ hj) fun i hij => ?_)
  rw [← hc]; exact hi i hij

theorem linearField_continued_eq_iff (ha : a ≠ 0) (hc : ∀ j k, c₁ j (t₁ + k) = c₂ j (t₂ + k))
    (hiso : ∀ j, ∃ m, 0 < c₁ j (t₁ + m) ∧ ∀ i ≠ j, c₁ i (t₁ + m) ≤ 0)
    (hne : (linearField a c₁ B₁ s₁ t₁).Nonempty) :
    (∀ σ n, linearField a c₁ B₁ (continued s₁ t₁ σ) (t₁ + n) =
      linearField a c₂ B₂ (continued s₂ t₂ σ) (t₂ + n)) ↔
    s₁ t₁ = s₂ t₂ ∧ linearField a c₁ B₁ s₁ t₁ = linearField a c₂ B₂ s₂ t₂ ∧
      ∀ q ∈ linearField a c₁ B₁ s₁ t₁, ∀ j,
        linearResidual a c₁ B₁ s₁ t₁ j q = linearResidual a c₂ B₂ s₂ t₂ j q := by
  constructor
  · intro h
    have h' := fun M hM => same_record_of_le M hM ha hc hne fun σ n _ => h σ n
    exact ⟨(h' 1 le_rfl).1, (h' 1 le_rfl).2.1, fun q hq j =>
      let ⟨m, hm⟩ := hiso j; (h' (m + 1) (by omega)).2.2 q hq j ⟨m, le_rfl, hm⟩⟩
  · rintro ⟨hs, hQ, hr⟩ σ n
    refine linearField_add_eq hc ?_ ?_ (fun q hq j => ?_) (fun k => ?_) n
    · rw [continued_of_le _ _ le_rfl, continued_of_le _ _ le_rfl, hs]
    · rw [linearField_continued, linearField_continued, hQ]
    · rw [linearField_continued] at hq
      rw [linearResidual_continued _ _ _ _ _ le_rfl, linearResidual_continued _ _ _ _ _ le_rfl, hr q hq]
    · rw [continued_add, continued_add]

theorem linearField_continued_iff_of_le (M : ℕ) (hM : 1 ≤ M) (ha : a ≠ 0) (hc : ∀ j k, c₁ j (t₁ + k) = c₂ j (t₂ + k))
    (hiso : ∀ j, ∃ m, m + 1 ≤ M ∧ 0 < c₁ j (t₁ + m) ∧ ∀ i ≠ j, c₁ i (t₁ + m) ≤ 0)
    (hne : (linearField a c₁ B₁ s₁ t₁).Nonempty) :
    (∀ σ n, n ≤ M → linearField a c₁ B₁ (continued s₁ t₁ σ) (t₁ + n) =
      linearField a c₂ B₂ (continued s₂ t₂ σ) (t₂ + n)) ↔
    (∀ σ n, linearField a c₁ B₁ (continued s₁ t₁ σ) (t₁ + n) =
      linearField a c₂ B₂ (continued s₂ t₂ σ) (t₂ + n)) := by
  refine ⟨fun h => ?_, fun h σ n _ => h σ n⟩
  obtain ⟨h1, h2, h3⟩ := same_record_of_le M hM ha hc hne h
  exact (linearField_continued_eq_iff ha hc (fun j => (hiso j).imp fun _ h => h.2) hne).2
    ⟨h1, h2, fun q hq j => h3 q hq j (hiso j)⟩

end Records

theorem implied_constraint_residual_unseen :
    let c : Bool → ℕ → ℝ := fun _ _ => 1
    let B₁ : Bool → ℝ := fun _ => 1
    let B₂ : Bool → ℝ := fun j => if j then 2 else 1
    ∀ a s t, linearField a c B₁ s t = linearField a c B₂ s t ∧
      ∀ q, linearResidual a c B₁ s t true q ≠ linearResidual a c B₂ s t true q := by
  intro c B₁ B₂ a s t
  refine ⟨?_, fun q => by simp [linearResidual, B₁, B₂]⟩
  ext q
  simp only [mem_linearField_iff, linearResidual, c, B₁, B₂, Bool.forall_bool]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h, -⟩; exact ⟨h, fun n hn => by have := h n hn; simp at this ⊢; linarith⟩
  · rintro ⟨h, -⟩; exact ⟨h, h⟩

/-! ## One summed budget -/

theorem field_eq_linearField (a : ℝ) (s : ℕ → ℝ) (t : ℕ) :
    field a s t = linearField a (fun (_ : Unit) _ => 1) (fun _ => 4) s t := by
  ext q
  simp only [field, Set.mem_setOf_eq, consistent_iff, mem_linearField_iff, linearResidual, one_mul,
    sub_nonneg, forall_const]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h => ?_
  exact ⟨fun h4 n hn => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
    fun k hk _ => h k (Finset.mem_range.1 hk)).trans h4, fun h4 => h4 t le_rfl⟩

end Cascade.Balance.Meter
