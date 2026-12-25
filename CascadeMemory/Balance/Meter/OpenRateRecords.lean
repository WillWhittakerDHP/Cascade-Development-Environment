import CascadeMemory.Balance.Meter.Basic

/-!
# Records of the two-branch meter when the rate is open

With the rate unknown and each input confined to its own range, the possible triples of constant, rate and
branch value fix the triples, hence the field, after every continuation (`rateTriples_add_eq`); the pairs of constant
and branch value do not fix the field (`open_rate_pairs_insufficient`).
-/

set_option autoImplicit false

namespace Cascade.Balance.Meter

/-- The triples `(q, a, b t)` of constant, rate in `A` and branch value left by the readings `s 0, …, s t` when
the input at each step `k` lies in its own range `U k`. -/
def rateTriples (A : Set ℝ) (U : ℕ → Set ℝ) (s : ℕ → ℝ) (t : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.2.1 ∈ A ∧ ∃ b u : ℕ → ℝ, 0 ≤ b 0 ∧ (∀ k < t, u k ∈ U k) ∧
    Produces p.2.1 p.1 s b u t ∧ p.2.2 = b t}

theorem mem_rateTriples_iff {A : Set ℝ} {U : ℕ → Set ℝ} {s : ℕ → ℝ} {t : ℕ} {q a x : ℝ} :
    (q, a, x) ∈ rateTriples A U s t ↔ 0 ≤ q ∧ a ∈ A ∧ q ≤ s 0 ∧
      (∀ k < t, forcedInput a q s k ∈ U k) ∧ x = s t - q := by
  constructor
  · rintro ⟨hq, ha, b, u, hb, hu, hP, hx⟩
    refine ⟨hq, ha, ?_, fun k hk => hP.input_eq hk ▸ hu k hk, ?_⟩
    · have := hP.1 0 (Nat.zero_le _); linarith
    · have := hP.1 t le_rfl; simp only at hx; linarith
  · rintro ⟨hq, ha, h0, hu, hx⟩
    exact ⟨hq, ha, fun k => s k - q, forcedInput a q s, sub_nonneg.2 h0, hu,
      ⟨fun k _ => by ring, fun k _ => by unfold forcedInput; ring⟩, hx⟩

theorem mem_rateTriples_succ_iff {A : Set ℝ} {U : ℕ → Set ℝ} {s : ℕ → ℝ} {t : ℕ} {q a x : ℝ} :
    (q, a, x) ∈ rateTriples A U s (t + 1) ↔
      x = s (t + 1) - q ∧ ∃ y, (q, a, y) ∈ rateTriples A U s t ∧ x - a * y ∈ U t := by
  simp only [mem_rateTriples_iff]
  constructor
  · rintro ⟨hq, ha, h0, hu, rfl⟩
    exact ⟨rfl, _, ⟨hq, ha, h0, fun k hk => hu k (by omega), rfl⟩, hu t (Nat.lt_succ_self t)⟩
  · rintro ⟨rfl, _, ⟨hq, ha, h0, hu, rfl⟩, h⟩
    refine ⟨hq, ha, h0, fun k hk => ?_, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact hu k hk
    · exact h

theorem rateTriples_add_eq {A : Set ℝ} {U₁ U₂ : ℕ → Set ℝ} {s₁ s₂ : ℕ → ℝ} {t₁ t₂ : ℕ}
    (h : rateTriples A U₁ s₁ t₁ = rateTriples A U₂ s₂ t₂) (hU : ∀ k, U₁ (t₁ + k) = U₂ (t₂ + k))
    (hs : ∀ k, s₁ (t₁ + k + 1) = s₂ (t₂ + k + 1)) (n : ℕ) :
    rateTriples A U₁ s₁ (t₁ + n) = rateTriples A U₂ s₂ (t₂ + n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    ext ⟨q, a, x⟩
    rw [← Nat.add_assoc, ← Nat.add_assoc, mem_rateTriples_succ_iff, mem_rateTriples_succ_iff, ih,
      hU, hs]

theorem open_rate_pairs_insufficient :
    let s : ℝ → ℕ → ℝ := fun x k => if k = 0 then x else if k = 1 then 1 else 2
    let T : ℝ → ℕ → Set (ℝ × ℝ × ℝ) := fun x => rateTriples {0, 1} (fun _ => Set.Icc 0 1) (s x)
    let pair : ℝ × ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2.2)
    (∀ x, x = 1 ∨ x = 3 → pair '' T x 1 = {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 1 - p.1}) ∧
      Prod.fst '' T 1 2 = Set.Icc 0 1 ∧ Prod.fst '' T 3 2 = {1} := by
  intro s T pair
  have h1 : ∀ x q a y, (q, a, y) ∈ T x 1 ↔ 0 ≤ q ∧ (a = 0 ∨ a = 1) ∧ q ≤ x ∧
      (0 ≤ 1 - q - a * (x - q) ∧ 1 - q - a * (x - q) ≤ 1) ∧ y = 1 - q := by
    intro x q a y
    simp [T, mem_rateTriples_iff, forcedInput, s]
  have h2 : ∀ x q a y, (q, a, y) ∈ T x 2 ↔ (0 ≤ q ∧ (a = 0 ∨ a = 1) ∧ q ≤ x ∧
      (0 ≤ 1 - q - a * (x - q) ∧ 1 - q - a * (x - q) ≤ 1) ∧
      (0 ≤ 2 - q - a * (1 - q) ∧ 2 - q - a * (1 - q) ≤ 1)) ∧ y = 2 - q := by
    intro x q a y
    simp only [T, mem_rateTriples_iff, forcedInput, s, Nat.forall_lt_succ_right, Set.mem_Icc,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    simp [and_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rintro x hx
    ext ⟨q, y⟩
    constructor
    · rintro ⟨⟨q, a, y⟩, h, ⟨⟩⟩
      obtain ⟨h0, ha, hqx, ⟨h3, h4⟩, rfl⟩ := (h1 _ _ _ _).1 h
      refine ⟨h0, ?_, rfl⟩
      rcases hx with rfl | rfl <;> rcases ha with rfl | rfl <;> simp only at * <;> linarith
    · rintro ⟨h0, hq1, hy⟩
      simp only at h0 hq1 hy
      refine ⟨(q, 0, y), (h1 _ _ _ _).2 ⟨h0, Or.inl rfl, ?_, ⟨by linarith, by linarith⟩, hy⟩, rfl⟩
      rcases hx with rfl | rfl <;> linarith
  · ext q
    constructor
    · rintro ⟨⟨q, a, y⟩, h, rfl⟩
      have := ((h2 _ _ _ _).1 h).1
      exact ⟨this.1, this.2.2.1⟩
    · rintro ⟨h0, hq1⟩
      exact ⟨(q, 1, 2 - q), (h2 _ _ _ _).2 ⟨⟨h0, Or.inr rfl, hq1, ⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩, rfl⟩, rfl⟩
  · ext q
    constructor
    · rintro ⟨⟨q, a, y⟩, h, rfl⟩
      obtain ⟨h0, ha, -, ⟨h3, h4⟩, h5, h6⟩ := ((h2 _ _ _ _).1 h).1
      rcases ha with rfl | rfl
      · exact le_antisymm (by linarith) (by linarith)
      · linarith
    · rintro rfl
      exact ⟨(1, 0, 1), (h2 _ _ _ _).2 ⟨⟨by norm_num, Or.inl rfl, by norm_num,
        ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by norm_num⟩, rfl⟩

end Cascade.Balance.Meter
