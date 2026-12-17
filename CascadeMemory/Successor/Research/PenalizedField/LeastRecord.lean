import Mathlib
import Research.Discrimination.Fields

/-!
# Penalized fields and the exactness of the least record (B049)

Answers `Q` to a question, values `B` of a further question, a cost table `c : Q → B → ℕ∞`
(`⊤` = infeasible) and a penalty `ρ : B → ℕ∞`. The penalized field is the set of answers that
occur in some finite-cost minimiser of `c + ρ`.

No finiteness of `Q` or `B` is needed: `ℕ∞` is well-founded, so minima are attained.
-/

namespace B049.PenalizedField

open Set

variable {Q B : Type*}

/-- The penalized field. -/
def field (c : Q → B → ℕ∞) (ρ : B → ℕ∞) : Set Q :=
  {q | ∃ b, c q b + ρ b < ⊤ ∧ ∀ q' b', c q b + ρ b ≤ c q' b' + ρ b'}

/-- `b` is feasible for `c`: some answer has finite cost at `b`. -/
def Feas (c : Q → B → ℕ∞) (b : B) : Prop := ∃ q, c q b < ⊤

/-- Least cost at `b` (`⊤` iff `b` is infeasible). -/
noncomputable def m (c : Q → B → ℕ∞) (b : B) : ℕ∞ := ⨅ q, c q b

/-- Answers attaining the least cost at `b` (meaningful for feasible `b`). -/
def S (c : Q → B → ℕ∞) (b : B) : Set Q := {q | c q b = m c b}

/-- The least record of `c` and `c'` agrees: same feasible set, same argmin sets on it, and,
as soon as two feasible values have different argmin sets, least costs equal up to an
integer shift. -/
def SameRecord (c c' : Q → B → ℕ∞) : Prop :=
  (∀ b, Feas c b ↔ Feas c' b) ∧ (∀ b, Feas c b → S c b = S c' b) ∧
    ((∃ b₁ b₂, Feas c b₁ ∧ Feas c b₂ ∧ S c b₁ ≠ S c b₂) →
      ∃ k : ℤ, ∀ b, Feas c b → ((m c b).toNat : ℤ) = ((m c' b).toNat : ℤ) + k)

/-- Penalties whose finite values lie in `{0, …, K}`. -/
def Bounded (K : ℕ) (ρ : B → ℕ∞) : Prop := ∀ b, ρ b = ⊤ ∨ ρ b ≤ K

/-! ## Basic facts -/

lemma m_le (c : Q → B → ℕ∞) (q : Q) (b : B) : m c b ≤ c q b := iInf_le _ q

lemma feas_iff {c : Q → B → ℕ∞} {b : B} : Feas c b ↔ m c b < ⊤ := by
  unfold Feas m; rw [iInf_lt_iff]

lemma exists_eq_m {c : Q → B → ℕ∞} {b : B} (h : Feas c b) : ∃ q, c q b = m c b := by
  obtain ⟨q, -⟩ := h
  have : Nonempty Q := ⟨q⟩
  obtain ⟨q', hq'⟩ := ciInf_mem (fun q => c q b)
  exact ⟨q', hq'⟩

lemma le_m_add {c : Q → B → ℕ∞} {ρ : B → ℕ∞} {x : ℕ∞} {b : B}
    (h : ∀ q, x ≤ c q b + ρ b) : x ≤ m c b + ρ b := by
  by_cases hb : Feas c b
  · obtain ⟨q, hq⟩ := exists_eq_m hb
    rw [← hq]; exact h q
  · rw [feas_iff, not_lt, top_le_iff] at hb
    rw [hb, top_add]; exact le_top

/-- **Reduction.** An answer is in the penalized field iff it attains the least cost at some
`b` which is a finite minimiser of `m c + ρ`. -/
theorem mem_field_iff {c : Q → B → ℕ∞} {ρ : B → ℕ∞} {q : Q} :
    q ∈ field c ρ ↔ ∃ b ∈ B028.Discrimination.Best (m c + ρ), q ∈ S c b := by
  constructor
  · rintro ⟨b, hlt, hmin⟩
    have hfe : Feas c b := ⟨q, lt_of_le_of_lt le_self_add hlt⟩
    obtain ⟨q0, hq0⟩ := exists_eq_m hfe
    have hρ : ρ b ≠ ⊤ := fun h => by simp [h] at hlt
    have h1 : c q b + ρ b ≤ m c b + ρ b := by rw [← hq0]; exact hmin q0 b
    have heq : c q b = m c b :=
      le_antisymm ((ENat.add_le_add_iff_right hρ).1 h1) (m_le c q b)
    refine ⟨b, ⟨?_, fun b' => ?_⟩, heq⟩
    · show m c b + ρ b < ⊤
      rw [← heq]; exact hlt
    · show m c b + ρ b ≤ m c b' + ρ b'
      rw [← heq]; exact le_m_add fun q' => hmin q' b'
  · rintro ⟨b, ⟨hlt, hmin⟩, hq⟩
    have hq' : c q b = m c b := hq
    refine ⟨b, ?_, fun q' b' => ?_⟩
    · rw [hq']; exact hlt
    · rw [hq']
      exact (hmin b').trans (add_le_add (m_le c q' b') le_rfl)

/-- **Relation to B028.** The penalized field is the B028 field of the question `Prod.fst` for
the ranking `(q, b) ↦ c q b + ρ b`, i.e. the B028 ranking `κ + ρ ∘ Prod.snd` with
`κ (q, b) = c q b`. -/
theorem field_eq_B028 (c : Q → B → ℕ∞) (ρ : B → ℕ∞) :
    field c ρ = B028.Discrimination.field
      ((fun e : Q × B => c e.1 e.2) + ρ ∘ Prod.snd) Prod.fst := by
  ext q
  rw [B028.Discrimination.mem_field_iff_exists]
  constructor
  · rintro ⟨b, h1, h2⟩
    exact ⟨(q, b), rfl, h1, fun e' => h2 e'.1 e'.2⟩
  · rintro ⟨⟨q0, b⟩, rfl, h1, h2⟩
    exact ⟨b, h1, fun q' b' => h2 (q', b')⟩

/-! ## Sufficiency -/

/-- Shifting finite values by a constant does not move the minimisers of `μ + ρ`. -/
lemma best_subset_of_shift {μ μ' : B → ℕ∞} (hfin : ∀ b, μ b < ⊤ ↔ μ' b < ⊤) (k : ℤ)
    (hk : ∀ b, μ b < ⊤ → ((μ b).toNat : ℤ) = ((μ' b).toNat : ℤ) + k) (ρ : B → ℕ∞) :
    B028.Discrimination.Best (μ + ρ) ⊆ B028.Discrimination.Best (μ' + ρ) := by
  rintro b ⟨hlt, hmin⟩
  change μ b + ρ b < ⊤ at hlt
  have hμ : μ b < ⊤ := lt_of_le_of_lt le_self_add hlt
  have hρ : ρ b < ⊤ := lt_of_le_of_lt le_add_self hlt
  have hμ' : μ' b < ⊤ := (hfin b).1 hμ
  refine ⟨ENat.add_lt_top.2 ⟨hμ', hρ⟩, fun b' => ?_⟩
  change μ' b + ρ b ≤ μ' b' + ρ b'
  by_cases h' : μ' b' + ρ b' < ⊤
  · have hμ1' : μ' b' < ⊤ := lt_of_le_of_lt le_self_add h'
    have hρ1 : ρ b' < ⊤ := lt_of_le_of_lt le_add_self h'
    have hμ1 : μ b' < ⊤ := (hfin b').2 hμ1'
    have hm := hmin b'
    change μ b + ρ b ≤ μ b' + ρ b' at hm
    have e1 := hk b hμ
    have e2 := hk b' hμ1
    lift μ b to ℕ using hμ.ne with x
    lift μ' b to ℕ using hμ'.ne with x'
    lift ρ b to ℕ using hρ.ne with r
    lift μ b' to ℕ using hμ1.ne with y
    lift μ' b' to ℕ using hμ1'.ne with y'
    lift ρ b' to ℕ using hρ1.ne with s
    simp only [ENat.toNat_natCast] at e1 e2
    norm_cast at hm ⊢
    omega
  · rw [not_lt, top_le_iff] at h'
    rw [h']; exact le_top

lemma field_subset_of_const {c c' : Q → B → ℕ∞} (hF : ∀ b, Feas c b ↔ Feas c' b)
    (hS : ∀ b, Feas c b → S c b = S c' b)
    (hconst : ∀ b₁ b₂, Feas c b₁ → Feas c b₂ → S c b₁ = S c b₂) (ρ : B → ℕ∞) :
    field c ρ ⊆ field c' ρ := by
  intro q hq
  obtain ⟨b, ⟨hlt, -⟩, hqS⟩ := mem_field_iff.1 hq
  change m c b + ρ b < ⊤ at hlt
  have hfb : Feas c b := feas_iff.2 (lt_of_le_of_lt le_self_add hlt)
  have hρ : ρ b < ⊤ := lt_of_le_of_lt le_add_self hlt
  have hne : (B028.Discrimination.Feasible (m c' + ρ)).Nonempty :=
    ⟨b, ENat.add_lt_top.2 ⟨feas_iff.1 ((hF b).1 hfb), hρ⟩⟩
  obtain ⟨b', hb'⟩ := (B028.Discrimination.best_nonempty_iff _).2 hne
  have hfb' : Feas c b' := (hF b').2 (feas_iff.2 (lt_of_le_of_lt le_self_add hb'.1))
  refine mem_field_iff.2 ⟨b', hb', ?_⟩
  rw [← hS b' hfb', hconst b' b hfb' hfb]
  exact hqS

/-- **Sufficiency.** The same least record gives the same field under every penalty. -/
theorem field_eq_of_sameRecord {c c' : Q → B → ℕ∞} (h : SameRecord c c') (ρ : B → ℕ∞) :
    field c ρ = field c' ρ := by
  obtain ⟨hF, hS, hshift⟩ := h
  by_cases hd : ∃ b₁ b₂, Feas c b₁ ∧ Feas c b₂ ∧ S c b₁ ≠ S c b₂
  · obtain ⟨k, hk⟩ := hshift hd
    have hfin : ∀ b, m c b < ⊤ ↔ m c' b < ⊤ := fun b => by
      rw [← feas_iff, ← feas_iff]; exact hF b
    have hk' : ∀ b, m c b < ⊤ → ((m c b).toNat : ℤ) = ((m c' b).toNat : ℤ) + k :=
      fun b hb => hk b (feas_iff.2 hb)
    have hk'' : ∀ b, m c' b < ⊤ → ((m c' b).toNat : ℤ) = ((m c b).toNat : ℤ) + (-k) :=
      fun b hb => by have := hk' b ((hfin b).2 hb); omega
    have hB : B028.Discrimination.Best (m c + ρ) = B028.Discrimination.Best (m c' + ρ) :=
      Subset.antisymm (best_subset_of_shift hfin k hk' ρ)
        (best_subset_of_shift (fun b => (hfin b).symm) (-k) hk'' ρ)
    ext q
    rw [mem_field_iff, mem_field_iff, hB]
    constructor
    · rintro ⟨b, hb, hq⟩
      have hfb : Feas c' b := feas_iff.2 (lt_of_le_of_lt le_self_add hb.1)
      exact ⟨b, hb, hS b ((hF b).2 hfb) ▸ hq⟩
    · rintro ⟨b, hb, hq⟩
      have hfb : Feas c' b := feas_iff.2 (lt_of_le_of_lt le_self_add hb.1)
      exact ⟨b, hb, (hS b ((hF b).2 hfb)).symm ▸ hq⟩
  · push Not at hd
    have hF' : ∀ b, Feas c' b ↔ Feas c b := fun b => (hF b).symm
    have hS' : ∀ b, Feas c' b → S c' b = S c b := fun b hb => (hS b ((hF b).2 hb)).symm
    have hconst' : ∀ b₁ b₂, Feas c' b₁ → Feas c' b₂ → S c' b₁ = S c' b₂ := by
      intro b₁ b₂ h₁ h₂
      rw [← hS b₁ ((hF b₁).2 h₁), ← hS b₂ ((hF b₂).2 h₂)]
      exact hd b₁ b₂ ((hF b₁).2 h₁) ((hF b₂).2 h₂)
    exact Subset.antisymm (field_subset_of_const hF hS hd ρ)
      (field_subset_of_const hF' hS' hconst' ρ)

/-! ## Necessity -/

open Classical in
/-- Point penalty: `0` at `b`, `⊤` elsewhere. -/
noncomputable def pt (b : B) : B → ℕ∞ := fun b' => if b' = b then 0 else ⊤

open Classical in
/-- Pair penalty: `x` at `b₁`, `y` at `b₂`, `⊤` elsewhere. -/
noncomputable def pr (b₁ b₂ : B) (x y : ℕ) : B → ℕ∞ :=
  fun b => if b = b₁ then (x : ℕ∞) else if b = b₂ then (y : ℕ∞) else ⊤

lemma mem_field_pt {c : Q → B → ℕ∞} {b : B} {q : Q} :
    q ∈ field c (pt b) ↔ Feas c b ∧ q ∈ S c b := by
  rw [mem_field_iff]
  constructor
  · rintro ⟨b', ⟨hlt, -⟩, hq⟩
    change m c b' + pt b b' < ⊤ at hlt
    by_cases hb : b' = b
    · subst hb
      simp only [pt, ite_true, add_zero] at hlt
      exact ⟨feas_iff.2 hlt, hq⟩
    · simp [pt, hb] at hlt
  · rintro ⟨hf, hq⟩
    refine ⟨b, ⟨?_, fun b' => ?_⟩, hq⟩
    · change m c b + pt b b < ⊤
      simpa [pt] using feas_iff.1 hf
    · change m c b + pt b b ≤ m c b' + pt b b'
      by_cases hb : b' = b
      · rw [hb]
      · simp [pt, hb]

lemma mem_field_pr {c : Q → B → ℕ∞} {b₁ b₂ : B} (hne : b₁ ≠ b₂) {n₁ n₂ : ℕ}
    (h₁ : m c b₁ = n₁) (h₂ : m c b₂ = n₂) (x y : ℕ) {q : Q} :
    q ∈ field c (pr b₁ b₂ x y) ↔
      (q ∈ S c b₁ ∧ n₁ + x ≤ n₂ + y) ∨ (q ∈ S c b₂ ∧ n₂ + y ≤ n₁ + x) := by
  have p1 : pr b₁ b₂ x y b₁ = x := by simp [pr]
  have p2 : pr b₁ b₂ x y b₂ = y := by simp [pr, hne.symm]
  have p3 : ∀ b, b ≠ b₁ → b ≠ b₂ → pr b₁ b₂ x y b = ⊤ := fun b h1 h2 => by simp [pr, h1, h2]
  rw [mem_field_iff]
  constructor
  · rintro ⟨b, ⟨hlt, hmin⟩, hq⟩
    change m c b + pr b₁ b₂ x y b < ⊤ at hlt
    by_cases hb1 : b = b₁
    · subst hb1
      have := hmin b₂
      change m c b + pr b b₂ x y b ≤ m c b₂ + pr b b₂ x y b₂ at this
      rw [p1, p2, h₁, h₂] at this
      norm_cast at this
      exact Or.inl ⟨hq, this⟩
    · by_cases hb2 : b = b₂
      · subst hb2
        have := hmin b₁
        change m c b + pr b₁ b x y b ≤ m c b₁ + pr b₁ b x y b₁ at this
        rw [p1, p2, h₁, h₂] at this
        norm_cast at this
        exact Or.inr ⟨hq, this⟩
      · rw [p3 b hb1 hb2] at hlt; simp at hlt
  · rintro (⟨hq, hle⟩ | ⟨hq, hle⟩)
    · refine ⟨b₁, ⟨?_, fun b' => ?_⟩, hq⟩
      · change m c b₁ + pr b₁ b₂ x y b₁ < ⊤
        rw [p1, h₁]; exact ENat.add_lt_top.2 ⟨ENat.natCast_lt_top _, ENat.natCast_lt_top _⟩
      · change m c b₁ + pr b₁ b₂ x y b₁ ≤ m c b' + pr b₁ b₂ x y b'
        by_cases hb1 : b' = b₁
        · rw [hb1]
        · by_cases hb2 : b' = b₂
          · rw [hb2, p1, p2, h₁, h₂]; exact_mod_cast hle
          · rw [p3 b' hb1 hb2]; simp
    · refine ⟨b₂, ⟨?_, fun b' => ?_⟩, hq⟩
      · change m c b₂ + pr b₁ b₂ x y b₂ < ⊤
        rw [p2, h₂]; exact ENat.add_lt_top.2 ⟨ENat.natCast_lt_top _, ENat.natCast_lt_top _⟩
      · change m c b₂ + pr b₁ b₂ x y b₂ ≤ m c b' + pr b₁ b₂ x y b'
        by_cases hb1 : b' = b₁
        · rw [hb1, p1, p2, h₁, h₂]; exact_mod_cast hle
        · by_cases hb2 : b' = b₂
          · rw [hb2]
          · rw [p3 b' hb1 hb2]; simp

/-- **Necessity, core.** Agreement of fields on a class `Adm` of penalties containing the
point penalties and the pair penalties whose finite values are least costs of `c` or of `c'`
already forces the same least record. -/
theorem sameRecord_of_adm {c c' : Q → B → ℕ∞} (Adm : (B → ℕ∞) → Prop)
    (hpt : ∀ b, Adm (pt b))
    (hpr : ∀ b₁ b₂ a a', Adm (pr b₁ b₂ (m c a).toNat (m c a').toNat) ∧
      Adm (pr b₁ b₂ (m c' a).toNat (m c' a').toNat))
    (hfield : ∀ ρ, Adm ρ → field c ρ = field c' ρ) : SameRecord c c' := by
  have hF : ∀ b, Feas c b ↔ Feas c' b := by
    intro b
    have key : ∀ (d d' : Q → B → ℕ∞), field d (pt b) = field d' (pt b) → Feas d b → Feas d' b := by
      intro d d' he hf
      obtain ⟨q, hq⟩ := exists_eq_m hf
      have : q ∈ field d (pt b) := mem_field_pt.2 ⟨hf, hq⟩
      rw [he] at this
      exact (mem_field_pt.1 this).1
    exact ⟨key c c' (hfield _ (hpt b)), key c' c (hfield _ (hpt b)).symm⟩
  have hS : ∀ b, Feas c b → S c b = S c' b := by
    intro b hb
    ext q
    have := Set.ext_iff.1 (hfield _ (hpt b)) q
    rw [mem_field_pt, mem_field_pt] at this
    have hb' := (hF b).1 hb
    simpa [hb, hb'] using this
  refine ⟨hF, hS, ?_⟩
  -- the pair comparison
  have pair : ∀ a₁ a₂, Feas c a₁ → Feas c a₂ → S c a₁ ≠ S c a₂ →
      ((m c a₁).toNat : ℤ) - (m c' a₁).toNat = ((m c a₂).toNat : ℤ) - (m c' a₂).toNat := by
    intro a₁ a₂ f₁ f₂ hSne
    have hne : a₁ ≠ a₂ := fun h => hSne (h ▸ rfl)
    have e₁ : m c a₁ = ((m c a₁).toNat : ℕ∞) := (ENat.natCast_toNat (feas_iff.1 f₁).ne).symm
    have e₂ : m c a₂ = ((m c a₂).toNat : ℕ∞) := (ENat.natCast_toNat (feas_iff.1 f₂).ne).symm
    have e₁' : m c' a₁ = ((m c' a₁).toNat : ℕ∞) :=
      (ENat.natCast_toNat (feas_iff.1 ((hF a₁).1 f₁)).ne).symm
    have e₂' : m c' a₂ = ((m c' a₂).toNat : ℕ∞) :=
      (ENat.natCast_toNat (feas_iff.1 ((hF a₂).1 f₂)).ne).symm
    set n₁ := (m c a₁).toNat
    set n₂ := (m c a₂).toNat
    set n₁' := (m c' a₁).toNat
    set n₂' := (m c' a₂).toNat
    have hS₁ := hS a₁ f₁
    have hS₂ := hS a₂ f₂
    have A : ∀ q, ((q ∈ S c a₁ ∧ n₁ + n₂ ≤ n₂ + n₁) ∨ (q ∈ S c a₂ ∧ n₂ + n₁ ≤ n₁ + n₂)) ↔
        ((q ∈ S c a₁ ∧ n₁' + n₂ ≤ n₂' + n₁) ∨ (q ∈ S c a₂ ∧ n₂' + n₁ ≤ n₁' + n₂)) := by
      intro q
      have := Set.ext_iff.1 (hfield _ (hpr a₁ a₂ a₂ a₁).1) q
      rw [mem_field_pr hne e₁ e₂, mem_field_pr hne e₁' e₂', ← hS₁, ← hS₂] at this
      exact this
    have A' : ∀ q, ((q ∈ S c a₁ ∧ n₁ + n₂' ≤ n₂ + n₁') ∨ (q ∈ S c a₂ ∧ n₂ + n₁' ≤ n₁ + n₂')) ↔
        ((q ∈ S c a₁ ∧ n₁' + n₂' ≤ n₂' + n₁') ∨ (q ∈ S c a₂ ∧ n₂' + n₁' ≤ n₁' + n₂')) := by
      intro q
      have := Set.ext_iff.1 (hfield _ (hpr a₁ a₂ a₂ a₁).2) q
      rw [mem_field_pr hne e₁ e₂, mem_field_pr hne e₁' e₂', ← hS₁, ← hS₂] at this
      exact this
    by_contra hcon
    apply hSne
    ext q
    have t1 : n₁ + n₂ ≤ n₂ + n₁ := by omega
    have t2 : n₂ + n₁ ≤ n₁ + n₂ := by omega
    have t3 : n₁' + n₂' ≤ n₂' + n₁' := by omega
    have t4 : n₂' + n₁' ≤ n₁' + n₂' := by omega
    have hA := A q
    have hA' := A' q
    rcases lt_or_gt_of_ne (show (n₁ : ℤ) + n₂' ≠ n₁' + n₂ by omega) with hlt | hlt
    · have u1 : ¬ n₁' + n₂ ≤ n₂' + n₁ := by omega
      have u2 : n₂' + n₁ ≤ n₁' + n₂ := by omega
      have u3 : n₁ + n₂' ≤ n₂ + n₁' := by omega
      have u4 : ¬ n₂ + n₁' ≤ n₁ + n₂' := by omega
      simp only [t1, t2, u1, u2, and_true, and_false, false_or] at hA
      simp only [t3, t4, u3, u4, and_true, and_false, or_false] at hA'
      exact hA'.trans hA
    · have u1 : n₁' + n₂ ≤ n₂' + n₁ := by omega
      have u2 : ¬ n₂' + n₁ ≤ n₁' + n₂ := by omega
      have u3 : ¬ n₁ + n₂' ≤ n₂ + n₁' := by omega
      have u4 : n₂ + n₁' ≤ n₁ + n₂' := by omega
      simp only [t1, t2, u1, u2, and_true, and_false, or_false] at hA
      simp only [t3, t4, u3, u4, and_true, and_false, false_or] at hA'
      exact hA.symm.trans hA'.symm
  rintro ⟨b₁, b₂, f₁, f₂, hne⟩
  refine ⟨((m c b₁).toNat : ℤ) - (m c' b₁).toNat, fun b hb => ?_⟩
  by_cases h : S c b = S c b₁
  · have h2 : S c b ≠ S c b₂ := h ▸ hne
    have := pair b b₂ hb f₂ h2
    have := pair b₁ b₂ f₁ f₂ hne
    omega
  · have := pair b b₁ hb f₁ h
    omega

/-! ## The theorem -/

/-- **Exactness of the least record.** Two cost tables give the same penalized field under
every penalty iff they have the same feasible set, the same argmin sets at feasible values,
and (once two feasible argmin sets differ) least costs equal up to an integer shift. -/
theorem field_eq_iff_sameRecord (c c' : Q → B → ℕ∞) :
    (∀ ρ : B → ℕ∞, field c ρ = field c' ρ) ↔ SameRecord c c' :=
  ⟨fun h => sameRecord_of_adm (fun _ => True) (fun _ => trivial)
      (fun _ _ _ _ => ⟨trivial, trivial⟩) (fun ρ _ => h ρ),
    fun h ρ => field_eq_of_sameRecord h ρ⟩

/-- The same theorem with the record written out. -/
theorem field_eq_iff (c c' : Q → B → ℕ∞) :
    (∀ ρ : B → ℕ∞, field c ρ = field c' ρ) ↔
      ((∀ b, Feas c b ↔ Feas c' b) ∧ (∀ b, Feas c b → S c b = S c' b) ∧
        ((∃ b₁ b₂, Feas c b₁ ∧ Feas c b₂ ∧ S c b₁ ≠ S c b₂) →
          ∃ k : ℤ, ∀ b, Feas c b → ((m c b).toNat : ℤ) = ((m c' b).toNat : ℤ) + k)) :=
  field_eq_iff_sameRecord c c'

/-! ## Bounded penalties -/

lemma m_le_of_bound {c : Q → B → ℕ∞} {K : ℕ} (hc : ∀ q b, c q b < ⊤ → c q b ≤ K) (b : B) :
    (m c b).toNat ≤ K := by
  by_cases hb : Feas c b
  · obtain ⟨q, hq⟩ := exists_eq_m hb
    have hfin : c q b < ⊤ := hq ▸ feas_iff.1 hb
    have h := hc q b hfin
    rw [hq] at h
    have := ENat.toNat_le_toNat h (ENat.natCast_ne_top K)
    simpa using this
  · rw [feas_iff, not_lt, top_le_iff] at hb
    simp [hb]

lemma bounded_pt (K : ℕ) (b : B) : Bounded K (pt b) := fun b' => by
  by_cases h : b' = b <;> simp [pt, h]

lemma bounded_pr {K : ℕ} (b₁ b₂ : B) {x y : ℕ} (hx : x ≤ K) (hy : y ≤ K) :
    Bounded K (pr b₁ b₂ x y) := fun b => by
  by_cases h1 : b = b₁
  · right; simpa [pr, h1] using hx
  · by_cases h2 : b = b₂
    · subst h2; right; simpa [pr, h1] using hy
    · left; simp [pr, h1, h2]

/-- **Bounded corollary.** If every finite cost of both tables lies in `{0, …, K}`, penalties
with values in `{0, …, K, ⊤}` already give the exact equivalence. -/
theorem field_eq_bounded_iff_sameRecord {c c' : Q → B → ℕ∞} (K : ℕ)
    (hc : ∀ q b, c q b < ⊤ → c q b ≤ K) (hc' : ∀ q b, c' q b < ⊤ → c' q b ≤ K) :
    (∀ ρ : B → ℕ∞, Bounded K ρ → field c ρ = field c' ρ) ↔ SameRecord c c' :=
  ⟨fun h => sameRecord_of_adm (Bounded K) (bounded_pt K)
      (fun b₁ b₂ a a' => ⟨bounded_pr b₁ b₂ (m_le_of_bound hc a) (m_le_of_bound hc a'),
        bounded_pr b₁ b₂ (m_le_of_bound hc' a) (m_le_of_bound hc' a')⟩) h,
    fun h ρ _ => field_eq_of_sameRecord h ρ⟩

/-! ## Rankings on arbitrary explanation types (the B028 setting) -/

section General

variable {E E' α β : Type*}

/-- The joint `(q, r)` min-marginal of a B028 ranking, as a cost table. -/
noncomputable def joint (κ : E → ℕ∞) (q : E → α) (r : E → β) : α → β → ℕ∞ :=
  fun a b => B028.Discrimination.projCost κ (fun e => (q e, r e)) (a, b)

/-- **Bridge.** The B028 revised field `field (κ + ρ ∘ r) q` is the penalized field of the
joint min-marginal table. -/
theorem B028_field_add_eq (κ : E → ℕ∞) (q : E → α) (r : E → β) (ρ : β → ℕ∞) :
    B028.Discrimination.field (κ + ρ ∘ r) q = field (joint κ q r) ρ := by
  rw [field_eq_B028]
  apply B028.Discrimination.field_eq_of_projCost_eq
  funext a
  rw [B028.Discrimination.projCost_add_comp, B028.Discrimination.projCost_add_comp]
  congr 1
  funext b
  congr 1
  symm
  apply B028.Discrimination.projCost_eq_of
  · exact ⟨(a, b), rfl, rfl⟩
  · rintro ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact le_rfl

/-- **Exactness for B028 rankings.** Two rankings, on any explanation types, give the same
revised `q`-field under every penalty on `r` iff their joint min-marginal tables have the same
least record. -/
theorem B028_field_add_eq_iff (κ : E → ℕ∞) (q : E → α) (r : E → β)
    (κ' : E' → ℕ∞) (q' : E' → α) (r' : E' → β) :
    (∀ ρ : β → ℕ∞, B028.Discrimination.field (κ + ρ ∘ r) q =
        B028.Discrimination.field (κ' + ρ ∘ r') q') ↔
      SameRecord (joint κ q r) (joint κ' q' r') := by
  simp only [B028_field_add_eq]
  exact field_eq_iff_sameRecord _ _

end General

/-! ## Separating example: the penalty bound must reach the cost spread -/

/-- At `r = true` both answers cost `0`; at `r = false` only the answer `true` is feasible, at
cost `n`. So `S false = {true} ⊂ S true = univ` and `m false - m true = n`. -/
def cK (n : ℕ) : Bool → Bool → ℕ∞ := fun q b => if b then 0 else if q then n else ⊤

lemma cK_ge (n : ℕ) (q : Bool) : (n : ℕ∞) ≤ cK n q false := by
  cases q <;> simp [cK]

/-- Under penalties bounded by `K ≤ n` the field of `cK n` does not depend on `n`. -/
lemma field_cK {n K : ℕ} (hn : K ≤ n) {ρ : Bool → ℕ∞} (hρ : Bounded K ρ) :
    field (cK n) ρ = {q | ρ true ≠ ⊤ ∨ (ρ false ≠ ⊤ ∧ q = true)} := by
  ext q
  simp only [field, mem_ofPred_eq]
  constructor
  · rintro ⟨b, hlt, -⟩
    cases b
    · right
      cases q
      · simp [cK] at hlt
      · exact ⟨fun h => by simp [h] at hlt, rfl⟩
    · left
      intro h; simp [h] at hlt
  · intro h
    by_cases ht : ρ true = ⊤
    · obtain ⟨hf, rfl⟩ : ρ false ≠ ⊤ ∧ q = true := h.resolve_left (not_not.2 ht)
      have e : cK n true false = n := by simp [cK]
      refine ⟨false, ?_, fun q' b' => ?_⟩
      · rw [e]; exact ENat.add_lt_top.2 ⟨ENat.natCast_lt_top _, lt_top_iff_ne_top.2 hf⟩
      · cases b'
        · rw [e]; exact add_le_add (cK_ge n q') le_rfl
        · simp [cK, ht]
    · have e : ∀ q, cK n q true = 0 := fun q => by simp [cK]
      refine ⟨true, ?_, fun q' b' => ?_⟩
      · rw [e, zero_add]; exact lt_top_iff_ne_top.2 ht
      · cases b'
        · have hK : ρ true ≤ K := (hρ true).resolve_left ht
          calc cK n q true + ρ true = ρ true := by rw [e, zero_add]
            _ ≤ K := hK
            _ ≤ n := by exact_mod_cast hn
            _ ≤ cK n q' false := cK_ge n q'
            _ ≤ cK n q' false + ρ false := le_self_add
        · rw [e, e]

lemma m_cK_true (n : ℕ) : m (cK n) true = 0 := by simp [m, cK]

lemma m_cK_false (n : ℕ) : m (cK n) false = n := by simp [m, cK, iInf_bool_eq]

lemma not_mem_S_cK_false (n : ℕ) : false ∉ S (cK n) false := by
  simp [S, m_cK_false, cK]

lemma mem_S_cK_true (n : ℕ) (q : Bool) : q ∈ S (cK n) true := by
  simp [S, m_cK_true, cK]

/-- **Separating example.** `cK (K+1)` and `cK K` have nested argmin sets and least-cost
differences `K+1` and `K`; every finite cost of both is at most `K+1`. Penalties with finite
values up to `K` give them the same field, penalties up to `K+1` do not. -/
theorem bound_must_reach_spread (K : ℕ) :
    (∀ ρ : Bool → ℕ∞, Bounded K ρ → field (cK (K + 1)) ρ = field (cK K) ρ) ∧
    ¬ (∀ ρ : Bool → ℕ∞, Bounded (K + 1) ρ → field (cK (K + 1)) ρ = field (cK K) ρ) := by
  refine ⟨fun ρ hρ => by rw [field_cK (Nat.le_succ K) hρ, field_cK le_rfl hρ], fun h => ?_⟩
  have hne : (false : Bool) ≠ true := by decide
  have he := Set.ext_iff.1 (h (pr false true 0 (K + 1))
    (bounded_pr false true (Nat.zero_le _) le_rfl)) false
  rw [mem_field_pr hne (m_cK_false (K + 1)) (m_cK_true (K + 1)),
    mem_field_pr hne (m_cK_false K) (m_cK_true K)] at he
  have h1 := mem_S_cK_true (K + 1) false
  have h2 := not_mem_S_cK_false K
  have : ¬ (0 + (K + 1) ≤ K + 0) := by omega
  simp only [h1, h2, this, false_and, and_false, or_false, true_and] at he
  exact he.1 (by omega)

/-! ## A boundary case of the main theorem: the shift clause is vacuous -/

/-- Costs independent of `b`: answer `true` costs `0`, answer `false` costs `5`. -/
def c₁ : Bool → Bool → ℕ∞ := fun q _ => if q then 0 else 5
/-- Least costs `0` at `true` and `3` at `false` (not a shift of `c₁`'s `0, 0`). -/
def c₂ : Bool → Bool → ℕ∞ := fun q b => if q then (if b then 0 else 3) else 7

/-- When every feasible argmin set is the same, the least costs are not part of the record:
`c₁` and `c₂` give the same field under every penalty although their least costs `(0, 0)`
and `(0, 3)` differ by no constant. -/
theorem const_S_example : ∀ ρ, field c₁ ρ = field c₂ ρ := by
  have f₁ : ∀ b, Feas c₁ b := fun b => ⟨true, by simp [c₁]⟩
  have f₂ : ∀ b, Feas c₂ b := fun b => ⟨true, by
    cases b <;> simp [c₂]; simpa using ENat.natCast_lt_top 3⟩
  have m₁ : ∀ b, m c₁ b = 0 := fun b => by simp [m, c₁, iInf_bool_eq]
  have m₂ : ∀ b, m c₂ b = if b then 0 else 3 := fun b => by
    cases b <;> simp [m, c₂, iInf_bool_eq] <;> norm_num
  have S₁ : ∀ b, S c₁ b = {true} := fun b => by
    ext q; cases q <;> simp [S, m₁, c₁]
  have S₂ : ∀ b, S c₂ b = {true} := fun b => by
    ext q; cases q <;> cases b <;> simp [S, m₂, c₂]
  refine (field_eq_iff_sameRecord c₁ c₂).2 ⟨fun b => ⟨fun _ => f₂ b, fun _ => f₁ b⟩,
    fun b _ => by rw [S₁, S₂], ?_⟩
  rintro ⟨b₁, b₂, -, -, h⟩
  exact absurd (by rw [S₁, S₁]) h

end B049.PenalizedField
