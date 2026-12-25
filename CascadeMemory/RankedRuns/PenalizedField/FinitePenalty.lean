import Mathlib
import CascadeMemory.RankedRuns.PenalizedField.LeastRecord

/-!
# Penalized fields under finite penalties

Same setting as `RankedRuns/PenalizedField/LeastRecord.lean`, but penalties take finite values only: `ρ : B → ℕ`, used
as `finPen ρ : B → ℕ∞`. Two tables have the same field under every finite penalty iff they have the same record
`SameRecordFin` (`field_fin_eq_iff`), in which the feasibility of each value counts only when the argmin sets vary. It
suffices that the fields agree locally, for penalties up to one above some bound on the least costs of any two values
(`sameRecordFin_of_localAgree`).

`SameRecord` implies `SameRecordFin` (`sameRecordFin_of_sameRecord`) but not conversely: a penalty with the value `⊤`
can separate tables that no finite penalty does (`top_needed`). Penalties up to a bound on all finite costs can fail to
separate tables that penalties up to one more do (`finite_bound_must_exceed_cost`).
-/

namespace Cascade.RankedRuns.PenalizedField.FinitePenalty

open Set PenalizedField

variable {Q B : Type*}

/-- A finite penalty, coerced into `ℕ∞`. -/
def finPen (ρ : B → ℕ) : B → ℕ∞ := fun b => (ρ b : ℕ∞)

/-- The argmin sets are the same at every feasible value. -/
def SConst (c : Q → B → ℕ∞) : Prop := ∀ b₁ b₂, Feas c b₁ → Feas c b₂ → S c b₁ = S c b₂

/-- The record for finite penalties: whether some value is feasible; when the argmin sets of `c`
are constant, those of `c'` are constant too and the common sets agree; otherwise the full
`SameRecord`. -/
def SameRecordFin (c c' : Q → B → ℕ∞) : Prop :=
  ((∃ b, Feas c b) ↔ (∃ b, Feas c' b)) ∧
  (SConst c → SConst c' ∧ ∀ b b', Feas c b → Feas c' b' → S c b = S c' b') ∧
  (¬ SConst c → SameRecord c c')

/-! ## Basic facts -/

lemma lt_add_of_nat {a : ℕ∞} {n x L : ℕ} (h : n + x < L) :
    (n : ℕ∞) + (x : ℕ∞) < a + (L : ℕ∞) :=
  lt_of_lt_of_le (by exact_mod_cast h) le_add_self

lemma le_add_of_nat {a : ℕ∞} {n x L : ℕ} (h : n + x ≤ L) :
    (n : ℕ∞) + (x : ℕ∞) ≤ a + (L : ℕ∞) :=
  le_trans (by exact_mod_cast h) le_add_self

lemma cast_add_le {n x n' x' : ℕ} (h : n + x ≤ n' + x') :
    (n : ℕ∞) + (x : ℕ∞) ≤ (n' : ℕ∞) + (x' : ℕ∞) := by exact_mod_cast h

lemma cast_add_lt_top (n x : ℕ) : (n : ℕ∞) + (x : ℕ∞) < ⊤ :=
  ENat.add_lt_top.2 ⟨ENat.natCast_lt_top _, ENat.natCast_lt_top _⟩

lemma best_nonempty_fin {c : Q → B → ℕ∞} {b : B} (hb : Feas c b) (ρ : B → ℕ) :
    (RankedRuns.Field.Best (m c + finPen ρ)).Nonempty :=
  (RankedRuns.Field.best_nonempty_iff _).2
    ⟨b, ENat.add_lt_top.2 ⟨feas_iff.1 hb, ENat.natCast_lt_top _⟩⟩

lemma field_nonempty_iff (c : Q → B → ℕ∞) (ρ : B → ℕ) :
    (field c (finPen ρ)).Nonempty ↔ ∃ b, Feas c b := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨b, hb, -⟩ := mem_field_iff.1 hq
    exact ⟨b, feas_of_mem_best hb⟩
  · rintro ⟨b, hb⟩
    obtain ⟨b', hb'⟩ := best_nonempty_fin hb ρ
    obtain ⟨q, hq⟩ := S_nonempty (feas_of_mem_best hb')
    exact ⟨q, mem_field_iff.2 ⟨b', hb', hq⟩⟩

lemma field_eq_of_SConst {c : Q → B → ℕ∞} (hc : SConst c) {b₀ : B} (h₀ : Feas c b₀)
    (ρ : B → ℕ) : field c (finPen ρ) = S c b₀ := by
  rw [field_of_const fun b hb => hc b b₀ hb h₀]
  exact Set.sep_eq_self_iff_mem_true.2 fun _ _ => ⟨b₀, h₀, ENat.natCast_lt_top _⟩

lemma field_eq_S_of_unique {c : Q → B → ℕ∞} {ρ : B → ℕ∞} {b : B} (hb : m c b + ρ b < ⊤)
    (h : ∀ b', b' ≠ b → m c b + ρ b < m c b' + ρ b') : field c ρ = S c b := by
  ext q
  rw [mem_field_iff]
  constructor
  · rintro ⟨b', ⟨-, hmin⟩, hq⟩
    by_cases hb' : b' = b
    · subst hb'; exact hq
    · have := hmin b
      change m c b' + ρ b' ≤ m c b + ρ b at this
      exact absurd this (not_le.2 (h b' hb'))
  · intro hq
    refine ⟨b, ⟨hb, fun b' => ?_⟩, hq⟩
    change m c b + ρ b ≤ m c b' + ρ b'
    by_cases hb' : b' = b
    · rw [hb']
    · exact (h b' hb').le

lemma S_subset_field {c : Q → B → ℕ∞} {ρ : B → ℕ∞} {b : B} (hb : m c b + ρ b < ⊤)
    (h : ∀ b', m c b + ρ b ≤ m c b' + ρ b') : S c b ⊆ field c ρ :=
  fun _ hq => mem_field_iff.2 ⟨b, ⟨hb, h⟩, hq⟩

lemma field_congr_of_not_feas {c : Q → B → ℕ∞} {b : B} (hb : ¬ Feas c b) {ρ ρ' : B → ℕ∞}
    (h : ∀ b', b' ≠ b → ρ b' = ρ' b') : field c ρ = field c ρ' := by
  have htop : ∀ q, c q b = ⊤ := fun q => by
    by_contra hq; exact hb ⟨q, lt_top_iff_ne_top.2 hq⟩
  have key : ∀ (ρ ρ' : B → ℕ∞), (∀ b', b' ≠ b → ρ b' = ρ' b') → field c ρ ⊆ field c ρ' := by
    rintro ρ ρ' h q ⟨b₀, hlt, hmin⟩
    have hb₀ : b₀ ≠ b := by
      rintro rfl; rw [htop q, top_add] at hlt; exact lt_irrefl _ hlt
    refine ⟨b₀, by rwa [← h b₀ hb₀], fun q' b' => ?_⟩
    rw [← h b₀ hb₀]
    by_cases hb' : b' = b
    · subst hb'; rw [htop q', top_add]; exact le_top
    · rw [← h b' hb']; exact hmin q' b'
  exact Subset.antisymm (key ρ ρ' h) (key ρ' ρ fun b' hb' => (h b' hb').symm)

/-! ## Finite point and pair penalties -/

open Classical in
/-- `0` at `b`, `L` elsewhere. -/
noncomputable def ptF (b : B) (L : ℕ) : B → ℕ := fun b' => if b' = b then 0 else L

open Classical in
/-- `x` at `b₁`, `y` at `b₂`, `L` elsewhere. -/
noncomputable def prF (b₁ b₂ : B) (x y L : ℕ) : B → ℕ :=
  fun b => if b = b₁ then x else if b = b₂ then y else L

lemma ptF_le {b : B} {L : ℕ} (b' : B) : ptF b L b' ≤ L := by
  unfold ptF; split_ifs <;> omega

lemma prF_le {b₁ b₂ : B} {x y L K : ℕ} (hx : x ≤ K) (hy : y ≤ K) (hL : L ≤ K) (b : B) :
    prF b₁ b₂ x y L b ≤ K := by
  unfold prF; split_ifs <;> omega

lemma finPen_ptF_self (b : B) (L : ℕ) : finPen (ptF b L) b = 0 := by simp [finPen, ptF]

lemma finPen_ptF_ne {b b' : B} (L : ℕ) (h : b' ≠ b) : finPen (ptF b L) b' = L := by
  simp [finPen, ptF, h]

lemma finPen_prF_left (b₁ b₂ : B) (x y L : ℕ) : finPen (prF b₁ b₂ x y L) b₁ = x := by
  simp [finPen, prF]

lemma finPen_prF_right {b₁ b₂ : B} (hne : b₁ ≠ b₂) (x y L : ℕ) :
    finPen (prF b₁ b₂ x y L) b₂ = y := by
  simp [finPen, prF, hne.symm]

lemma finPen_prF_other {b₁ b₂ b : B} (h1 : b ≠ b₁) (h2 : b ≠ b₂) (x y L : ℕ) :
    finPen (prF b₁ b₂ x y L) b = L := by
  simp [finPen, prF, h1, h2]

lemma field_ptF {c : Q → B → ℕ∞} {b : B} {n L : ℕ} (hn : m c b = n) (hL : n < L) :
    field c (finPen (ptF b L)) = S c b := by
  apply field_eq_S_of_unique
  · rw [finPen_ptF_self, hn]; exact ENat.add_lt_top.2 ⟨ENat.natCast_lt_top _, by simp⟩
  · intro b' hb'
    rw [finPen_ptF_self, finPen_ptF_ne L hb', hn, add_zero]
    exact lt_of_lt_of_le (by exact_mod_cast hL) le_add_self

lemma mem_field_prF {c : Q → B → ℕ∞} {b₁ b₂ : B} (hne : b₁ ≠ b₂) {n₁ n₂ : ℕ}
    (h₁ : m c b₁ = n₁) (h₂ : m c b₂ = n₂) {x y L : ℕ} (hL : n₁ + x < L ∨ n₂ + y < L) {q : Q} :
    q ∈ field c (finPen (prF b₁ b₂ x y L)) ↔
      (q ∈ S c b₁ ∧ n₁ + x ≤ n₂ + y) ∨ (q ∈ S c b₂ ∧ n₂ + y ≤ n₁ + x) := by
  have p1 := finPen_prF_left b₁ b₂ x y L
  have p2 := finPen_prF_right hne x y L
  rw [mem_field_iff]
  constructor
  · rintro ⟨b, ⟨-, hmin⟩, hq⟩
    have e1 := hmin b₁
    have e2 := hmin b₂
    change m c b + finPen (prF b₁ b₂ x y L) b ≤ m c b₁ + finPen (prF b₁ b₂ x y L) b₁ at e1
    change m c b + finPen (prF b₁ b₂ x y L) b ≤ m c b₂ + finPen (prF b₁ b₂ x y L) b₂ at e2
    rw [p1, h₁] at e1
    rw [p2, h₂] at e2
    by_cases hb1 : b = b₁
    · subst hb1
      rw [p1, h₁] at e2
      norm_cast at e2
      exact Or.inl ⟨hq, e2⟩
    · by_cases hb2 : b = b₂
      · subst hb2
        rw [p2, h₂] at e1
        norm_cast at e1
        exact Or.inr ⟨hq, e1⟩
      · exfalso
        rw [finPen_prF_other hb1 hb2] at e1 e2
        have l1 : ((L : ℕ) : ℕ∞) ≤ (n₁ : ℕ∞) + x := le_trans le_add_self e1
        have l2 : ((L : ℕ) : ℕ∞) ≤ (n₂ : ℕ∞) + y := le_trans le_add_self e2
        norm_cast at l1 l2
        omega
  · rintro (⟨hq, hle⟩ | ⟨hq, hle⟩)
    · refine ⟨b₁, ⟨?_, fun b' => ?_⟩, hq⟩
      · change m c b₁ + finPen (prF b₁ b₂ x y L) b₁ < ⊤
        rw [p1, h₁]; exact cast_add_lt_top _ _
      · change m c b₁ + finPen (prF b₁ b₂ x y L) b₁ ≤ m c b' + finPen (prF b₁ b₂ x y L) b'
        by_cases hb1 : b' = b₁
        · rw [hb1]
        · by_cases hb2 : b' = b₂
          · rw [hb2, p1, p2, h₁, h₂]; exact cast_add_le hle
          · rw [finPen_prF_other hb1 hb2, p1, h₁]; exact le_add_of_nat (by omega)
    · refine ⟨b₂, ⟨?_, fun b' => ?_⟩, hq⟩
      · change m c b₂ + finPen (prF b₁ b₂ x y L) b₂ < ⊤
        rw [p2, h₂]; exact cast_add_lt_top _ _
      · change m c b₂ + finPen (prF b₁ b₂ x y L) b₂ ≤ m c b' + finPen (prF b₁ b₂ x y L) b'
        by_cases hb1 : b' = b₁
        · rw [hb1, p1, p2, h₁, h₂]; exact cast_add_le hle
        · by_cases hb2 : b' = b₂
          · rw [hb2]
          · rw [finPen_prF_other hb1 hb2, p2, h₂]; exact le_add_of_nat (by omega)

lemma S_eq_of_not_feas_core {c c' : Q → B → ℕ∞} {K : ℕ}
    (H : ∀ ρ : B → ℕ, (∀ b, ρ b ≤ K + 1) → field c (finPen ρ) = field c' (finPen ρ))
    {b b₂ : B} (hne : b ≠ b₂) {n n₂ : ℕ} (hn : m c b = n) (hn₂ : m c b₂ = n₂)
    (hK : n ≤ K) (hK₂ : n₂ ≤ K) (hb' : ¬ Feas c' b) : S c b = S c b₂ := by
  have swap : ∀ x x' y, x ≤ K + 1 → x' ≤ K + 1 → y ≤ K + 1 →
      field c (finPen (prF b b₂ x y (K + 1))) = field c (finPen (prF b b₂ x' y (K + 1))) := by
    intro x x' y hx hx' hy
    rw [H _ (prF_le hx hy le_rfl), H _ (prF_le hx' hy le_rfl)]
    apply field_congr_of_not_feas hb'
    intro b'' h
    simp [finPen, prF, h]
  ext q
  constructor
  · intro hq
    have h0 : q ∈ field c (finPen (prF b b₂ 0 (n - n₂) (K + 1))) :=
      (mem_field_prF hne hn hn₂ (Or.inr (by omega))).2 (Or.inl ⟨hq, by omega⟩)
    rw [swap 0 (K + 1 - n) (n - n₂) (by omega) (by omega) (by omega)] at h0
    rcases (mem_field_prF hne hn hn₂ (Or.inr (by omega))).1 h0 with ⟨-, h⟩ | ⟨h, -⟩
    · omega
    · exact h
  · intro hq
    have h1 : q ∈ field c (finPen (prF b b₂ (K + 1 - n) (K + 1 - n₂) (K + 1))) := by
      refine S_subset_field ?_ ?_ hq
      · rw [finPen_prF_right hne, hn₂]; exact cast_add_lt_top _ _
      · intro b'
        by_cases h1 : b' = b
        · rw [h1, finPen_prF_right hne, finPen_prF_left, hn, hn₂]
          exact cast_add_le (by omega)
        · by_cases h2 : b' = b₂
          · rw [h2]
          · rw [finPen_prF_right hne, finPen_prF_other h1 h2, hn₂]
            exact le_add_of_nat (by omega)
    rw [swap (K + 1 - n) 0 (K + 1 - n₂) (by omega) (by omega) (by omega)] at h1
    rcases (mem_field_prF hne hn hn₂ (Or.inl (by omega))).1 h1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · omega

/-! ## Necessity from local agreement -/

/-- Agreement under finite penalties, locally bounded: for any two values there is a level `K`
bounding their least costs in both tables such that all penalties up to `K + 1` agree. -/
def LocalAgree (c c' : Q → B → ℕ∞) : Prop :=
  ∀ b₁ b₂ : B, ∃ K : ℕ, (m c b₁).toNat ≤ K ∧ (m c b₂).toNat ≤ K ∧ (m c' b₁).toNat ≤ K ∧
    (m c' b₂).toNat ≤ K ∧
    ∀ ρ : B → ℕ, (∀ b, ρ b ≤ K + 1) → field c (finPen ρ) = field c' (finPen ρ)

lemma LocalAgree.symm {c c' : Q → B → ℕ∞} (H : LocalAgree c c') : LocalAgree c' c := by
  intro b₁ b₂
  obtain ⟨K, h1, h2, h3, h4, h⟩ := H b₁ b₂
  exact ⟨K, h3, h4, h1, h2, fun ρ hρ => (h ρ hρ).symm⟩

lemma LocalAgree.exists_feas {c c' : Q → B → ℕ∞} (H : LocalAgree c c') :
    (∃ b, Feas c b) → ∃ b, Feas c' b := by
  rintro ⟨b, hb⟩
  obtain ⟨K, -, -, -, -, h⟩ := H b b
  have e := h (fun _ => 0) (fun _ => by omega)
  have hne := (field_nonempty_iff c (fun _ => 0)).2 ⟨b, hb⟩
  rw [e] at hne
  exact (field_nonempty_iff c' _).1 hne

lemma LocalAgree.S_eq_S {c c' : Q → B → ℕ∞} (H : LocalAgree c c') {b : B} (hb : Feas c b)
    (hb' : Feas c' b) : S c b = S c' b := by
  obtain ⟨K, h1, -, h3, -, h⟩ := H b b
  have e := h (ptF b (K + 1)) (fun b' => ptF_le b')
  rwa [field_ptF (m_eq_toNat hb) (by omega), field_ptF (m_eq_toNat hb') (by omega)] at e

lemma LocalAgree.S_eq_const {c c' : Q → B → ℕ∞} (H : LocalAgree c c') (hc' : SConst c')
    {b₀ b : B} (h₀ : Feas c' b₀) (hb : Feas c b) : S c b = S c' b₀ := by
  obtain ⟨K, h1, -, -, -, h⟩ := H b b
  have e := h (ptF b (K + 1)) (fun b' => ptF_le b')
  rwa [field_ptF (m_eq_toNat hb) (by omega), field_eq_of_SConst hc' h₀] at e

lemma LocalAgree.S_eq_of_not_feas {c c' : Q → B → ℕ∞} (H : LocalAgree c c') {b b₂ : B}
    (hb : Feas c b) (hb' : ¬ Feas c' b) (hb₂ : Feas c b₂) : S c b = S c b₂ := by
  by_cases hne : b = b₂
  · rw [hne]
  obtain ⟨K, h1, h2, -, -, h⟩ := H b b₂
  exact S_eq_of_not_feas_core h hne (m_eq_toNat hb) (m_eq_toNat hb₂) h1 h2 hb'

lemma LocalAgree.pair {c c' : Q → B → ℕ∞} (H : LocalAgree c c') {a₁ a₂ : B}
    (f₁ : Feas c a₁) (f₂ : Feas c a₂) (f₁' : Feas c' a₁) (f₂' : Feas c' a₂)
    (hS₁ : S c a₁ = S c' a₁) (hS₂ : S c a₂ = S c' a₂) (hS : ¬ S c a₁ ⊆ S c a₂) :
    ((m c a₁).toNat : ℤ) - (m c' a₁).toNat = ((m c a₂).toNat : ℤ) - (m c' a₂).toNat := by
  obtain ⟨q, hq₁, hq₂⟩ := Set.not_subset.1 hS
  have hne : a₁ ≠ a₂ := fun h => hq₂ (h ▸ hq₁)
  obtain ⟨K, k1, k2, k3, k4, h⟩ := H a₁ a₂
  have key (x y : ℕ) (hx : x ≤ K) (hy : y ≤ K) (h0 : x = 0 ∨ y = 0) :
      (m c a₁).toNat + x ≤ (m c a₂).toNat + y ↔ (m c' a₁).toNat + x ≤ (m c' a₂).toNat + y := by
    have := Set.ext_iff.1 (h (prF a₁ a₂ x y (K + 1)) (prF_le (by omega) (by omega) le_rfl)) q
    rw [mem_field_prF hne (m_eq_toNat f₁) (m_eq_toNat f₂) (by omega),
      mem_field_prF hne (m_eq_toNat f₁') (m_eq_toNat f₂') (by omega), ← hS₁, ← hS₂] at this
    simpa only [hq₁, hq₂, true_and, false_and, or_false] using this
  have := key ((m c a₂).toNat - (m c a₁).toNat) ((m c a₁).toNat - (m c a₂).toNat) (by omega) (by omega) (by omega)
  have := key ((m c' a₂).toNat - (m c' a₁).toNat) ((m c' a₁).toNat - (m c' a₂).toNat) (by omega) (by omega)
    (by omega)
  omega

theorem sameRecordFin_of_localAgree {c c' : Q → B → ℕ∞} (H : LocalAgree c c') :
    SameRecordFin c c' := by
  have hE : (∃ b, Feas c b) ↔ (∃ b, Feas c' b) := ⟨H.exists_feas, H.symm.exists_feas⟩
  refine ⟨hE, fun hc => ?_, fun hc => ?_⟩
  · have hc' : SConst c' := by
      intro a₁ a₂ f₁ f₂
      obtain ⟨b₀, h₀⟩ := hE.2 ⟨a₁, f₁⟩
      rw [H.symm.S_eq_const hc h₀ f₁, H.symm.S_eq_const hc h₀ f₂]
    exact ⟨hc', fun b b' hb hb' => H.S_eq_const hc' hb' hb⟩
  · have hF : ∀ b, Feas c b ↔ Feas c' b := by
      intro b
      constructor
      · intro hb
        by_contra hb'
        apply hc
        intro a₁ a₂ f₁ f₂
        rw [← H.S_eq_of_not_feas hb hb' f₁, ← H.S_eq_of_not_feas hb hb' f₂]
      · intro hb'
        by_contra hb
        apply hc
        have hc' : SConst c' := by
          intro a₁ a₂ f₁ f₂
          rw [← H.symm.S_eq_of_not_feas hb' hb f₁, ← H.symm.S_eq_of_not_feas hb' hb f₂]
        intro a₁ a₂ f₁ f₂
        rw [H.S_eq_const hc' hb' f₁, H.S_eq_const hc' hb' f₂]
    have hS : ∀ b, Feas c b → S c b = S c' b := fun b hb => H.S_eq_S hb ((hF b).1 hb)
    exact ⟨hF, hS, exists_shift fun a₁ a₂ f₁ f₂ hne =>
      H.pair f₁ f₂ ((hF a₁).1 f₁) ((hF a₂).1 f₂) (hS a₁ f₁) (hS a₂ f₂) hne⟩

/-! ## Sufficiency and the theorems -/

theorem field_eq_of_sameRecordFin {c c' : Q → B → ℕ∞} (h : SameRecordFin c c') (ρ : B → ℕ) :
    field c (finPen ρ) = field c' (finPen ρ) := by
  obtain ⟨hE, hconst, hnon⟩ := h
  by_cases hc : SConst c
  · obtain ⟨hc', hSS⟩ := hconst hc
    by_cases hex : ∃ b, Feas c b
    · obtain ⟨b, hb⟩ := hex
      obtain ⟨b', hb'⟩ := hE.1 ⟨b, hb⟩
      rw [field_eq_of_SConst hc hb ρ, field_eq_of_SConst hc' hb' ρ, hSS b b' hb hb']
    · have hex' : ¬ ∃ b, Feas c' b := fun h => hex (hE.2 h)
      rw [Set.not_nonempty_iff_eq_empty.1 (fun h => hex ((field_nonempty_iff c ρ).1 h)),
        Set.not_nonempty_iff_eq_empty.1 (fun h => hex' ((field_nonempty_iff c' ρ).1 h))]
  · exact field_eq_of_sameRecord (hnon hc) _

theorem field_fin_eq_iff (c c' : Q → B → ℕ∞) :
    (∀ ρ : B → ℕ, field c (finPen ρ) = field c' (finPen ρ)) ↔ SameRecordFin c c' := by
  refine ⟨fun h => sameRecordFin_of_localAgree fun b₁ b₂ => ?_,
    fun h ρ => field_eq_of_sameRecordFin h ρ⟩
  exact ⟨(m c b₁).toNat + (m c b₂).toNat + (m c' b₁).toNat + (m c' b₂).toNat,
    by omega, by omega, by omega, by omega, fun ρ _ => h ρ⟩

theorem sameRecordFin_of_sameRecord {c c' : Q → B → ℕ∞} (h : SameRecord c c') :
    SameRecordFin c c' :=
  (field_fin_eq_iff c c').1 fun ρ => field_eq_of_sameRecord h _

/-! ## Examples -/

/-- All costs `0`. -/
def cZero : Bool → Bool → ℕ∞ := fun _ _ => 0
/-- Cost `0` at `true`; `false` infeasible. -/
def cHalf : Bool → Bool → ℕ∞ := fun _ b => if b then 0 else ⊤

lemma feas_cHalf_true : Feas cHalf «true» := ⟨true, by simp [cHalf]⟩
lemma not_feas_cHalf_false : ¬ Feas cHalf «false» := by
  rintro ⟨q, hq⟩; simp [cHalf] at hq
lemma SConst_cHalf : SConst cHalf := by
  have hb : ∀ b, Feas cHalf b → b = «true» := fun b hb => by
    cases b
    · exact absurd hb not_feas_cHalf_false
    · rfl
  intro b₁ b₂ h₁ h₂
  rw [hb b₁ h₁, hb b₂ h₂]
lemma S_cHalf_true : S cHalf true = univ := by
  have : m cHalf true = 0 := by simp [m, cHalf]
  ext q; simp [S, this, cHalf]
lemma field_cHalf (ρ : Bool → ℕ) : field cHalf (finPen ρ) = univ := by
  rw [field_eq_of_SConst SConst_cHalf feas_cHalf_true ρ, S_cHalf_true]

theorem top_needed :
    (∀ ρ : Bool → ℕ, field cZero (finPen ρ) = field cHalf (finPen ρ)) ∧
    field cZero (pt false) ≠ field cHalf (pt false) := by
  have fZ : ∀ b, Feas cZero b := fun b => ⟨true, by simp [cZero]⟩
  have mZ : ∀ b, m cZero b = 0 := fun b => by simp [m, cZero]
  have SZ : ∀ b, S cZero b = univ := fun b => by ext q; simp [S, mZ, cZero]
  have cZc : SConst cZero := fun b₁ b₂ _ _ => by rw [SZ, SZ]
  refine ⟨fun ρ => ?_, fun h => ?_⟩
  · rw [field_eq_of_SConst cZc (fZ true) ρ, SZ, field_cHalf]
  · have : true ∈ field cZero (pt false) := mem_field_pt.2 ⟨fZ false, by rw [SZ]; trivial⟩
    rw [h] at this
    exact not_feas_cHalf_false (mem_field_pt.1 this).1

theorem finite_bound_must_exceed_cost (K : ℕ) :
    (∀ q b, cK K q b < ⊤ → cK K q b ≤ K) ∧ (∀ q b, cHalf q b < ⊤ → cHalf q b ≤ K) ∧
    (∀ ρ : Bool → ℕ, (∀ b, ρ b ≤ K) → field (cK K) (finPen ρ) = field cHalf (finPen ρ)) ∧
    ¬ (∀ ρ : Bool → ℕ, (∀ b, ρ b ≤ K + 1) →
        field (cK K) (finPen ρ) = field cHalf (finPen ρ)) := by
  refine ⟨fun q b hlt => ?_, fun q b hlt => ?_, fun ρ hρ => ?_, fun h => ?_⟩
  · cases b <;> cases q <;> simp [cK] at hlt ⊢
  · cases b <;> simp [cHalf] at hlt ⊢
  · rw [field_cHalf]
    refine Set.eq_univ_of_forall fun q => S_subset_field ?_ ?_ (mem_S_cK_true K q)
    · rw [m_cK_true, zero_add]; exact ENat.natCast_lt_top _
    · intro b'
      cases b'
      · rw [m_cK_true, m_cK_false]
        show (0 : ℕ∞) + ((ρ true : ℕ) : ℕ∞) ≤ (K : ℕ∞) + ((ρ false : ℕ) : ℕ∞)
        have := hρ true
        rw [zero_add]
        exact le_trans (by exact_mod_cast this) le_self_add
      · exact le_rfl
  · have hne : (false : Bool) ≠ «true» := by decide
    have e := Set.ext_iff.1 (h (prF false true 0 (K + 1) (K + 1))
      (prF_le (by omega) le_rfl le_rfl)) false
    rw [field_cHalf, mem_field_prF hne (m_cK_false K) (m_cK_true K) (Or.inl (by omega))] at e
    have h2 := not_mem_S_cK_false K
    have : ¬ (0 + (K + 1) ≤ K + 0) := by omega
    simp only [h2, this, false_and, and_false, or_false, mem_univ, iff_true] at e

end Cascade.RankedRuns.PenalizedField.FinitePenalty
