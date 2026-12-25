import Mathlib
import CascadeMemory.RankedRuns.Field.Basic

/-!
# Penalized fields and the exactness of the least record

Answers `Q` to a question, values `B` of a further question, a cost table `c : Q → B → ℕ∞`
(`⊤` = infeasible) and a penalty `ρ : B → ℕ∞`. The penalized field is the set of answers that
occur in some finite-cost minimiser of `c + ρ`.

Two tables have the same field under every penalty iff they have the same least record (`field_eq_iff_sameRecord`); for
rankings of explanations this is said of their joint min-marginals (`rankedField_add_eq_iff_sameRecord`). The penalties
finite at one value, and for two values with different argmin sets the two pair penalties that level their least costs
in one of the tables, already suffice (`sameRecord_of_pt_pr`).

Let the finite values of the penalties be at most `K : ℕ∞`, where `K = ⊤` is no bound. The exact record is then the
feasible values, their argmin sets, and the points, cut off at `K`, at which the field under a pair penalty switches
(`field_bounded_iff`). If in both tables the least costs of values with different argmin sets differ by at most `K`,
that is `SameRecord` (`field_bounded_iff_sameRecord_of_differing`). A bound can be too small: `cK n` and `cK K` with
`K < n` agree under penalties at most `K` or `⊤`, and not under those at most `K + 1` or `⊤`, however large `n` is
(`bound_must_reach_spread`).

When every feasible argmin set is the same, the least costs are not part of the record (`const_S_example`), and a
penalty either keeps the whole common set or empties the field (`field_of_const`).

No finiteness of `Q` or `B` is needed: `ℕ∞` is well-founded, so minima are attained.
-/

namespace Cascade.RankedRuns.PenalizedField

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

/-- Penalties whose finite values are at most `K`; with `K = ⊤`, all penalties. -/
def Bounded (K : ℕ∞) (ρ : B → ℕ∞) : Prop := ∀ b, ρ b = ⊤ ∨ ρ b ≤ K


/-! ## Basic facts -/

lemma m_le (c : Q → B → ℕ∞) (q : Q) (b : B) : m c b ≤ c q b := iInf_le _ q

lemma feas_iff {c : Q → B → ℕ∞} {b : B} : Feas c b ↔ m c b < ⊤ := by
  unfold Feas m; rw [iInf_lt_iff]

lemma exists_eq_m {c : Q → B → ℕ∞} {b : B} (h : Feas c b) : ∃ q, c q b = m c b := by
  obtain ⟨q, -⟩ := h
  have : Nonempty Q := ⟨q⟩
  obtain ⟨q', hq'⟩ := ciInf_mem (fun q => c q b)
  exact ⟨q', hq'⟩

lemma S_nonempty {c : Q → B → ℕ∞} {b : B} (h : Feas c b) : (S c b).Nonempty := exists_eq_m h

lemma m_eq_toNat {c : Q → B → ℕ∞} {b : B} (h : Feas c b) : m c b = ((m c b).toNat : ℕ∞) :=
  (ENat.natCast_toNat (feas_iff.1 h).ne).symm

lemma feas_of_mem_best {c : Q → B → ℕ∞} {ρ : B → ℕ∞} {b : B}
    (h : b ∈ RankedRuns.Field.Best (m c + ρ)) : Feas c b :=
  feas_iff.2 (lt_of_le_of_lt le_self_add h.1)

lemma S_of_not_feas {c : Q → B → ℕ∞} {b : B} (h : ¬ Feas c b) : S c b = univ := by
  have := feas_iff.not.1 h
  rw [not_lt, top_le_iff] at this
  exact eq_univ_of_forall fun q => (top_le_iff.1 (this ▸ m_le c q b)).trans this.symm

lemma le_m_add {c : Q → B → ℕ∞} {ρ : B → ℕ∞} {x : ℕ∞} {b : B}
    (h : ∀ q, x ≤ c q b + ρ b) : x ≤ m c b + ρ b := by
  by_cases hb : Feas c b
  · obtain ⟨q, hq⟩ := exists_eq_m hb
    rw [← hq]; exact h q
  · rw [feas_iff, not_lt, top_le_iff] at hb
    rw [hb, top_add]; exact le_top

theorem mem_field_iff {c : Q → B → ℕ∞} {ρ : B → ℕ∞} {q : Q} :
    q ∈ field c ρ ↔ ∃ b ∈ RankedRuns.Field.Best (m c + ρ), q ∈ S c b := by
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

theorem field_eq_rankedField (c : Q → B → ℕ∞) (ρ : B → ℕ∞) :
    field c ρ = RankedRuns.Field.field
      ((fun e : Q × B => c e.1 e.2) + ρ ∘ Prod.snd) Prod.fst := by
  ext q
  rw [RankedRuns.Field.mem_field_iff_exists]
  constructor
  · rintro ⟨b, h1, h2⟩
    exact ⟨(q, b), rfl, h1, fun e' => h2 e'.1 e'.2⟩
  · rintro ⟨⟨q0, b⟩, rfl, h1, h2⟩
    exact ⟨b, h1, fun q' b' => h2 (q', b')⟩

theorem field_of_const {c : Q → B → ℕ∞} {S₀ : Set Q} (h : ∀ b, Feas c b → S c b = S₀) (ρ : B → ℕ∞) :
    field c ρ = {q ∈ S₀ | ∃ b, Feas c b ∧ ρ b < ⊤} := by
  ext q
  rw [mem_field_iff]
  constructor
  · rintro ⟨b, hb, hq⟩
    have f := feas_of_mem_best hb
    exact ⟨h b f ▸ hq, b, f, lt_of_le_of_lt le_add_self hb.1⟩
  · rintro ⟨hq, b, hb, hρ⟩
    obtain ⟨b', hb'⟩ := (RankedRuns.Field.best_nonempty_iff (m c + ρ)).2
      ⟨b, ENat.add_lt_top.2 ⟨feas_iff.1 hb, hρ⟩⟩
    exact ⟨b', hb', (h b' (feas_of_mem_best hb')).symm ▸ hq⟩

/-! ## Point and pair penalties -/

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
lemma feas_and_S_of_pt {c c' : Q → B → ℕ∞} (H : ∀ b, field c (pt b) = field c' (pt b)) :
    (∀ b, Feas c b ↔ Feas c' b) ∧ ∀ b, Feas c b → S c b = S c' b := by
  have ne (d : Q → B → ℕ∞) (b : B) : (field d (pt b)).Nonempty ↔ Feas d b := by
    simpa [Set.Nonempty, mem_field_pt] using fun h : Feas d b => S_nonempty h
  have hF (b) : Feas c b ↔ Feas c' b := by rw [← ne, ← ne, H]
  exact ⟨hF, fun b hb => Set.ext fun q => by simpa [mem_field_pt, hb, (hF b).1 hb] using Set.ext_iff.1 (H b) q⟩

lemma bounded_pt (K : ℕ∞) (b : B) : Bounded K (pt b) := fun b' => by
  by_cases h : b' = b <;> simp [pt, h]

lemma bounded_pr {K : ℕ∞} (b₁ b₂ : B) {x y : ℕ} (hx : (x : ℕ∞) ≤ K) (hy : (y : ℕ∞) ≤ K) :
    Bounded K (pr b₁ b₂ x y) := fun b => by
  by_cases h1 : b = b₁
  · right; simpa [pr, h1] using hx
  · by_cases h2 : b = b₂
    · subst h2; right; simpa [pr, h1] using hy
    · left; simp [pr, h1, h2]
/-! ## The theorems -/

theorem field_bounded_iff (K : ℕ∞) (c c' : Q → B → ℕ∞) :
    (∀ ρ : B → ℕ∞, Bounded K ρ → field c ρ = field c' ρ) ↔
      (∀ b, Feas c b ↔ Feas c' b) ∧ (∀ b, Feas c b → S c b = S c' b) ∧
        ∀ b₁ b₂, Feas c b₁ → Feas c b₂ → ¬ S c b₁ ⊆ S c b₂ → ∀ t : ℤ, (t.natAbs : ℕ∞) ≤ K →
          (((m c b₁).toNat : ℤ) - (m c b₂).toNat ≤ t ↔ ((m c' b₁).toNat : ℤ) - (m c' b₂).toNat ≤ t) := by
  constructor
  · intro H
    obtain ⟨hF, hS⟩ := feas_and_S_of_pt fun b => H _ (bounded_pt K b)
    refine ⟨hF, hS, fun b₁ b₂ h₁ h₂ hne t ht => ?_⟩
    obtain ⟨q, hq₁, hq₂⟩ := Set.not_subset.1 hne
    have h12 : b₁ ≠ b₂ := fun h => hq₂ (h ▸ hq₁)
    have hb : Bounded K (pr b₁ b₂ (-t).toNat t.toNat) := fun b => by
      have h1 : (((-t).toNat : ℕ) : ℕ∞) ≤ K := le_trans (by exact_mod_cast (by omega : (-t).toNat ≤ t.natAbs)) ht
      have h2 : ((t.toNat : ℕ) : ℕ∞) ≤ K := le_trans (by exact_mod_cast (by omega : t.toNat ≤ t.natAbs)) ht
      unfold pr; split_ifs <;> simp [*]
    have := Set.ext_iff.1 (H _ hb) q
    rw [mem_field_pr h12 (m_eq_toNat h₁) (m_eq_toNat h₂),
      mem_field_pr h12 (m_eq_toNat ((hF _).1 h₁)) (m_eq_toNat ((hF _).1 h₂)), ← hS _ h₁, ← hS _ h₂] at this
    simp only [hq₁, hq₂, true_and, false_and, or_false] at this
    omega
  · rintro ⟨hF, hS, h⟩ ρ hρ
    have key : ∀ d d' : Q → B → ℕ∞, (∀ b, Feas d b ↔ Feas d' b) → (∀ b, Feas d b → S d b = S d' b) →
        (∀ b₁ b₂, Feas d b₁ → Feas d b₂ → ¬ S d b₁ ⊆ S d b₂ → ∀ t : ℤ, (t.natAbs : ℕ∞) ≤ K →
          (((m d b₁).toNat : ℤ) - (m d b₂).toNat ≤ t ↔ ((m d' b₁).toNat : ℤ) - (m d' b₂).toNat ≤ t)) →
        field d ρ ⊆ field d' ρ := by
      intro d d' hF hS h q hq
      obtain ⟨b₁, ⟨hlt, hmin⟩, hq₁⟩ := mem_field_iff.1 hq
      change m d b₁ + ρ b₁ < ⊤ at hlt
      have hr₁ : ρ b₁ ≠ ⊤ := fun h => by simp [h] at hlt
      have f₁ : Feas d b₁ := feas_iff.2 (lt_of_le_of_lt le_self_add hlt)
      have htop : m d' b₁ + ρ b₁ < ⊤ := ENat.add_lt_top.2 ⟨feas_iff.1 ((hF _).1 f₁), hr₁.lt_top⟩
      obtain ⟨b₂, hb₂⟩ := (RankedRuns.Field.best_nonempty_iff (m d' + ρ)).2 ⟨b₁, htop⟩
      by_cases hq₂ : q ∈ S d' b₂
      · exact mem_field_iff.2 ⟨b₂, hb₂, hq₂⟩
      have f₂' : Feas d' b₂ := feas_of_mem_best hb₂
      have f₂ := (hF _).2 f₂'
      have hr₂ : ρ b₂ ≠ ⊤ := fun h => by have := hb₂.1; simp [RankedRuns.Field.Feasible, h] at this
      have k₁ := (hρ b₁).resolve_left hr₁
      have k₂ := (hρ b₂).resolve_left hr₂
      obtain ⟨x, hx⟩ := ENat.ne_top_iff_exists.1 hr₁
      obtain ⟨y, hy⟩ := ENat.ne_top_iff_exists.1 hr₂
      have e := hmin b₂
      change m d b₁ + ρ b₁ ≤ m d b₂ + ρ b₂ at e
      rw [← hx] at k₁
      rw [← hy] at k₂
      rw [m_eq_toNat f₁, m_eq_toNat f₂, ← hx, ← hy] at e
      norm_cast at e
      have ht : (((y : ℤ) - x).natAbs : ℕ∞) ≤ K := by
        rcases le_total x y with l | l
        · exact le_trans (by exact_mod_cast (by omega : ((y : ℤ) - x).natAbs ≤ y)) k₂
        · exact le_trans (by exact_mod_cast (by omega : ((y : ℤ) - x).natAbs ≤ x)) k₁
      have := (h b₁ b₂ f₁ f₂ (fun hs => hq₂ (hS _ f₂ ▸ hs hq₁)) (y - x) ht).1 (by omega)
      refine mem_field_iff.2 ⟨b₁, ⟨htop, fun b => le_trans ?_ (hb₂.2 b)⟩, hS _ f₁ ▸ hq₁⟩
      change m d' b₁ + ρ b₁ ≤ m d' b₂ + ρ b₂
      rw [m_eq_toNat ((hF _).1 f₁), m_eq_toNat f₂', ← hx, ← hy]
      norm_cast; omega
    refine (key c c' hF hS h).antisymm (key c' c (fun b => (hF b).symm)
      (fun b hb => (hS b ((hF b).2 hb)).symm) fun b₁ b₂ h₁ h₂ hne t ht =>
        (h b₁ b₂ ((hF _).2 h₁) ((hF _).2 h₂) ?_ t ht).symm)
    rwa [hS _ ((hF _).2 h₁), hS _ ((hF _).2 h₂)]

theorem field_eq_of_sameRecord {c c' : Q → B → ℕ∞} (h : SameRecord c c') (ρ : B → ℕ∞) :
    field c ρ = field c' ρ := by
  refine (field_bounded_iff ⊤ c c').2 ⟨h.1, h.2.1, fun b₁ b₂ f₁ f₂ hne t _ => ?_⟩ ρ fun _ => .inr le_top
  obtain ⟨k, hk⟩ := h.2.2 ⟨b₁, b₂, f₁, f₂, fun e => hne e.subset⟩
  have := hk _ f₁; have := hk _ f₂; omega

lemma exists_shift {c c' : Q → B → ℕ∞} (H : ∀ b₁ b₂, Feas c b₁ → Feas c b₂ → ¬ S c b₁ ⊆ S c b₂ →
    ((m c b₁).toNat : ℤ) - (m c' b₁).toNat = (m c b₂).toNat - (m c' b₂).toNat) :
    (∃ b₁ b₂, Feas c b₁ ∧ Feas c b₂ ∧ S c b₁ ≠ S c b₂) →
      ∃ k : ℤ, ∀ b, Feas c b → ((m c b).toNat : ℤ) = ((m c' b).toNat : ℤ) + k := by
  have pair : ∀ b₁ b₂, Feas c b₁ → Feas c b₂ → S c b₁ ≠ S c b₂ →
      ((m c b₁).toNat : ℤ) - (m c' b₁).toNat = (m c b₂).toNat - (m c' b₂).toNat := by
    intro b₁ b₂ f₁ f₂ hne
    by_cases hs : S c b₁ ⊆ S c b₂
    · exact (H b₂ b₁ f₂ f₁ fun hs' => hne (hs.antisymm hs')).symm
    · exact H b₁ b₂ f₁ f₂ hs
  rintro ⟨b₁, b₂, f₁, f₂, hne⟩
  refine ⟨(m c b₁).toNat - (m c' b₁).toNat, fun b hb => ?_⟩
  by_cases hb₁ : S c b = S c b₁
  · have := pair b b₂ hb f₂ (hb₁ ▸ hne); have := pair b₁ b₂ f₁ f₂ hne
    omega
  · have := pair b b₁ hb f₁ hb₁
    omega

theorem sameRecord_of_pt_pr {c c' : Q → B → ℕ∞} (hpt : ∀ b, field c (pt b) = field c' (pt b))
    (hpr : ∀ b₁ b₂, Feas c b₁ → Feas c b₂ → ¬ S c b₁ ⊆ S c b₂ → ∀ d, d = c ∨ d = c' →
      let ρ := pr b₁ b₂ ((m d b₂).toNat - (m d b₁).toNat) ((m d b₁).toNat - (m d b₂).toNat)
      field c ρ = field c' ρ) : SameRecord c c' := by
  obtain ⟨hF, hS⟩ := feas_and_S_of_pt hpt
  refine ⟨hF, hS, exists_shift fun b₁ b₂ f₁ f₂ hne => ?_⟩
  obtain ⟨q, hq₁, hq₂⟩ := Set.not_subset.1 hne
  have h12 : b₁ ≠ b₂ := fun h => hq₂ (h ▸ hq₁)
  have h1 := Set.ext_iff.1 (hpr b₁ b₂ f₁ f₂ hne c (.inl rfl)) q
  have h2 := Set.ext_iff.1 (hpr b₁ b₂ f₁ f₂ hne c' (.inr rfl)) q
  rw [mem_field_pr h12 (m_eq_toNat f₁) (m_eq_toNat f₂),
    mem_field_pr h12 (m_eq_toNat ((hF _).1 f₁)) (m_eq_toNat ((hF _).1 f₂)), ← hS _ f₁, ← hS _ f₂] at h1 h2
  simp only [hq₁, hq₂, true_and, false_and, or_false] at h1 h2
  omega

theorem field_eq_iff_sameRecord (c c' : Q → B → ℕ∞) :
    (∀ ρ : B → ℕ∞, field c ρ = field c' ρ) ↔ SameRecord c c' :=
  ⟨fun h => sameRecord_of_pt_pr (fun _ => h _) fun _ _ _ _ _ _ _ => h _, field_eq_of_sameRecord⟩

theorem field_bounded_iff_sameRecord_of_differing {c c' : Q → B → ℕ∞} (D : ℕ∞)
    (hc : ∀ b₁ b₂, Feas c b₁ → Feas c b₂ → S c b₁ ≠ S c b₂ → m c b₁ ≤ m c b₂ + D)
    (hc' : ∀ b₁ b₂, Feas c' b₁ → Feas c' b₂ → S c' b₁ ≠ S c' b₂ → m c' b₁ ≤ m c' b₂ + D) :
    (∀ ρ : B → ℕ∞, Bounded D ρ → field c ρ = field c' ρ) ↔ SameRecord c c' := by
  refine ⟨fun H => ?_, fun h ρ _ => field_eq_of_sameRecord h ρ⟩
  have hpt := fun b => H _ (bounded_pt D b)
  obtain ⟨hF, hS⟩ := feas_and_S_of_pt hpt
  have le {d : Q → B → ℕ∞} {b₁ b₂} (f₁ : Feas d b₁) (f₂ : Feas d b₂) (h : m d b₁ ≤ m d b₂ + D) :
      (((m d b₁).toNat - (m d b₂).toNat : ℕ) : ℕ∞) ≤ D := by
    rw [m_eq_toNat f₁, m_eq_toNat f₂] at h
    rw [ENat.natCast_sub]; exact tsub_le_iff_left.2 h
  refine sameRecord_of_pt_pr hpt fun b₁ b₂ f₁ f₂ hne d hd => H _ ?_
  have hn : S c b₁ ≠ S c b₂ := fun e => hne e.subset
  rcases hd with rfl | rfl
  · exact bounded_pr _ _ (le f₂ f₁ (hc _ _ f₂ f₁ hn.symm)) (le f₁ f₂ (hc _ _ f₁ f₂ hn))
  · rw [hS _ f₁, hS _ f₂] at hn
    rw [hF] at f₁ f₂
    exact bounded_pr _ _ (le f₂ f₁ (hc' _ _ f₂ f₁ hn.symm)) (le f₁ f₂ (hc' _ _ f₁ f₂ hn))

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

/-! ## Rankings on arbitrary explanation types -/

section General

variable {E E' α β : Type*}

/-- The joint `(q, r)` min-marginal of a ranking, as a cost table. -/
noncomputable def joint (κ : E → ℕ∞) (q : E → α) (r : E → β) : α → β → ℕ∞ :=
  fun a b => RankedRuns.Field.projCost κ (fun e => (q e, r e)) (a, b)

theorem rankedField_add_eq (κ : E → ℕ∞) (q : E → α) (r : E → β) (ρ : β → ℕ∞) :
    RankedRuns.Field.field (κ + ρ ∘ r) q = field (joint κ q r) ρ := by
  rw [field_eq_rankedField]
  apply RankedRuns.Field.field_eq_of_projCost_eq
  funext a
  rw [RankedRuns.Field.projCost_add_comp, RankedRuns.Field.projCost_add_comp]
  congr 1
  funext b
  congr 1
  symm
  apply RankedRuns.Field.projCost_eq_of
  · exact ⟨(a, b), rfl, rfl⟩
  · rintro ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact le_rfl

theorem rankedField_add_eq_iff_sameRecord (κ : E → ℕ∞) (q : E → α) (r : E → β)
    (κ' : E' → ℕ∞) (q' : E' → α) (r' : E' → β) :
    (∀ ρ : β → ℕ∞, RankedRuns.Field.field (κ + ρ ∘ r) q =
        RankedRuns.Field.field (κ' + ρ ∘ r') q') ↔
      SameRecord (joint κ q r) (joint κ' q' r') := by
  simp only [rankedField_add_eq]
  exact field_eq_iff_sameRecord _ _

end General

/-! ## Separating example: a penalty bound that is too small -/

/-- At `r = true` both answers cost `0`; at `r = false` only the answer `true` is feasible, at
cost `n`. So `S false = {true} ⊂ S true = univ` and `m false - m true = n`. -/
def cK (n : ℕ) : Bool → Bool → ℕ∞ := fun q b => if b then 0 else if q then n else ⊤

lemma cK_ge (n : ℕ) (q : Bool) : (n : ℕ∞) ≤ cK n q «false» := by
  cases q <;> simp [cK]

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
    · obtain ⟨hf, rfl⟩ : ρ false ≠ ⊤ ∧ q = «true» := h.resolve_left (not_not.2 ht)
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
          calc cK n q true + ρ true = ρ «true» := by rw [e, zero_add]
            _ ≤ K := hK
            _ ≤ n := by exact_mod_cast hn
            _ ≤ cK n q' «false» := cK_ge n q'
            _ ≤ cK n q' false + ρ «false» := le_self_add
        · rw [e, e]

lemma m_cK_true (n : ℕ) : m (cK n) true = 0 := by simp [m, cK]

lemma m_cK_false (n : ℕ) : m (cK n) false = n := by simp [m, cK, iInf_bool_eq]

lemma not_mem_S_cK_false (n : ℕ) : false ∉ S (cK n) «false» := by
  simp [S, m_cK_false, cK]

lemma mem_S_cK_true (n : ℕ) (q : Bool) : q ∈ S (cK n) «true» := by
  simp [S, m_cK_true, cK]

theorem bound_must_reach_spread {K n : ℕ} (hn : K < n) :
    (∀ ρ : Bool → ℕ∞, Bounded K ρ → field (cK n) ρ = field (cK K) ρ) ∧
    ¬ (∀ ρ : Bool → ℕ∞, Bounded (K + 1) ρ → field (cK n) ρ = field (cK K) ρ) := by
  refine ⟨fun ρ hρ => by rw [field_cK hn.le hρ, field_cK le_rfl hρ], fun h => ?_⟩
  have hne : (false : Bool) ≠ «true» := by decide
  have he := Set.ext_iff.1 (h (pr false true 0 (K + 1))
    (bounded_pr false true (by simp) (by simp))) false
  rw [mem_field_pr hne (m_cK_false n) (m_cK_true n),
    mem_field_pr hne (m_cK_false K) (m_cK_true K)] at he
  have h1 := mem_S_cK_true n false
  have h2 := not_mem_S_cK_false K
  have : ¬ (0 + (K + 1) ≤ K + 0) := by omega
  simp only [h1, h2, this, false_and, and_false, or_false, true_and] at he
  exact he.1 (by omega)

/-! ## A boundary case of the main theorem: the shift clause is vacuous -/

/-- Costs independent of `b`: answer `true` costs `0`, answer `false` costs `5`. -/
def c₁ : Bool → Bool → ℕ∞ := fun q _ => if q then 0 else 5
/-- Least costs `0` at `true` and `3` at `false` (not a shift of `c₁`'s `0, 0`). -/
def c₂ : Bool → Bool → ℕ∞ := fun q b => if q then (if b then 0 else 3) else 7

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

end Cascade.RankedRuns.PenalizedField
