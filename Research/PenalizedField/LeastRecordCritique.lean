import Mathlib
import Research.PenalizedField.LeastRecord

/-!
# Critique of h2b364e9 (B049, critic-1)

1. The bridge to the conjecture y7xjw5xs, stated in the conjecture's own terms: the feasible
   set, least cost and argmin set of the joint min-marginal are the conjecture's
   "some explanation with r e = b has finite cost", "least κ over r e = b" and
   "q-answers of the cheapest explanations at b".
2. A sharper bounded corollary: penalties bounded by the *spread of least costs* (not the
   largest finite cost) already give exactness. The original bounded corollary follows.
-/

namespace B049.PenalizedField.Critique

open B049.PenalizedField
open B028.Discrimination (projCost projCost_le_of le_projCost exists_eq_projCost)

section Bridge

variable {E E' α β : Type*}

lemma m_joint (κ : E → ℕ∞) (q : E → α) (r : E → β) (b : β) :
    m (joint κ q r) b = projCost κ r b := by
  apply le_antisymm
  · apply le_projCost
    intro e he
    calc m (joint κ q r) b ≤ joint κ q r (q e) b := m_le _ _ _
      _ ≤ κ e := by
        unfold joint
        exact projCost_le_of (by simp [he])
  · apply le_iInf
    intro a
    unfold joint
    apply le_projCost
    intro e he
    simp only [Prod.mk.injEq] at he
    exact projCost_le_of he.2

lemma feas_joint (κ : E → ℕ∞) (q : E → α) (r : E → β) (b : β) :
    Feas (joint κ q r) b ↔ ∃ e, r e = b ∧ κ e < ⊤ := by
  rw [feas_iff, m_joint]
  constructor
  · intro h
    obtain ⟨e, he, hk⟩ := exists_eq_projCost h
    exact ⟨e, he, hk ▸ h⟩
  · rintro ⟨e, he, hk⟩
    exact lt_of_le_of_lt (projCost_le_of he) hk

lemma S_joint (κ : E → ℕ∞) (q : E → α) (r : E → β) {b : β} (hb : Feas (joint κ q r) b) :
    S (joint κ q r) b = q '' {e | r e = b ∧ κ e = projCost κ r b} := by
  ext a
  simp only [S, Set.mem_setOf_eq, Set.mem_image]
  rw [m_joint]
  constructor
  · intro ha
    have hlt : joint κ q r a b < ⊤ := by rw [ha, ← m_joint κ q r b]; exact feas_iff.1 hb
    unfold joint at hlt ha
    obtain ⟨e, he, hk⟩ := exists_eq_projCost hlt
    simp only [Prod.mk.injEq] at he
    exact ⟨e, ⟨he.2, hk.trans ha⟩, he.1⟩
  · rintro ⟨e, ⟨he, hk⟩, rfl⟩
    apply le_antisymm
    · calc joint κ q r (q e) b ≤ κ e := by
            unfold joint
            exact projCost_le_of (by simp [he])
        _ = projCost κ r b := hk
    · rw [← m_joint κ q r b]; exact m_le _ _ _

/-- y7xjw5xs in its own vocabulary. -/
def RFeas (κ : E → ℕ∞) (r : E → β) (b : β) : Prop := ∃ e, r e = b ∧ κ e < ⊤

/-- Conjecture's S(b): the q-answers of the cheapest explanations with `r e = b`. -/
def RS (κ : E → ℕ∞) (q : E → α) (r : E → β) (b : β) : Set α :=
  q '' {e | r e = b ∧ κ e = projCost κ r b}

/-- **y7xjw5xs, as worded there.** -/
theorem y7xjw5xs_statement (κ : E → ℕ∞) (q : E → α) (r : E → β)
    (κ' : E' → ℕ∞) (q' : E' → α) (r' : E' → β) :
    (∀ ρ : β → ℕ∞, B028.Discrimination.field (κ + ρ ∘ r) q =
        B028.Discrimination.field (κ' + ρ ∘ r') q') ↔
      ((∀ b, RFeas κ r b ↔ RFeas κ' r' b) ∧
        (∀ b, RFeas κ r b → RS κ q r b = RS κ' q' r' b) ∧
        ((∃ b₁ b₂, RFeas κ r b₁ ∧ RFeas κ r b₂ ∧ RS κ q r b₁ ≠ RS κ q r b₂) →
          ∃ k : ℤ, ∀ b, RFeas κ r b →
            ((projCost κ r b).toNat : ℤ) = ((projCost κ' r' b).toNat : ℤ) + k)) := by
  rw [B028_field_add_eq_iff]
  have hF : ∀ b, Feas (joint κ q r) b ↔ RFeas κ r b := fun b => feas_joint κ q r b
  have hF' : ∀ b, Feas (joint κ' q' r') b ↔ RFeas κ' r' b := fun b => feas_joint κ' q' r' b
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun b => by rw [← hF, ← hF']; exact h1 b, fun b hb => ?_, fun hd => ?_⟩
    · have hb' := (hF b).2 hb
      have hb'' := (h1 b).1 hb'
      unfold RS
      rw [← S_joint κ q r hb', ← S_joint κ' q' r' hb'']
      exact h2 b hb'
    · obtain ⟨b₁, b₂, f₁, f₂, hne⟩ := hd
      have g₁ := (hF b₁).2 f₁
      have g₂ := (hF b₂).2 f₂
      obtain ⟨k, hk⟩ := h3 ⟨b₁, b₂, g₁, g₂, by
        rw [S_joint κ q r g₁, S_joint κ q r g₂]; exact hne⟩
      refine ⟨k, fun b hb => ?_⟩
      rw [← m_joint κ q r b, ← m_joint κ' q' r' b]
      exact hk b ((hF b).2 hb)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun b => by rw [hF, hF']; exact h1 b, fun b hb => ?_, fun hd => ?_⟩
    · have hb'' : Feas (joint κ' q' r') b := (hF' b).2 ((h1 b).1 ((hF b).1 hb))
      rw [S_joint κ q r hb, S_joint κ' q' r' hb'']
      exact h2 b ((hF b).1 hb)
    · obtain ⟨b₁, b₂, g₁, g₂, hne⟩ := hd
      obtain ⟨k, hk⟩ := h3 ⟨b₁, b₂, (hF b₁).1 g₁, (hF b₂).1 g₂, by
        rw [S_joint κ q r g₁, S_joint κ q r g₂] at hne; exact hne⟩
      refine ⟨k, fun b hb => ?_⟩
      rw [m_joint κ q r b, m_joint κ' q' r' b]
      exact hk b ((hF b).1 hb)

end Bridge

/-! ## Penalties bounded by the least-cost spread suffice -/

section Spread

variable {Q B : Type*}

/-- Adding one finite constant to every value of a penalty does not change the field. -/
lemma field_shift {c : Q → B → ℕ∞} {ρ ρ₀ : B → ℕ∞} (t : ℕ) (h : ∀ b, ρ b = ρ₀ b + t) :
    field c ρ = field c ρ₀ := by
  ext q
  simp only [field, Set.mem_setOf_eq, h, ← add_assoc, ENat.add_lt_top, ENat.natCast_lt_top,
    and_true, ENat.add_le_add_iff_right (ENat.natCast_ne_top t)]

lemma pr_eq_shift (b₁ b₂ : B) (x y : ℕ) (b : B) :
    pr b₁ b₂ x y b = pr b₁ b₂ (x - y) (y - x) b + (min x y : ℕ) := by
  unfold pr
  split_ifs
  · rw [← Nat.cast_add]; congr 1; omega
  · rw [← Nat.cast_add]; congr 1; omega
  · simp

/-- The necessity core, with the pair penalties asked for only at values feasible for both. -/
theorem sameRecord_of_adm' {c c' : Q → B → ℕ∞} (Adm : (B → ℕ∞) → Prop)
    (hpt : ∀ b, Adm (pt b))
    (hpr : ∀ a₁ a₂, Feas c a₁ → Feas c a₂ → Feas c' a₁ → Feas c' a₂ →
      Adm (pr a₁ a₂ (m c a₂).toNat (m c a₁).toNat) ∧
      Adm (pr a₁ a₂ (m c' a₂).toNat (m c' a₁).toNat))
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
  have pair : ∀ a₁ a₂, Feas c a₁ → Feas c a₂ → S c a₁ ≠ S c a₂ →
      ((m c a₁).toNat : ℤ) - (m c' a₁).toNat = ((m c a₂).toNat : ℤ) - (m c' a₂).toNat := by
    intro a₁ a₂ f₁ f₂ hSne
    have hne : a₁ ≠ a₂ := fun h => hSne (h ▸ rfl)
    have HP := hpr a₁ a₂ f₁ f₂ ((hF a₁).1 f₁) ((hF a₂).1 f₂)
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
      have := Set.ext_iff.1 (hfield _ HP.1) q
      rw [mem_field_pr hne e₁ e₂, mem_field_pr hne e₁' e₂', ← hS₁, ← hS₂] at this
      exact this
    have A' : ∀ q, ((q ∈ S c a₁ ∧ n₁ + n₂' ≤ n₂ + n₁') ∨ (q ∈ S c a₂ ∧ n₂ + n₁' ≤ n₁ + n₂')) ↔
        ((q ∈ S c a₁ ∧ n₁' + n₂' ≤ n₂' + n₁') ∨ (q ∈ S c a₂ ∧ n₂' + n₁' ≤ n₁' + n₂')) := by
      intro q
      have := Set.ext_iff.1 (hfield _ HP.2) q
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

/-- Least-cost spread of `c` is at most `D`. -/
def SpreadLe (D : ℕ) (c : Q → B → ℕ∞) : Prop :=
  ∀ a a', Feas c a → Feas c a' → (m c a).toNat ≤ (m c a').toNat + D

/-- **Spread corollary.** If the least costs of each table spread by at most `D` over its
feasible values, penalties with finite values in `{0, …, D}` already give exactness. -/
theorem field_eq_spread_iff_sameRecord {c c' : Q → B → ℕ∞} (D : ℕ)
    (hc : SpreadLe D c) (hc' : SpreadLe D c') :
    (∀ ρ : B → ℕ∞, Bounded D ρ → field c ρ = field c' ρ) ↔ SameRecord c c' := by
  refine ⟨fun h => ?_, fun h ρ _ => field_eq_of_sameRecord h ρ⟩
  apply sameRecord_of_adm' (fun ρ => ∃ ρ₀, Bounded D ρ₀ ∧ ∃ t : ℕ, ∀ b, ρ b = ρ₀ b + t)
  · intro b; exact ⟨pt b, bounded_pt D b, 0, fun _ => by simp⟩
  · intro a₁ a₂ f₁ f₂ f₁' f₂'
    have s1 := hc a₁ a₂ f₁ f₂
    have s2 := hc a₂ a₁ f₂ f₁
    have s1' := hc' a₁ a₂ f₁' f₂'
    have s2' := hc' a₂ a₁ f₂' f₁'
    refine ⟨⟨_, bounded_pr a₁ a₂ (x := (m c a₂).toNat - (m c a₁).toNat)
        (y := (m c a₁).toNat - (m c a₂).toNat) (by omega) (by omega), _,
        pr_eq_shift a₁ a₂ _ _⟩,
      ⟨_, bounded_pr a₁ a₂ (x := (m c' a₂).toNat - (m c' a₁).toNat)
        (y := (m c' a₁).toNat - (m c' a₂).toNat) (by omega) (by omega), _,
        pr_eq_shift a₁ a₂ _ _⟩⟩
  · rintro ρ ⟨ρ₀, hb, t, ht⟩
    rw [field_shift t ht, field_shift t ht]
    exact h ρ₀ hb

/-- The original bounded corollary is the special case: finite costs `≤ K` give spread `≤ K`. -/
theorem spreadLe_of_bound {c : Q → B → ℕ∞} {K : ℕ} (hc : ∀ q b, c q b < ⊤ → c q b ≤ K) :
    SpreadLe K c := fun a a' _ _ => by
  have := m_le_of_bound hc a; omega

/-- Spread can be strictly below every cost bound: all least costs equal `100`, two values with
different argmin sets. Penalties bounded by `0` already decide the record. -/
def cH : Bool → Bool → ℕ∞ := fun q b => if q = b then 100 else 200

lemma spread_cH : SpreadLe 0 cH := by
  intro a a' _ _
  have h : ∀ b, m cH b = 100 := fun b => by
    cases b <;> simp [m, cH, iInf_bool_eq] <;> norm_num
  rw [h a, h a']; simp

end Spread

end B049.PenalizedField.Critique
