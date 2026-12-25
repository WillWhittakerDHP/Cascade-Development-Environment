import Mathlib
import CascadeMemory.RankedRuns.PenalizedField.LeastRecord

/-!
# The least record of a ranking, in terms of its explanations

1. For a ranking `κ` of explanations and questions `q`, `r`, the feasible values, least costs and argmin sets of the
   joint min-marginal table are: the `b` for which some explanation with `r e = b` has finite cost, the least `κ` over
   `r e = b`, and the `q`-answers of the cheapest explanations at `b` (`feas_joint`, `m_joint`, `S_joint`).  Two
   rankings give the same `q`-field under every penalty on `r` iff these data agree, the least costs up to a shift and
   only if the argmin sets vary (`rankedField_add_eq_iff_explanations`).
2. `SpreadLe D c`: the least costs of `c` differ by at most `D` over its feasible values.  If it holds for both
   tables, penalties with values in `{0, …, D, ⊤}` already give exactness, by
   `field_bounded_iff_sameRecord_of_differing`.  For one table alone it is not enough: `cK 0` has spread `0`, and those
   penalties with `D = 0` do not separate it from `cK 5` (`bound_must_reach_spread`).  A bound on the finite costs
   bounds the spread (`spreadLe_of_bound`).
-/

namespace Cascade.RankedRuns.PenalizedField.JointMinMarginal

open PenalizedField
open Field (projCost projCost_le_of le_projCost exists_eq_projCost)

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

/-- Some explanation with `r e = b` has finite cost. -/
def RFeas (κ : E → ℕ∞) (r : E → β) (b : β) : Prop := ∃ e, r e = b ∧ κ e < ⊤

/-- The `q`-answers of the cheapest explanations with `r e = b`. -/
def RS (κ : E → ℕ∞) (q : E → α) (r : E → β) (b : β) : Set α :=
  q '' {e | r e = b ∧ κ e = projCost κ r b}

theorem rankedField_add_eq_iff_explanations (κ : E → ℕ∞) (q : E → α) (r : E → β)
    (κ' : E' → ℕ∞) (q' : E' → α) (r' : E' → β) :
    (∀ ρ : β → ℕ∞, RankedRuns.Field.field (κ + ρ ∘ r) q =
        RankedRuns.Field.field (κ' + ρ ∘ r') q') ↔
      ((∀ b, RFeas κ r b ↔ RFeas κ' r' b) ∧
        (∀ b, RFeas κ r b → RS κ q r b = RS κ' q' r' b) ∧
        ((∃ b₁ b₂, RFeas κ r b₁ ∧ RFeas κ r b₂ ∧ RS κ q r b₁ ≠ RS κ q r b₂) →
          ∃ k : ℤ, ∀ b, RFeas κ r b →
            ((projCost κ r b).toNat : ℤ) = ((projCost κ' r' b).toNat : ℤ) + k)) := by
  rw [rankedField_add_eq_iff_sameRecord]
  have hS {b} (hb : RFeas κ r b) : S (joint κ q r) b = RS κ q r b := S_joint κ q r ((feas_joint κ q r b).2 hb)
  simp only [SameRecord, feas_joint, m_joint]
  refine and_congr_right fun hF => and_congr (forall₂_congr fun b hb => ?_)
    (imp_congr_left <| exists₂_congr fun b₁ b₂ => and_congr_right fun h₁ => and_congr_right fun h₂ => ?_)
  · rw [hS hb, S_joint κ' q' r' ((feas_joint κ' q' r' b).2 ((hF b).1 hb)), RS, RS]
  · rw [hS h₁, hS h₂]

end Bridge

/-! ## The spread of the least costs -/

section Spread

variable {Q B : Type*}

lemma field_shift {c : Q → B → ℕ∞} {ρ ρ₀ : B → ℕ∞} (t : ℕ) (h : ∀ b, ρ b = ρ₀ b + t) :
    field c ρ = field c ρ₀ := by
  ext q
  simp only [field, Set.mem_setOf_eq, h, ← add_assoc, ENat.add_lt_top, ENat.natCast_lt_top,
    and_true, ENat.add_le_add_iff_right (ENat.natCast_ne_top t)]

/-- Least-cost spread of `c` is at most `D`. -/
def SpreadLe (D : ℕ) (c : Q → B → ℕ∞) : Prop :=
  ∀ a a', Feas c a → Feas c a' → (m c a).toNat ≤ (m c a').toNat + D

theorem spreadLe_of_bound {c : Q → B → ℕ∞} {K : ℕ} (hc : ∀ q b, c q b < ⊤ → c q b ≤ K) :
    SpreadLe K c := fun a a' _ _ => by
  have := m_le_of_bound hc a; omega

end Spread

end Cascade.RankedRuns.PenalizedField.JointMinMarginal
