import CascadeMemory.Answer.Field.Repricing.CheapestExplanations

/-!
# Price lists that one report at a time does not tell apart

`DoubleWithdrawal`: three price lists with the same field, now and after any one report is repriced, whose fields differ
once two reports are withdrawn.  `SharedCost`: agreement of two price lists under every withdrawal is not a conjunction
of conditions on the prices of each report (`SharedCost.not_by_report`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Repricing
open Finset Function

theorem Field.q_mem_F_iff {ι E α : Type*} {P : Repricing.Field ι E α} (hq : Injective P.q) (w : ι → ℕ∞) (e : E) :
    P.q e ∈ P.F w ↔ P.K w e < ⊤ ∧ ∀ f, P.K w e ≤ P.K w f :=
  ⟨fun ⟨_, h, he⟩ => hq he ▸ h, fun h => ⟨e, h, rfl⟩⟩

/-- `A` costs 2 and rejects nothing; `B` and `C` cost nothing and reject reports `0, 1, 2` and `0, 1, 3`. -/
def DoubleWithdrawal.account : Repricing.Field (Fin 4) (Fin 3) (Fin 3) := ⟨![2, 0, 0], ![∅, {0, 1, 2}, {0, 1, 3}], id⟩

namespace DoubleWithdrawal

theorem K_eq (w : Fin 4 → ℕ∞) : account.K w = ![2, w 0 + w 1 + w 2, w 0 + w 1 + w 3] := by
  funext e; fin_cases e <;> simp [Field.K, account, add_assoc]

theorem mem_F (w : Fin 4 → ℕ∞) (e : Fin 3) :
    e ∈ account.F w ↔ account.K w e < ⊤ ∧ ∀ f, account.K w e ≤ account.K w f :=
  Field.q_mem_F_iff injective_id w e

theorem one_change {w : Fin 4 → ℕ∞} (h : 3 ≤ w 0 + w 1) (h2 : 3 ≤ w 2) (h3 : 3 ≤ w 3) (i : Fin 4) (v : ℕ∞) :
    account.F (update w i v) = {0} := by
  have hB : 3 ≤ account.K (update w i v) 1 ∧ 3 ≤ account.K (update w i v) 2 := by
    rw [K_eq]
    fin_cases i <;> constructor <;> simp [le_add_left, le_add_right, h, h2, h3]
  have hA : account.K (update w i v) 0 = 2 := by rw [K_eq]; rfl
  have h23 : (2 : ℕ∞) < 3 := by decide
  ext e
  rw [mem_F, Set.mem_singleton_iff]
  constructor
  · intro he
    have := hA ▸ he.2 0
    fin_cases e
    exacts [rfl, absurd (hB.1.trans this) h23.not_ge, absurd (hB.2.trans this) h23.not_ge]
  · rintro rfl
    rw [hA]
    refine ⟨by decide, fun f => ?_⟩
    fin_cases f
    exacts [hA.ge, h23.le.trans hB.1, h23.le.trans hB.2]

theorem two_withdrawals :
    account.F (Finset.piecewise {1, 2} 0 ![1, 3, 3, 3]) = {1} ∧
      account.F (Finset.piecewise {1, 2} 0 ![2, 2, 3, 3]) = {0, 1} ∧
        account.F (Finset.piecewise {1, 2} 0 ![3, 1, 3, 3]) = {0} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext e <;> rw [mem_F, K_eq] <;> revert e <;> decide

end DoubleWithdrawal

/-- `true` costs 3 and rejects nothing; `false` costs nothing and rejects both reports. -/
def SharedCost.account : Repricing.Field (Fin 2) Bool Bool :=
  ⟨fun e => if e then 3 else 0, fun e => if e then ∅ else univ, id⟩

namespace SharedCost

theorem mem_F (w : Fin 2 → ℕ∞) (e : Bool) : e ∈ account.F w ↔ if e then 3 ≤ w 0 + w 1 else w 0 + w 1 ≤ 3 := by
  have h : ∀ e, account.K w e = if e then 3 else w 0 + w 1 := by
    intro e; cases e <;> simp [Field.K, account]
  refine (Field.q_mem_F_iff injective_id w e).trans ?_
  cases e
  · simpa [h] using fun h3 : w 0 + w 1 ≤ 3 =>
      ⟨(le_self_add.trans h3).trans_lt (ENat.natCast_lt_top 3), (le_add_self.trans h3).trans_lt (ENat.natCast_lt_top 3)⟩
  · simpa [h] using fun _ => ENat.natCast_lt_top 3

theorem withdrawals_agree (Z : Finset (Fin 2)) :
    account.F (Z.piecewise 0 ![1, 1]) = account.F (Z.piecewise 0 ![0, 2]) := by
  ext e
  rw [mem_F, mem_F]
  revert Z e; decide

theorem not_by_report : ¬ ∃ r : Fin 2 → ℕ∞ → ℕ∞ → Prop, ∀ w w' : Fin 2 → ℕ∞,
    (∀ Z : Finset (Fin 2), account.F (Z.piecewise 0 w) = account.F (Z.piecewise 0 w')) ↔ ∀ i, r i (w i) (w' i) := by
  rintro ⟨r, h⟩
  have h1 := (h ![1, 1] ![0, 2]).1 withdrawals_agree
  have h2 := (h ![1, 1] ![1, 1]).1 fun _ => rfl
  have h3 := (h ![1, 1] ![1, 2]).2 (Fin.forall_fin_two.2 ⟨h2 0, h1 1⟩) ∅
  have := Set.ext_iff.1 h3 true
  rw [mem_F, mem_F] at this
  revert this; decide

end SharedCost
end Cascade.Answer.Field.Repricing
