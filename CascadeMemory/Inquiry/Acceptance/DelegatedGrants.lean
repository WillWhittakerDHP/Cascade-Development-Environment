import CascadeMemory.Histories.Edits.RederivableWithdrawal
import CascadeMemory.Inquiry.Acceptance.Revocation

/-!
# Revoking a grant that rests on a standing authority

When the entry of a grant is justified by the entry of a standing authority, withdrawing the first alone does not reach
the grant (`Histories.Edits.in_withdraw_of_rederivable`).  The act of leaving the work in place, read again from the
present evidence, is then warranted iff the grant covered every open breach.  Only when the authority is withdrawn as
well is it warranted iff no open case is a breach (`reliance_after_revocation_of_delegated`).  With a grant that rests
on nothing, the first withdrawal has the effect of both (`reliance_after_revocation`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Acceptance

open Set Revocation Histories.Edits

theorem reliance_after_revocation_of_delegated {α : Type} (J D K : Set α) (pol : Histories.Edits.Policy (Fin 2) Bool) :
    let S : Setup (α × Bool) (Fin 2) := ⟨J ×ˢ univ, fun t => if t = 1 then {{0}} else ∅⟩
    let leave : α × Bool → Unit → Prop := fun m _ => ¬ owedG D K m
    let h : History (α × Bool) (Fin 2) Bool Unit :=
      [.assert 0 true fun _ _ => True, .assert 1 true fun c m => m.2 = c, .reply ()]
    (Q2reread S pol leave (h ++ [.withdraw 1]) 2 ↔ J ∩ D ⊆ K) ∧
      (Q2reread S pol leave (h ++ [.withdraw 1, .withdraw 0]) 2 ↔ J ∩ D = ∅) := by
  intro S leave h
  have hin (E : Set (Fin 2)) (t : Fin 2) : In S E t ↔ t ∈ E ∨ (t = 1 ∧ (0 : Fin 2) ∈ E) := by
    rw [in_iff_of_flat S ?_ E t]
    · by_cases ht : t = 1
      · subst ht; simp [S]
      · simp [S, ht]
    · intro t B hB u hu
      by_cases ht : t = 1
      · simp only [S, ht, ite_true, Set.mem_singleton_iff] at hB
        subst hB; rw [Set.mem_singleton_iff] at hu; subst hu; simp [S]
      · simp [S, ht] at hB
  have hfam (s : St (α × Bool) (Fin 2) Bool) (m : α × Bool) :
      m ∈ fam S s ↔ m.1 ∈ J ∧ (0 < s.cnt 0 → Histories.Edits.cond s 0 m) ∧
        ((0 < s.cnt 1 ∨ 0 < s.cnt 0) → Histories.Edits.cond s 1 m) := by
    rw [mem_fam]
    simp only [hin, Fin.forall_fin_two, env, Set.mem_ofPred_eq]
    simp [S]
  constructor
  · simp [Q2reread, Q1, h, replyOf, Warranted, hfam, run, step, St.init, Histories.Edits.cond, leave, owedG,
      owed, Set.subset_def]
  · simp [Q2reread, Q1, h, replyOf, Warranted, hfam, run, step, St.init, Histories.Edits.cond, leave, owedG,
      owed, Set.eq_empty_iff_forall_notMem]
    exact forall_congr' fun a => ⟨And.left, fun h => ⟨h, fun hJ hD => (h hJ hD).elim⟩⟩

end Cascade.Inquiry.Acceptance
