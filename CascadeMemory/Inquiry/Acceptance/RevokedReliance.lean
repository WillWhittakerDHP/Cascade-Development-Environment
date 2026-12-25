import CascadeMemory.Inquiry.Acceptance.Revocation
import CascadeMemory.Inquiry.Revision.DatedRules

/-!
# Whether the warrant for an act of reliance survives revocation

A revocation can be recorded in two ways.

* As evidence, in a history whose cases say whether the grant is in force.  Leaving the work in place was then
  warranted when it was done iff the grant covered every open breach, and stays so after any later event; read again
  from the present evidence it is warranted iff no open case is a breach, both after a revocation and after the
  evidence of the grant is lost (`reliance_after_revocation`).
* As a change of the rule: a new dated entry among the rules by which acts are judged (`asOf_enter_iff`).  An act is
  judged by the new entry iff its date is not before the entry's and no other entry comes between.  So a revocation
  from a later date leaves the warrant of the act alone, and after one entered for an earlier date and followed by no
  other entry up to the act, the act is warranted iff the new rule warrants it.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Acceptance

open Set Revocation Histories.Edits

theorem reliance_after_revocation {α : Type} (J D K : Set α) (pol : Histories.Edits.Policy Unit Bool) :
    let S : Setup (α × Bool) Unit := ⟨J ×ˢ univ, fun _ => ∅⟩
    let leave : α × Bool → Unit → Prop := fun m _ => ¬ owedG D K m
    let h : History (α × Bool) Unit Bool Unit := [.assert () true fun c m => m.2 = c, .reply ()]
    ∀ ev ∈ [Ev.correct () false, .withdraw ()],
      (Q2 S pol leave (h ++ [ev]) 1 ↔ J ∩ D ⊆ K) ∧ (Q2reread S pol leave (h ++ [ev]) 1 ↔ J ∩ D = ∅) := by
  intro S leave h ev hev
  have hfam (s : St (α × Bool) Unit Bool) (m : α × Bool) :
      m ∈ fam S s ↔ m.1 ∈ J ∧ (0 < s.cnt () → Histories.Edits.cond s () m) := by
    have hin (t : Unit) : In S (env s) t ↔ 0 < s.cnt t := by
      rw [in_iff_of_flat S (by simp [S])]; simp [S, env]
    rw [mem_fam]
    simp only [hin]
    exact and_congr (by simp [S]) ⟨fun h => h (), fun h _ => h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl <;>
    simp [Q2, Q2reread, Q1, h, replyOf, Warranted, hfam, run, step, St.init, Histories.Edits.cond, leave, owedG, owed,
      Set.subset_def, Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun a => ⟨And.left, fun h => ⟨h, fun hJ hD => (h hJ hD).elim⟩⟩

end Cascade.Inquiry.Acceptance

namespace Cascade.Inquiry.Revision.DatedRules

variable {T R O : Type} [LinearOrder T]

theorem asOf_enter_iff (ans : R → T → O) (e : T → Option R) (t₀ : T) {t : T} {r : R} (r' : R) (h : InForce e t r)
    (o : O) :
    AsOf ans (Function.update e t₀ (some r')) t o ↔
      (Governs e t₀ t ∧ ans r' t = o) ∨ (¬ Governs e t₀ t ∧ ans r t = o) := by
  obtain ⟨t₁, h₁, hg₁⟩ := h
  by_cases hg : Governs e t₀ t
  · have hg' : Governs (Function.update e t₀ (some r')) t₀ t :=
      ⟨hg.1, fun s hs => by rw [Function.update_of_ne hs.1.ne']; exact hg.2 s hs⟩
    simp [AsOf, inForce_iff (Function.update_self t₀ (some r') e) hg', hg]
  · have hne : t₁ ≠ t₀ := by rintro rfl; exact hg hg₁
    have hg' : Governs (Function.update e t₀ (some r')) t₁ t := by
      refine ⟨hg₁.1, fun s hs => ?_⟩
      have : s ≠ t₀ := by
        rintro rfl
        exact hg ⟨hs.2, fun u hu => hg₁.2 u ⟨hs.1.trans hu.1, hu.2⟩⟩
      rw [Function.update_of_ne this]; exact hg₁.2 s hs
    simp [AsOf, inForce_iff ((Function.update_of_ne hne _ _).trans h₁) hg', hg]

end Cascade.Inquiry.Revision.DatedRules
