import CascadeMemory.Histories.Edits.PremiseRecords
import CascadeMemory.Support.Relevance.IndispensabilityAcrossFamilies

/-!
# Withdrawing an entry a question needs

Let the links of an edited state be sound and let the entry `p` be asserted once.  Withdrawing it leaves the family of
the other asserted entries (`fam_withdraw`).  When the state determines an answer, `p` is indispensable to it, relative
to the view `v`, iff two situations of the base with the same view and different answers both obey every other asserted
entry, and one of them obeys `p` (`withdraw_indispensable_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits

open Cascade.Answer

variable {M E C A V : Type} [DecidableEq E]

theorem fam_withdraw (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C)
    (hl : ∀ t, ∀ B ∈ S.just t, ∀ m ∈ S.base, (∀ u ∈ B, Edits.cond s u m) → Edits.cond s t m) {p : E}
    (hp : s.cnt p = 1) :
    fam S (step (A := A) S pol s (.withdraw p)) = Support.fam S.base (Edits.cond s) (env s \ {p}) := by
  have h : env (step (A := A) S pol s (.withdraw p)) = env s \ {p} := by
    ext t
    by_cases h : t = p
    · subst h; simp [env, step, hp]
    · simp [env, step, h]
  exact h ▸ fam_eq_of_sound_links S (step (A := A) S pol s (.withdraw p)) hl

theorem withdraw_indispensable_iff (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C)
    (hl : ∀ t, ∀ B ∈ S.just t, ∀ m ∈ S.base, (∀ u ∈ B, Edits.cond s u m) → Edits.cond s t m) {p : E}
    (hp : s.cnt p = 1) (v : M → V) (q : M → A) {a : A} (hd : Field.Determined (fam S s) q a) :
    Substitution.Indispensable Set.univ (fam S s) (fam S (step (A := A) S pol s (.withdraw p))) v q ↔
      ∃ x ∈ S.base, ∃ y ∈ S.base, v x = v y ∧ q x ≠ q y ∧ Edits.cond s p y ∧
        env s \ {p} ⊆ {r | Edits.cond s r x ∧ Edits.cond s r y} := by
  rw [fam_eq_of_sound_links S s hl] at hd ⊢
  rw [fam_withdraw S pol s hl hp]
  exact Support.Relevance.indispensable_law_iff (by simp [env, hp]) hd

end Cascade.Histories.Edits
