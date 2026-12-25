import CascadeMemory.Histories.Edits.RevisionReach
import CascadeMemory.Inquiry.Revision.Justification
import Cascade.Supply

/-!
# The event model, justifications and lists of premises

* `justification_fam_eq`: the persistent-justification model with the same base and justifications has the same
  closure of asserted entries, whatever the contents, so at every state the two families are equal.
* `fam_eq_of_sound_links`: when every link is sound (the conditions of its antecedents imply, on the base, the
  condition of what they support), the family is that of the asserted entries alone, whatever rests on them and by
  however many routes.  The hypothesis is about the edited state: a correction that keeps a dependent's old content
  can break it (`Correct.fam_h_stale`).  Without the hypothesis, `CorrectionReach.revision_fam_eq_iff` says when a
  revision reaches the family.
* `fam_eq_famOf`, `cnt_withdraw`: such a state, with finitely many asserted occurrences, has the family of its list
  of premises, and a withdrawal erases one occurrence from the list.  An entry has one condition at a time, so two
  assertions of one entry with different contents are not two premises.
* `step_comm`: acts on standing, on content and on laws commute with each other.  When a correction also replaces
  what the entry rests on, `Inquiry.Revision.Inquiry.withdraw_reground_comm_iff` gives the exact condition.
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits

variable {M E C A : Type}

theorem justification_fam_eq (S : Setup M E) (s : St M E C) :
    Inquiry.Revision.Justification.fam ⟨S.base, Edits.cond s, S.just⟩ (env s) = fam S s :=
  rfl

theorem fam_eq_of_sound_links (S : Setup M E) (s : St M E C)
    (hl : ∀ t, ∀ B ∈ S.just t, ∀ m ∈ S.base, (∀ u ∈ B, Edits.cond s u m) → Edits.cond s t m) :
    fam S s = Support.fam S.base (Edits.cond s) (env s) := by
  refine Set.Subset.antisymm (fun m hm => ⟨hm.1, fun t ht => hm.2 t (.asserted ht)⟩) fun m hm => ⟨hm.1, fun t ht => ?_⟩
  induction ht with
  | asserted h => exact hm.2 _ h
  | derived hB _ ih => exact hl _ _ hB m hm.1 ih

variable [DecidableEq E]

theorem fam_eq_famOf (S : Setup M E) (s : St M E C) (ps : List E) (hs : ∀ e, s.cnt e = ps.count e)
    (hl : ∀ t, ∀ B ∈ S.just t, ∀ m ∈ S.base, (∀ u ∈ B, Edits.cond s u m) → Edits.cond s t m) :
    fam S s = Supply.famOf S.base (ps.map (Edits.cond s)) := by
  rw [fam_eq_of_sound_links S s hl]
  ext m
  simp [Support.fam, Supply.famOf, env, hs]

theorem cnt_withdraw (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) (ps : List E)
    (hs : ∀ e, s.cnt e = ps.count e) (e d : E) :
    (step (A := A) S pol s (.withdraw e)).cnt d = (ps.erase e).count d := by
  by_cases h : d = e
  · subst h; simp [step, hs]
  · simp [step, h, hs, List.count_erase_of_ne h]

theorem step_comm (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) {w x l : Ev M E C A}
    (hw : ∃ e, w = .withdraw e ∨ w = .readmit e) (hx : ∃ e c, x = .correct e c) (hl : ∃ e L, l = .relaw e L) :
    step S pol (step S pol s w) x = step S pol (step S pol s x) w ∧
      step S pol (step S pol s w) l = step S pol (step S pol s l) w ∧
      step S pol (step S pol s x) l = step S pol (step S pol s l) x := by
  obtain ⟨e, rfl | rfl⟩ := hw <;> obtain ⟨_, _, rfl⟩ := hx <;> obtain ⟨_, _, rfl⟩ := hl <;> exact ⟨rfl, rfl, rfl⟩

end Cascade.Histories.Edits
