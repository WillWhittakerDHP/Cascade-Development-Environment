import CascadeMemory.Histories.Edits.Readmission
import Cascade.Family

/-!
# Restoring an answer after an objection to a law

A standing entry whose law is replaced restricts the family of the other conditions by the new law (`fam_relaw`).  When
the new law is only known to be one of the candidates `D`, a question is answered `a` iff some candidate admits a case
and every candidate gives only `a` on the cases it admits (`relaw_pooled_determined_iff`).  Withdrawing and readmitting
the entry does not remove the objection (`foldl_withdraw_readmit_content_law`).

Replacing a law changes no content and no standing (`step_relaw`), and not whether an earlier reply was warranted when
it was given (`Q2_append_lt`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits

open Cascade.Answer Cascade.Family

variable {M E C A : Type} [DecidableEq E]

theorem fam_relaw (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) {e : E} (he : In S (env s) e) {c : C}
    (hc : s.content e = some c) (L : C → M → Prop) :
    fam S (step (A := A) S pol s (.relaw e L)) =
      restrict (Support.fam S.base (Edits.cond s) {t | In S (env s) t ∧ t ≠ e}) (L c) := by
  have hcond (t : E) (m : M) : Edits.cond (step (A := A) S pol s (.relaw e L)) t m ↔
      if t = e then L c m else Edits.cond s t m := by
    by_cases h : t = e
    · subst h; simp [Edits.cond, step, hc]
    · simp [Edits.cond, step, h]
  ext m
  change (m ∈ S.base ∧ ∀ t, In S (env s) t → _) ↔ (m ∈ S.base ∧ ∀ t, In S (env s) t ∧ t ≠ e → _) ∧ L c m
  simp only [hcond]
  constructor
  · rintro ⟨hm, h⟩
    exact ⟨⟨hm, fun t ht => by simpa [ht.2] using h t ht.1⟩, by simpa using h e he⟩
  · rintro ⟨⟨hm, h⟩, hL⟩
    refine ⟨hm, fun t ht => ?_⟩
    split_ifs with hte
    · exact hL
    · exact h t ⟨ht, hte⟩

theorem relaw_pooled_determined_iff {Λ B : Type} (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) {e : E}
    (he : In S (env s) e) {c : C} (hc : s.content e = some c) (law : Λ → C → M → Prop) (D : Set Λ) (q : M → B)
    (a : B) :
    let G := Support.fam S.base (Edits.cond s) {t | In S (env s) t ∧ t ≠ e}
    Field.Determined (fam S (step (A := A) S pol s (.relaw e fun c m => ∃ d ∈ D, law d c m))) q a ↔
      (∃ d ∈ D, (restrict G (law d c)).Nonempty) ∧ ∀ d ∈ D, ∀ m ∈ restrict G (law d c), q m = a := by
  intro G
  rw [fam_relaw S pol s he hc]
  constructor
  · rintro ⟨⟨m, hm, d, hd, h⟩, hq⟩
    exact ⟨⟨d, hd, m, hm, h⟩, fun d hd m hm => hq m ⟨hm.1, d, hd, hm.2⟩⟩
  · rintro ⟨⟨d, hd, m, hm, h⟩, hq⟩
    exact ⟨⟨m, hm, d, hd, h⟩, fun m ⟨hm, d, hd, h⟩ => hq d hd m ⟨hm, h⟩⟩

end Cascade.Histories.Edits
