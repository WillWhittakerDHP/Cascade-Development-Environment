import CascadeMemory.Correspondence.Transfer.FamilyTransfer
import CascadeMemory.DutyAssignment.Services.Division
import CascadeMemory.Observation.ReadingVerdicts.Settlement

/-!
# Verdicts on a conditional duty, read from a classifier of histories

Each history answers "met?" by *inapplicable* (the duty never arose), *yes* or *no* (breached): this is `polar`.
The verdicts on a duty depend on the evidence only through the set of these answers (`verdicts_iff_field`).  A duty is
undetermined when *no* occurs together with another answer, which can happen in three ways (`undetermined_iff_field`);
with *yes* and *inapplicable* alone it is met.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

open Set Answer Correspondence.Transfer.FamilyTransfer Observation

variable {α : Type} (E : Set α) (a c : α → Prop) [DecidablePred a] [DecidablePred c]

private theorem ans_exists {p : Ans → Prop} : (∃ x, p x) ↔ p .yes ∨ p .no ∨ p .inapplicable :=
  ⟨fun ⟨x, h⟩ => by cases x <;> simp [h], by rintro (h | h | h) <;> exact ⟨_, h⟩⟩

theorem verdicts_iff_field :
    (NeverArose E a ↔ Field E (polar a c) ⊆ {.inapplicable}) ∧
    (Breached E a c ↔ Field E (polar a c) ⊆ {.no}) ∧
    (Met E a c ↔ Field E (polar a c) ⊆ {.inapplicable, .yes}) ∧
    (Undetermined E a c ↔ ReadingVerdicts.IsOpen (Field E (polar a c)) {.inapplicable, .yes}) := by
  have key : ∀ {p : α → Prop} {S : Set Ans}, (∀ x, p x ↔ polar a c x ∈ S) →
      ((∀ x ∈ E, p x) ↔ Answer.Field E (polar a c) ⊆ S) := fun h =>
    (forall₂_congr fun x _ => h x).trans image_subset_iff.symm
  have hn : NeverArose E a ↔ _ := key (S := {.inapplicable}) fun x => by
    by_cases h : a x <;> by_cases h' : c x <;> simp [polar, h, h']
  have hb : Breached E a c ↔ _ := key (S := {.no}) fun x => by
    by_cases h : a x <;> by_cases h' : c x <;> simp [polar, h, h']
  have hm : Met E a c ↔ _ := key (S := {.inapplicable, .yes}) fun x => by
    by_cases h : a x <;> by_cases h' : c x <;> simp [polar, h, h']
  refine ⟨hn, hb, hm, ?_⟩
  rw [Undetermined, hn, hb, hm]
  generalize Answer.Field E (polar a c) = F
  simp only [ReadingVerdicts.IsOpen, subset_def, Set.Nonempty, Ans.forall_iff, ans_exists]
  simp
  tauto

theorem undetermined_iff_field : Undetermined E a c ↔
    Field E (polar a c) = {.no, .inapplicable} ∨ Field E (polar a c) = {.no, .yes} ∨
      Field E (polar a c) = {.no, .yes, .inapplicable} := by
  rw [(verdicts_iff_field E a c).2.2.2]
  generalize Answer.Field E (polar a c) = F
  simp only [ReadingVerdicts.IsOpen, Set.ext_iff, Set.Nonempty, Ans.forall_iff, ans_exists]
  simp
  tauto

end Cascade.DutyAssignment.Services.Division
