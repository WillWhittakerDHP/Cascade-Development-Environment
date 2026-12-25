import Cascade.Language.Basic
import Cascade.Support
import CascadeMemory.Language.GapCodes.PairCode

/-!
# Edits of the evidence for a presupposition

Accepting that the presupposition of a question holds removes *inapplicable* from its field, and accepting that it
fails keeps only *inapplicable* (`field_accept_presup`, `field_accept_denial`), so both act on the field.  They do not
act on the fields of the collapsed question: fields that agree in the collapse after either acceptance are equal
(`field_eq_iff_collapse`).  Withdrawing the acceptance does not act on the field either
(`field_accept_not_injective`).  Further acceptances keep a presupposition that holds throughout the family
(`Support.fam_anti`); a withdrawal keeps it exactly when it holds in every case that the withdrawal readmits
(`presup_withdraw_iff`).
-/

set_option autoImplicit false

namespace Cascade.Language.Presupposition.Evidence

open Cascade.Answer

variable {σ : Signature} {E : Type} (q : Question σ) (Γ Γ' : Set (Interp σ E))

theorem field_accept_presup :
    q.field (Γ ∩ {I | sat I Assign.empty q.presup}) = q.field Γ \ {.inapplicable} := by
  rw [Set.diff_eq, Question.field, Question.field, Field, Field, ← Set.image_inter_preimage]
  congr 2; ext I; simp [Question.answer_inapplicable_iff]

theorem field_accept_denial :
    q.field (Γ ∩ {I | ¬ sat I Assign.empty q.presup}) = q.field Γ ∩ {.inapplicable} := by
  rw [Question.field, Question.field, Field, Field, ← Set.image_inter_preimage]
  congr 2; ext I; simp [Question.answer_inapplicable_iff]

open GapCodes (collapse) in
theorem field_eq_iff_collapse :
    q.field Γ = q.field Γ' ↔
      collapse '' q.field (Γ ∩ {I | sat I Assign.empty q.presup}) =
        collapse '' q.field (Γ' ∩ {I | sat I Assign.empty q.presup}) ∧
      collapse '' q.field (Γ ∩ {I | ¬ sat I Assign.empty q.presup}) =
        collapse '' q.field (Γ' ∩ {I | ¬ sat I Assign.empty q.presup}) := by
  simp only [field_accept_presup, field_accept_denial]
  refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  have ex (p : Cascade.Ans → Prop) : (∃ a, p a) ↔ p .yes ∨ p .no ∨ p .inapplicable :=
    ⟨by rintro ⟨_ | _ | _, h⟩ <;> simp [h], by rintro (h | h | h) <;> exact ⟨_, h⟩⟩
  have y := Set.ext_iff.1 h₁ true
  have n := Set.ext_iff.1 h₁ false
  have i := Set.ext_iff.1 h₂ false
  simp only [Set.mem_image, Set.mem_diff, Set.mem_inter_iff, Set.mem_singleton_iff, ex] at y n i
  ext a
  cases a <;> simp_all [collapse]

theorem field_accept_not_injective {I J : Interp σ E} (hI : sat I Assign.empty q.presup)
    (hJ : ¬ sat J Assign.empty q.presup) :
    q.field ({I} ∩ {I | sat I Assign.empty q.presup}) = q.field ({I, J} ∩ {I | sat I Assign.empty q.presup}) ∧
      q.field {I} ≠ q.field {I, J} := by
  have h : q.answer I ≠ .inapplicable := fun h => (q.answer_inapplicable_iff I).1 h hI
  have hJ := (q.answer_inapplicable_iff J).2 hJ
  have e : q.field {I, J} = {q.answer I, .inapplicable} := by rw [Question.field, Field, Set.image_pair, hJ]
  have e' : q.field {I} = {q.answer I} := Set.image_singleton
  rw [field_accept_presup, field_accept_presup, e, e']
  exact ⟨by ext; simp; tauto, fun e => h ((Set.ext_iff.1 e .inapplicable).2 (by simp)).symm⟩

theorem presup_withdraw_iff {P : Type} (prem : P → Interp σ E → Prop) (S : Set P) (p : P) :
    (∀ I ∈ Support.fam Γ prem (S \ {p}), sat I Assign.empty q.presup) ↔
      (∀ I ∈ Support.fam Γ prem S, sat I Assign.empty q.presup) ∧
        ∀ I ∈ Support.fam Γ prem (S \ {p}), ¬ prem p I → sat I Assign.empty q.presup := by
  refine ⟨fun h => ⟨fun I hI => h I (Support.fam_anti Set.diff_subset hI), fun I hI _ => h I hI⟩,
    fun ⟨h, h'⟩ I hI => ?_⟩
  by_cases hp : prem p I
  · refine h I ⟨hI.1, fun r hr => ?_⟩
    by_cases e : r = p
    exacts [e ▸ hp, hI.2 r ⟨hr, e⟩]
  · exact h' I hI hp

end Cascade.Language.Presupposition.Evidence
