import Cascade.Answer.Field
import Cascade.Family
import CascadeMemory.Reference.Presentations.DependentCarrier

/-!
# What fields of answers see of a supplied meaning

* Under an injective relabelling of the answers, emptiness, determination (at the relabelled answer) and
  underdetermination are unchanged (`verdict_relabel`).
* For a valve and a plate, no operation on families of the unexpanded carrier turns the field of the unsupplied question
  into the field of the supplied one (`supply_not_family_operation`; see also
  `Cascade.Supply.meaning_change_not_restriction`).  After expansion by the meanings in play, supply is a restriction
  (`Cascade.Answer.Readings.ExpandedSupply.field_supply_eq`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Presentations.SupplyLayer

open Cascade.Answer Cascade.Family

section Relabel
variable {M A B : Type}

theorem verdict_relabel (Γ : Set M) (q : M → A) (π : A → B) (hπ : Function.Injective π) :
    (Field Γ (π ∘ q) = ∅ ↔ Field Γ q = ∅) ∧
      (∀ a, Field.Determined Γ (π ∘ q) (π a) ↔ Field.Determined Γ q a) ∧
      (Field.Underdetermined Γ (π ∘ q) ↔ Field.Underdetermined Γ q) := by
  refine ⟨by rw [Field.eq_empty_iff, Field.eq_empty_iff], fun a => ?_, ?_⟩
  · exact ⟨fun ⟨hn, h⟩ => ⟨hn, fun m hm => hπ (h m hm)⟩, fun ⟨hn, h⟩ => ⟨hn, fun m hm => by
      simp only [Function.comp_apply, h m hm]⟩⟩
  · exact ⟨fun ⟨m₁, h₁, m₂, h₂, ne⟩ => ⟨m₁, h₁, m₂, h₂, fun e => ne (congrArg π e)⟩,
      fun ⟨m₁, h₁, m₂, h₂, ne⟩ => ⟨m₁, h₁, m₂, h₂, fun e => ne (hπ e)⟩⟩

end Relabel

section Supply
open DependentCarrier (IQ VP isOpen plateCase plateMeaning vpFamily vpPres)

theorem supply_not_family_operation :
    ¬ ∃ F : Set vpPres.Case → Set vpPres.Case,
        Field (F vpFamily) isOpen.eval =
          Field vpFamily (isOpen.supply VP.plate plateMeaning).eval := by
  rintro ⟨F, hF⟩
  have hmem : DependentCarrier.Status.inapplicable ∈
      Field vpFamily (isOpen.supply VP.plate plateMeaning).eval :=
    ⟨plateCase, Or.inr (Or.inr rfl), rfl⟩
  rw [← hF] at hmem
  obtain ⟨⟨o, f⟩, -, e⟩ := hmem
  cases o with
  | valve => simp [IQ.eval, isOpen] at e
  | plate => simp [IQ.eval, isOpen] at e

end Supply

end Cascade.Reference.Presentations.SupplyLayer
