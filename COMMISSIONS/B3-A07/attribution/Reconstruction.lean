import Cascade.Answer.Field
import Cascade.Family
import Presentations

/-!
# What Book I's field machinery can and cannot see: evidence for an earlier supply layer

**B3-A07 research module on locked N-r2.**  Nothing here is adopted.

Book I begins with a declared family and an interpreted question.  This module proves two facts that locate
precisely what that starting point leaves out, and one fact showing that its machinery is reusable once the
missing layer has done its work.

1. **The verdict classes are blind to labelled meaning** (`verdict_relabel`).  For every injective relabelling
   of answers, emptiness, determination (at the relabelled answer) and underdetermination are unchanged.  So
   no theorem that only uses the classification can tell "the valve is open" from "the valve is closed" as the
   content of a determined answer; that content comes from a supplied contract between labels and
   attributions.  (Book I's fields do keep labels; what this result fixes is that label identity is an
   *input*, not something the family algebra derives.)
2. **Supply is not an operation on families** (`supply_not_family_operation`).  On the valve/plate presentation,
   supplying a meaning for plates makes *inapplicable* possible.  No transformation of families, however
   chosen, gives the unsupplied question that field, because its answers never include *inapplicable*.  The
   operations of Book I §4 (restriction, revision, splitting, expansion) act on families and vocabularies of
   cases; supply of meaning acts on the question, before them.
3. **Flattening.**  Once candidates, organizations and partial meanings are supplied, the dependent carrier is
   an ordinary type and Book I's trichotomy applies verbatim with status-valued answers
   (`dependent_trichotomy`).  The reconstruction therefore adds an upstream layer; it does not replace the
   field algebra.
-/

set_option autoImplicit false

namespace CascadeResearch.A07

open Cascade.Answer Cascade.Family

section Relabel
variable {M A B : Type}

/-- **The verdict classes are invariant under injective relabelling of answers.** -/
theorem verdict_relabel (Γ : Set M) (q : M → A) (π : A → B) (hπ : Function.Injective π) :
    (Field Γ (π ∘ q) = ∅ ↔ Field Γ q = ∅) ∧
      (∀ a, Field.Determined Γ (π ∘ q) (π a) ↔ Field.Determined Γ q a) ∧
      (Field.Underdetermined Γ (π ∘ q) ↔ Field.Underdetermined Γ q) := by
  refine ⟨by rw [Field.eq_empty_iff, Field.eq_empty_iff], fun a => ?_, ?_⟩
  · exact ⟨fun ⟨hn, h⟩ => ⟨hn, fun m hm => hπ (h m hm)⟩, fun ⟨hn, h⟩ => ⟨hn, fun m hm => by
      simp only [Function.comp_apply, h m hm]⟩⟩
  · exact ⟨fun ⟨m₁, h₁, m₂, h₂, ne⟩ => ⟨m₁, h₁, m₂, h₂, fun e => ne (congrArg π e)⟩,
      fun ⟨m₁, h₁, m₂, h₂, ne⟩ => ⟨m₁, h₁, m₂, h₂, fun e => ne (hπ e)⟩⟩

/-- **A label contract decides the claim.**  Two contracts reading the same determined label as opposite claims
about the bearer give the same verdict class and opposite determined claims. -/
theorem contract_decides_claim (Γ : Set M) (q : M → Bool) (h : Field.Determined Γ q true) :
    Field.Determined Γ (fun m => q m) true ∧ Field.Determined Γ (fun m => !q m) false := by
  refine ⟨h, h.1, fun m hm => ?_⟩
  simp [h.2 m hm]

end Relabel

section Supply

/-- **Supply is not an operation on families.** -/
theorem supply_not_family_operation :
    ¬ ∃ F : Set vpPres.Case → Set vpPres.Case,
        Field (F vpFamily) isOpen.eval = Field vpFamily (isOpen.supply VP.plate plateMeaning).eval := by
  rintro ⟨F, hF⟩
  have hmem : Status.inapplicable ∈ Field vpFamily (isOpen.supply VP.plate plateMeaning).eval :=
    ⟨plateCase, Or.inr (Or.inr rfl), rfl⟩
  rw [← hF] at hmem
  obtain ⟨⟨o, f⟩, -, e⟩ := hmem
  cases o with
  | valve => simp [IQ.eval, isOpen] at e
  | plate => simp [IQ.eval, isOpen] at e

end Supply

section Flatten
variable {P : Pres} {A : Type}

/-- **Book I's trichotomy on the dependent carrier with status-valued answers.** -/
theorem dependent_trichotomy (Γ : Set P.Case) (q : IQ P A) :
    Γ = ∅ ∨ (∃ s, Field.Determined Γ q.eval s) ∨ Field.Underdetermined Γ q.eval :=
  Field.trichotomy Γ q.eval

end Flatten

end CascadeResearch.A07
