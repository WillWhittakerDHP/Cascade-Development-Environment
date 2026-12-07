import Cascade.Supply

/-!
# B1-A02 — what one fixed question needs from an act (Book I §4.4–§4.5)

Book I §4.4 says that for one fixed question coverage is not necessary, and §4.5 that what an
operation preserves is stated for every question, never for "the question at hand" alone.  The
adopted Lean proves the all-questions equivalences (`Cascade.Supply.conservative_iff`,
`Cascade.Family.expand_all_questions_iff`) and the failure of the fixed-question converse
(`Cascade.Family.expand_fixed_not_necessary`), but gives no exact condition for one question.
Here it is.

* `trace_fixed_iff`: an act with trace `π` keeps the field of one question `q` iff (no new answer)
  every new situation describes an old situation whose answer `Γ` already has, and (no lost answer)
  every answer of `Γ` is the answer of some new situation.  Coverage per **answer**, not per member.
* `expand_fixed_iff`: for an expansion, every member of `Γ` must share its answer with some member
  of `Γ` that has an expansion.  (Book III B3-A07 found exactly this shape for formed presents.)
* `restricting_iff_preimage`: the restricting class is the Galois transpose `Γ' ⊆ π ⁻¹' Γ`.
-/

namespace B1A02.OneQuestion
open Cascade.Answer Cascade.Family Cascade.Supply

variable {M M' A : Type}

/-- **One question, any act**: exact condition for keeping the field of `q`. -/
theorem trace_fixed_iff (Γ : Set M) (Γ' : Set M') (π : M' → M) (q : M → A) :
    Field Γ' (q ∘ π) = Field Γ q ↔
      (∀ m' ∈ Γ', q (π m') ∈ Field Γ q) ∧ ∀ m ∈ Γ, ∃ m' ∈ Γ', q (π m') = q m := by
  constructor
  · intro h
    refine ⟨fun m' hm' => h ▸ ⟨m', hm', rfl⟩, fun m hm => ?_⟩
    have : q m ∈ Field Γ' (q ∘ π) := h ▸ ⟨m, hm, rfl⟩
    obtain ⟨m', hm', he⟩ := this
    exact ⟨m', hm', he⟩
  · rintro ⟨h1, h2⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨m', hm', rfl⟩; exact h1 m' hm'
    · rintro _ ⟨m, hm, rfl⟩
      obtain ⟨m', hm', he⟩ := h2 m hm
      exact ⟨m', hm', he⟩

/-- **One question, expansion**: the field of `q` survives iff every member shares its answer with a
member that has an expansion. -/
theorem expand_fixed_iff {X : Type} (Γ : Set M) (I : M → Set X) (q : M → A) :
    Field (expand Γ I) (q ∘ Prod.fst) = Field Γ q ↔
      ∀ m ∈ Γ, ∃ m' ∈ Γ, q m' = q m ∧ (I m').Nonempty := by
  rw [Field.comp, fst_image_expand]
  constructor
  · intro h m hm
    have : q m ∈ Field {m | m ∈ Γ ∧ (I m).Nonempty} q := h ▸ ⟨m, hm, rfl⟩
    obtain ⟨m', ⟨hm', hI⟩, he⟩ := this
    exact ⟨m', hm', he, hI⟩
  · intro h
    apply Set.Subset.antisymm
    · exact Field.mono (Γ := {m | m ∈ Γ ∧ (I m).Nonempty}) (Γ' := Γ)
        (fun m (hm : m ∈ Γ ∧ (I m).Nonempty) => hm.1) q
    · rintro _ ⟨m, hm, rfl⟩
      obtain ⟨m', hm', he, hI⟩ := h m hm
      exact ⟨m', ⟨hm', hI⟩, he⟩

/-- The restricting class is the Galois transpose of image along the trace. -/
theorem restricting_iff_preimage (Γ : Set M) (Γ' : Set M') (π : M' → M) :
    Restricting Γ Γ' π ↔ Γ' ⊆ π ⁻¹' Γ := Set.image_subset_iff

end B1A02.OneQuestion
