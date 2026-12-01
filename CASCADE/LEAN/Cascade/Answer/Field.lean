import Cascade.Listed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Prod

/-!
# Cascade.Answer.Field — what an answer is: the possible answers over a family of completions

A question is read over a declared family `Γ` of admissible complete situations ("completions").
For a question `q : M → A` with an **arbitrary** answer type `A`, the exact answer is the
**answer field** `Cascade.Answer.Field Γ q = q '' Γ`: the set of answers the question takes in the
completions of the family.  This module states, at that generic level, what the field can be:

* empty, exactly when the family is empty (`Field.eq_empty_iff`) — *no admissible situation*,
  never a vacuous certainty;
* a single answer (`Field.Determined`, `Field.determined_iff`): the family is nonempty and every
  completion gives that answer;
* two or more answers (`Field.Underdetermined`, `Field.underdetermined_iff`): two **realized**
  completions give different answers;

and exactly one of the three holds (`Field.trichotomy`, `Field.determined_not_underdetermined`).
Being an image, the field obeys four laws — monotone, unions, the trace law, locality (`Field.mono`,
`Field.union`, `Field.comp`, `Field.congr`) — and comparing two families by every question is comparing
the families (`Field.subset_iff_forall`, `Field.eq_iff_forall`), while one fixed question is not enough
(`Field.fixed_question_blind`).
On explicitly listed finite families the field is what the listed evaluator computes
(`Field.mem_listedAnswers_iff`, `Field.listedEval_noAdmissible_iff`,
`Field.listedEval_determined_iff`, `Field.listedEval_underdetermined_iff`).

The polar answers `Cascade.Ans` and their classification `Cascade.Verdict` are the case
`A = Cascade.Ans` over the admissible interpretations of an input.  How operations on the family
change the field is `Cascade.Family`.
-/

namespace Cascade.Answer


section Field
variable {M A : Type}

/-- **The exact answer field** of question `q` over a family `Γ` of completions. -/
def Field (Γ : Set M) (q : M → A) : Set A := q '' Γ

theorem Field.mem_iff {Γ : Set M} {q : M → A} {a : A} : a ∈ Field Γ q ↔ ∃ m ∈ Γ, q m = a := by
  simp [Field]

theorem Field.eq_empty_iff {Γ : Set M} {q : M → A} : Field Γ q = ∅ ↔ Γ = ∅ :=
  Set.image_eq_empty

/-- A determined answer: some completion is admissible and every admissible completion gives
`a`.  An empty family determines nothing (no vacuous certainty). -/
def Field.Determined (Γ : Set M) (q : M → A) (a : A) : Prop := Γ.Nonempty ∧ ∀ m ∈ Γ, q m = a

/-- Genuine underdetermination: two **realized** admissible completions give different
answers.  (An abstraction of the family that cannot separate two answers is a different thing: it is
inconclusive, not underdetermined.) -/
def Field.Underdetermined (Γ : Set M) (q : M → A) : Prop := ∃ m₁ ∈ Γ, ∃ m₂ ∈ Γ, q m₁ ≠ q m₂

theorem Field.determined_iff {Γ : Set M} {q : M → A} {a : A} :
    Field.Determined Γ q a ↔ Field Γ q = {a} := by
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    ext b
    simp only [Field, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨m', hm', rfl⟩; exact h m' hm'
    · rintro rfl; exact ⟨m, hm, h m hm⟩
  · intro h
    have ha : a ∈ Field Γ q := by rw [h]; rfl
    obtain ⟨m, hm, _⟩ := ha
    refine ⟨⟨m, hm⟩, fun m' hm' => ?_⟩
    have : q m' ∈ Field Γ q := ⟨m', hm', rfl⟩
    rw [h] at this
    exact this

theorem Field.underdetermined_iff {Γ : Set M} {q : M → A} :
    Field.Underdetermined Γ q ↔ ∃ a ∈ Field Γ q, ∃ b ∈ Field Γ q, a ≠ b := by
  constructor
  · rintro ⟨m₁, h₁, m₂, h₂, hne⟩; exact ⟨_, ⟨m₁, h₁, rfl⟩, _, ⟨m₂, h₂, rfl⟩, hne⟩
  · rintro ⟨_, ⟨m₁, h₁, rfl⟩, _, ⟨m₂, h₂, rfl⟩, hne⟩; exact ⟨m₁, h₁, m₂, h₂, hne⟩

/-- **Classification.** Exactly one of the three semantic outcomes holds (exclusivity below). -/
theorem Field.trichotomy (Γ : Set M) (q : M → A) :
    Γ = ∅ ∨ (∃ a, Field.Determined Γ q a) ∨ Field.Underdetermined Γ q := by
  classical
  by_cases h : Γ = ∅
  · exact Or.inl h
  · obtain ⟨m, hm⟩ := Set.nonempty_iff_ne_empty.mpr h
    by_cases hu : Field.Underdetermined Γ q
    · exact Or.inr (Or.inr hu)
    · refine Or.inr (Or.inl ⟨q m, ⟨m, hm⟩, fun m' hm' => ?_⟩)
      by_contra hne
      exact hu ⟨m', hm', m, hm, hne⟩

theorem Field.determined_not_underdetermined {Γ : Set M} {q : M → A} {a : A} (h : Field.Determined Γ q a) :
    ¬ Field.Underdetermined Γ q := by
  rintro ⟨m₁, h₁, m₂, h₂, hne⟩
  exact hne ((h.2 m₁ h₁).trans (h.2 m₂ h₂).symm)

/-! ## The laws of the field

The field is the image of the family along the question, so it obeys the laws of images, and the
operations on families in Book I act on fields through them (with nonemptiness added where an answer must
be determined): the field is **monotone** in the family
(`Field.mono`), carries **unions** to unions (`Field.union`), reads a question through a map as the
image of the family along that map — the **trace law** (`Field.comp`) — and sees a question only on the
family (`Field.congr`).  Comparing two families by the fields of **every** question is comparing the
families themselves (`Field.subset_iff_forall`, `Field.eq_iff_forall`; the identity question suffices),
while one fixed question compares them only partially: a constant question has the same field over every
nonempty family (`Field.const_of_nonempty`, `Field.fixed_question_blind`). -/

section Laws
variable {M M' A : Type}

/-- **Monotone**: a larger family has a larger field. -/
theorem Field.mono {Γ Γ' : Set M} (h : Γ ⊆ Γ') (q : M → A) : Field Γ q ⊆ Field Γ' q :=
  Set.image_mono h

/-- **Union**: the field of a union is the union of the fields. -/
theorem Field.union (Γ Γ' : Set M) (q : M → A) : Field (Γ ∪ Γ') q = Field Γ q ∪ Field Γ' q :=
  Set.image_union q Γ Γ'

/-- **The trace law**: a question read through a map `π` has, over `Γ'`, the field of the question
over the image `π '' Γ'`. -/
theorem Field.comp (Γ' : Set M') (π : M' → M) (q : M → A) : Field Γ' (q ∘ π) = Field (π '' Γ') q :=
  Set.image_comp q π Γ'

/-- **Locality**: questions that agree on the family have the same field. -/
theorem Field.congr {Γ : Set M} {q q' : M → A} (h : ∀ m ∈ Γ, q m = q' m) : Field Γ q = Field Γ q' :=
  Set.image_congr h

theorem Field.id_eq (Γ : Set M) : Field Γ id = Γ := Set.image_id Γ

/-- **Comparison by every question is comparison of families** (one direction is `Field.mono`; the
identity question gives the other). -/
theorem Field.subset_iff_forall {Γ Γ' : Set M} :
    (∀ (B : Type) (q : M → B), Field Γ q ⊆ Field Γ' q) ↔ Γ ⊆ Γ' :=
  ⟨fun h => by simpa [Field.id_eq] using h M id, fun h _ q => Field.mono h q⟩

theorem Field.eq_iff_forall {Γ Γ' : Set M} :
    (∀ (B : Type) (q : M → B), Field Γ q = Field Γ' q) ↔ Γ = Γ' :=
  ⟨fun h => by simpa [Field.id_eq] using h M id, fun h _ _ => h ▸ rfl⟩

/-- **A constant question has the field `{a}` over every nonempty family**, so it compares no two of them. -/
theorem Field.const_of_nonempty {Γ : Set M} (hΓ : Γ.Nonempty) (a : A) : Field Γ (fun _ => a) = {a} :=
  hΓ.image_const a

/-- **One fixed question compares families only partially**: inclusion of fields under a constant
question does not give inclusion of families. -/
theorem Field.fixed_question_blind :
    ∃ (Γ Γ' : Set Bool) (q : Bool → Unit), Field Γ' q ⊆ Field Γ q ∧ ¬ Γ' ⊆ Γ := by
  refine ⟨{true}, Set.univ, fun _ => (), ?_, fun h => ?_⟩
  · rintro _ ⟨m, -, rfl⟩; exact ⟨true, rfl, rfl⟩
  · have := h (Set.mem_univ false); simp at this

end Laws

/-! ## Agreement with the executable evaluator on listed families (`Cascade.Listed`) -/

theorem Field.mem_listedAnswers_iff [DecidableEq A] (ws : List M) (q : M → A) (a : A) :
    a ∈ Cascade.Listed.answers ws q ↔ a ∈ Field {m | m ∈ ws} q := by
  rw [Cascade.Listed.mem_answers, Field.mem_iff]
  rfl

theorem Field.listedEval_noAdmissible_iff [DecidableEq A] (ws : List M) (q : M → A) :
    Cascade.Listed.eval ws q = .noAdmissible ↔ {m | m ∈ ws} = (∅ : Set M) := by
  rw [Cascade.Listed.eval_noAdmissible_iff]
  constructor
  · rintro rfl; ext m; simp
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro m hm
    have : m ∈ ({m | m ∈ ws} : Set M) := hm
    rw [h] at this
    exact this

theorem Field.listedEval_determined_iff [DecidableEq A] (ws : List M) (q : M → A) (a : A) :
    Cascade.Listed.eval ws q = .determined a ↔ Field.Determined {m | m ∈ ws} q a := by
  rw [Cascade.Listed.eval_determined_iff]
  unfold Cascade.Listed.Determined Field.Determined
  constructor
  · rintro ⟨hne, h⟩
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil ws hne
    exact ⟨⟨m, hm⟩, h⟩
  · rintro ⟨⟨m, hm⟩, h⟩
    exact ⟨List.ne_nil_of_mem hm, h⟩

theorem Field.listedEval_underdetermined_iff [DecidableEq A] (ws : List M) (q : M → A) :
    (∃ l, Cascade.Listed.eval ws q = .underdetermined l) ↔ Field.Underdetermined {m | m ∈ ws} q := by
  rw [Cascade.Listed.eval_underdetermined_iff]
  rfl

end Field

end Cascade.Answer
