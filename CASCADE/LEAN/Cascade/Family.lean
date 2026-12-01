import Cascade.Answer.Field
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Prod

/-!
# Cascade.Family — operations on families of completions, and what they do to answer fields

The operations of a declared family `Γ` and their contracts on the answer field
(`Cascade.Answer.Field`), each next to its operation:

* **accept** evidence or a premise — `restrict`: the field can only shrink
  (`restrict_field_sub`), a determined answer survives unless the evidence empties the family
  (`restrict_determined`), and the family before cannot be recovered from the family after
  (`restrict_not_injective`);
* **split** on a case — the field is the union of the branches' fields (`split_field`), and the
  branches restore the family exactly (`split_merge`);
* **materialize** one completion — its answer is in the field (`materialize_mem`) but does not
  answer for the family (`materialize_not_exact`);
* **revise** a hypothesis — no monotone contract (`revise_not_monotone`);
* **expand** the description by added vocabulary — `expand`: conservative when every completion
  has an expansion (`expand_field`); that premise is necessary in general (`expand_needs_premise`),
  equivalent to preserving all questions (`expand_cover_iff`, `expand_all_questions_iff`), and not
  necessary for one fixed question (`expand_fixed_not_necessary`);
* **view** — a question that factors through a view is answered on the image (`field_view`);
* **pair** two questions — the joint field lies inside the product of the separate fields
  (`pair_field_sub`), can be strictly smaller (`pair_field_strict`), and is the product exactly for
  product families (`pair_field_product`): correlated alternatives are not their marginals;
* **hull** — the hulls of families of sets and the two-search theorem are `Cascade.Family.Hull`.

Nothing here constructs a family from physical evidence; the families are declared.
-/

namespace Cascade.Family
open Cascade.Answer

section Operations
variable {M A : Type}

/-! ## Operations on completion families and their answer contracts -/

/-- **Accept** evidence or a premise: keep the completions satisfying `e`. -/
def restrict (Γ : Set M) (e : M → Prop) : Set M := {m | m ∈ Γ ∧ e m}

/-- Acceptance is monotonicity of the field (`Field.mono`) along `restrict Γ e ⊆ Γ`. -/
theorem restrict_field_sub (Γ : Set M) (e : M → Prop) (q : M → A) :
    Field (restrict Γ e) q ⊆ Field Γ q := Field.mono (fun _ hm => hm.1) q

theorem restrict_restrict (Γ : Set M) (e e' : M → Prop) :
    restrict (restrict Γ e) e' = restrict Γ (fun m => e m ∧ e' m) := by
  ext m; simp [restrict, and_assoc]

theorem restrict_comm (Γ : Set M) (e e' : M → Prop) :
    restrict (restrict Γ e) e' = restrict (restrict Γ e') e := by
  ext m; simp only [restrict, Set.mem_ofPred_eq]; tauto

theorem restrict_idem (Γ : Set M) (e : M → Prop) : restrict (restrict Γ e) e = restrict Γ e := by
  ext m; simp only [restrict, Set.mem_ofPred_eq]; tauto

/-- A determined answer survives accepted evidence **unless** the evidence empties the family
(then the outcome is `noAdmissible`, not the answer determined before the evidence). -/
theorem restrict_determined {Γ : Set M} {q : M → A} {a : A} (e : M → Prop)
    (h : Field.Determined Γ q a) (hne : (restrict Γ e).Nonempty) : Field.Determined (restrict Γ e) q a :=
  ⟨hne, fun m hm => h.2 m hm.1⟩

/-- **Restoration of a split** (an exact family-level inverse): the two branches retain all of
the family, so merging them recovers it. -/
theorem split_merge (Γ : Set M) (c : M → Prop) :
    restrict Γ c ∪ restrict Γ (fun m => ¬ c m) = Γ := by
  ext m
  simp only [restrict, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h; by_cases hc : c m
    · exact Or.inl ⟨h, hc⟩
    · exact Or.inr ⟨h, hc⟩

/-- **Split** on a case predicate: the answer field is the union of the branches' fields — the union law
(`Field.union`) applied to the restoration `split_merge`. -/
theorem split_field (Γ : Set M) (c : M → Prop) (q : M → A) :
    Field Γ q = Field (restrict Γ c) q ∪ Field (restrict Γ (fun m => ¬ c m)) q := by
  rw [← Field.union, split_merge]

/-- **Restriction forgets** (no inverse from the restricted family alone): two different
families with the same restriction.  Retraction of accepted evidence therefore needs the
pre-evidence family (provenance), not just the current one. -/
theorem restrict_not_injective :
    ∃ (Γ₁ Γ₂ : Set Bool) (e : Bool → Prop), Γ₁ ≠ Γ₂ ∧ restrict Γ₁ e = restrict Γ₂ e := by
  refine ⟨{true}, Set.univ, fun b => b = true, ?_, ?_⟩
  · intro h
    have : false ∈ ({true} : Set Bool) := by rw [h]; trivial
    simp at this
  · ext b; cases b <;> simp [restrict]

/-- **Materialize** one completion: its answer lies in the field … -/
theorem materialize_mem {Γ : Set M} {q : M → A} {m : M} (hm : m ∈ Γ) : q m ∈ Field Γ q :=
  ⟨m, hm, rfl⟩

/-- … but a materialized completion does not answer for the family. -/
theorem materialize_not_exact :
    ∃ (Γ : Set Bool) (m : Bool), m ∈ Γ ∧ Field Γ id ≠ {id m} := by
  refine ⟨Set.univ, true, trivial, fun h => ?_⟩
  have : false ∈ Field (Set.univ : Set Bool) id := ⟨false, trivial, rfl⟩
  rw [h] at this
  simp at this

/-- **Revise** (replace a hypothesis by another): no monotone contract in general.  The witness
here happens to be a widening (`{true} ⊆ univ`): it shows that a revision can enlarge the field
and destroy a determined answer, which evidence acceptance (`restrict`) never does. -/
theorem revise_not_monotone :
    ∃ (Γ Γ' : Set Bool), Field.Determined Γ id true ∧ Field.Underdetermined Γ' id :=
  ⟨{true}, Set.univ, ⟨⟨true, rfl⟩, fun m hm => hm⟩, true, trivial, false, trivial, by decide⟩

/-! ## Representation change: conservative expansion -/

/-- Expansion of each base completion by the interpretations `I m` of added vocabulary (for
example a decomposition of an undecomposed bearer). -/
def expand {X : Type} (Γ : Set M) (I : M → Set X) : Set (M × X) := {p | p.1 ∈ Γ ∧ p.2 ∈ I p.1}

/-- The trace of an expansion: the base situations that have an expansion. -/
theorem fst_image_expand {X : Type} (Γ : Set M) (I : M → Set X) :
    Prod.fst '' expand Γ I = {m | m ∈ Γ ∧ (I m).Nonempty} := by
  ext m
  simp only [expand, Set.mem_image, Set.mem_ofPred_eq, Prod.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨x, hm, hx⟩ => ⟨hm, x, hx⟩, fun ⟨hm, x, hx⟩ => ⟨x, hm, hx⟩⟩

/-- **Conservative expansion (set level).** If every base completion has at least one expansion,
every question about the base family keeps its exact field: the trace law (`Field.comp`) with the trace
`Prod.fst`, whose image is the covered part of the family (`fst_image_expand`). -/
theorem expand_field {X : Type} {Γ : Set M} {I : M → Set X} (hI : ∀ m ∈ Γ, (I m).Nonempty)
    (q : M → A) : Field (expand Γ I) (q ∘ Prod.fst) = Field Γ q := by
  rw [Field.comp, fst_image_expand]
  congr 1; ext m; exact ⟨fun h => h.1, fun h => ⟨h, hI m h⟩⟩

/-- The premise is necessary: a base completion without any expansion silently disappears. -/
theorem expand_needs_premise :
    ∃ (Γ : Set Bool) (I : Bool → Set Unit),
      Field (expand Γ I) (id ∘ Prod.fst) ≠ Field Γ id := by
  refine ⟨Set.univ, fun b => if b then Set.univ else ∅, fun h => ?_⟩
  have : false ∈ Field (Set.univ : Set Bool) id := ⟨false, trivial, rfl⟩
  rw [← h] at this
  obtain ⟨⟨b, u⟩, ⟨_, hu⟩, hb⟩ := this
  simp only [Function.comp, id] at hb
  subst hb
  simp at hu

/-! ## Joint answers -/

/-- The joint field of two questions lies inside the product of the separate fields … -/
theorem pair_field_sub {B : Type} (Γ : Set M) (q₁ : M → A) (q₂ : M → B) :
    Field Γ (fun m => (q₁ m, q₂ m)) ⊆ Field Γ q₁ ×ˢ Field Γ q₂ := by
  rintro _ ⟨m, hm, rfl⟩; exact ⟨⟨m, hm, rfl⟩, ⟨m, hm, rfl⟩⟩

/-- … and can be strictly smaller: correlated alternatives are not their Cartesian product. -/
theorem pair_field_strict :
    ∃ (Γ : Set (Bool × Bool)),
      Field Γ (fun m => (m.1, m.2)) ≠ Field Γ Prod.fst ×ˢ Field Γ Prod.snd := by
  refine ⟨{(true, true), (false, false)}, fun h => ?_⟩
  have hin : (true, false) ∈ Field ({(true, true), (false, false)} : Set (Bool × Bool)) Prod.fst ×ˢ
      Field ({(true, true), (false, false)} : Set (Bool × Bool)) Prod.snd := by
    refine ⟨⟨(true, true), by simp, rfl⟩, ⟨(false, false), by simp, rfl⟩⟩
  rw [← h] at hin
  obtain ⟨m, hm, he⟩ := hin
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl <;> simp at he

/-- Exactly the product when the family is a product of independent factors. -/
theorem pair_field_product {M₁ M₂ B : Type} (Γ₁ : Set M₁) (Γ₂ : Set M₂) (q₁ : M₁ → A)
    (q₂ : M₂ → B) :
    Field (Γ₁ ×ˢ Γ₂) (fun m => (q₁ m.1, q₂ m.2)) = Field Γ₁ q₁ ×ˢ Field Γ₂ q₂ := by
  ext ⟨a, b⟩
  simp only [Field, Set.mem_image, Set.mem_prod, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨m₁, m₂, ⟨h₁, h₂⟩, rfl, rfl⟩; exact ⟨⟨m₁, h₁, rfl⟩, ⟨m₂, h₂, rfl⟩⟩
  · rintro ⟨⟨m₁, h₁, rfl⟩, ⟨m₂, h₂, rfl⟩⟩; exact ⟨m₁, m₂, ⟨h₁, h₂⟩, rfl, rfl⟩

/-- **Set-level view theorem**: locality (`Field.congr`) and then the trace law (`Field.comp`). -/
theorem field_view {M V A : Type} {Γ : Set M} {q : M → A} {α : M → V} {q' : V → A}
    (h : ∀ m ∈ Γ, q m = q' (α m)) : Cascade.Answer.Field Γ q = Cascade.Answer.Field (α '' Γ) q' := by
  rw [← Field.comp]; exact Field.congr h

end Operations

/-! ## Coverage of expansions -/

section Expand
variable {M A X : Type}

/-- Coverage iff the projection of the expanded family is the base family (the identity
question). -/
theorem expand_cover_iff {Γ : Set M} {I : M → Set X} :
    (∀ m ∈ Γ, (I m).Nonempty) ↔ Field (expand Γ I) Prod.fst = Γ := by
  constructor
  · intro h
    have := expand_field h (A := M) id
    simpa [Field] using this
  · intro h m hm
    rw [← h] at hm
    obtain ⟨⟨m', x⟩, ⟨_, hx⟩, rfl⟩ := hm
    exact ⟨x, hx⟩

/-- Coverage iff **every** question about the base family (with any answer carrier) keeps its
exact field. -/
theorem expand_all_questions_iff {Γ : Set M} {I : M → Set X} :
    (∀ m ∈ Γ, (I m).Nonempty) ↔
      ∀ (B : Type) (q : M → B), Field (expand Γ I) (q ∘ Prod.fst) = Field Γ q := by
  constructor
  · intro h B q; exact expand_field h q
  · intro h
    apply expand_cover_iff.2
    have := h M id
    simpa [Field] using this

/-- For **one fixed** question coverage is not necessary. -/
theorem expand_fixed_not_necessary :
    ∃ (Γ : Set Bool) (I : Bool → Set Unit) (q : Bool → Bool),
      ¬ (∀ m ∈ Γ, (I m).Nonempty) ∧ Field (expand Γ I) (q ∘ Prod.fst) = Field Γ q := by
  refine ⟨Set.univ, fun b => if b then Set.univ else ∅, fun _ => true, ?_, ?_⟩
  · intro h; obtain ⟨u, hu⟩ := h false trivial; simp at hu
  · ext a
    simp only [Field, expand, Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, true_and,
      Function.comp, Prod.exists]
    constructor
    · rintro ⟨_, _, _, rfl⟩; exact ⟨true, rfl⟩
    · rintro ⟨_, rfl⟩; exact ⟨true, (), by simp, rfl⟩

end Expand


end Cascade.Family
