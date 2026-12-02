import Cascade.Answer.Field
import Mathlib.Order.GaloisConnection.Basic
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
* **hull** — the interval approximation of a family of structures is a Galois connection
  (`hull_gc`); two searches decide every monotone question exactly iff the family contains its own
  bottom and top (`twoSearch_exact_iff`; intervals: `interval_bot_top`, `interval_exact`); the hull
  of a correlated family is sound (`hull_sound_yes`, `hull_sound_no`) but not complete
  (`hull_not_complete`, `hull_closure_strict`).

Nothing here constructs a family from physical evidence; the families are declared.
-/

namespace Cascade.Family
open Cascade.Answer

section Operations
variable {M A : Type}

/-! ## Operations on completion families and their answer contracts -/

/-- **Accept** evidence or a premise: keep the completions satisfying `e`. -/
def restrict (Γ : Set M) (e : M → Prop) : Set M := {m | m ∈ Γ ∧ e m}

theorem restrict_field_sub (Γ : Set M) (e : M → Prop) (q : M → A) :
    Field (restrict Γ e) q ⊆ Field Γ q := by
  rintro _ ⟨m, ⟨hm, _⟩, rfl⟩; exact ⟨m, hm, rfl⟩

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

/-- **Split** on a case predicate: the answer field is the union of the branches' fields. -/
theorem split_field (Γ : Set M) (c : M → Prop) (q : M → A) :
    Field Γ q = Field (restrict Γ c) q ∪ Field (restrict Γ (fun m => ¬ c m)) q := by
  ext a
  simp only [Field, restrict, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm, rfl⟩
    by_cases hc : c m
    · exact Or.inl ⟨m, ⟨hm, hc⟩, rfl⟩
    · exact Or.inr ⟨m, ⟨hm, hc⟩, rfl⟩
  · rintro (⟨m, ⟨hm, _⟩, rfl⟩ | ⟨m, ⟨hm, _⟩, rfl⟩) <;> exact ⟨m, hm, rfl⟩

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

/-- **Conservative expansion (set level).** If every base completion has at least one expansion,
every question about the base family keeps its exact field. -/
theorem expand_field {X : Type} {Γ : Set M} {I : M → Set X} (hI : ∀ m ∈ Γ, (I m).Nonempty)
    (q : M → A) : Field (expand Γ I) (q ∘ Prod.fst) = Field Γ q := by
  ext a
  simp only [Field, expand, Set.mem_image, Set.mem_ofPred_eq, Function.comp, Prod.exists]
  constructor
  · rintro ⟨m, x, ⟨hm, _⟩, rfl⟩; exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨x, hx⟩ := hI m hm
    exact ⟨m, x, ⟨hm, hx⟩, rfl⟩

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

/-- Set-level view theorem. -/
theorem field_view {M V A : Type} {Γ : Set M} {q : M → A} {α : M → V} {q' : V → A}
    (h : ∀ m ∈ Γ, q m = q' (α m)) : Cascade.Answer.Field Γ q = Cascade.Answer.Field (α '' Γ) q' := by
  ext a
  simp only [Cascade.Answer.Field, Set.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨α m, ⟨m, hm, rfl⟩, (h m hm).symm⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩; exact ⟨m, hm, h m hm⟩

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

/-! ## Hull and concretization: an actual Galois connection with a consumer -/

section Hull
variable {E : Type}

/-- Concretization of an interval `[L, U]` of structures (`L` in the dual order). -/
def conc (I : (Set E)ᵒᵈ × Set E) : Set (Set E) := {X | OrderDual.ofDual I.1 ⊆ X ∧ X ⊆ I.2}

/-- Hull of a family: its meet (guaranteed part) and join (possible part). -/
def hull (F : Set (Set E)) : (Set E)ᵒᵈ × Set E := (OrderDual.toDual (⋂₀ F), ⋃₀ F)

/-- **The hull is the best interval approximation**: `hull F ≤ I ↔ F ⊆ conc I`. -/
theorem hull_gc : GaloisConnection (hull (E := E)) conc := by
  intro F I
  simp only [hull, conc, Prod.le_def, OrderDual.toDual_le]
  constructor
  · rintro ⟨h1, h2⟩ X hX
    exact ⟨fun e he => (Set.mem_sInter.mp (h1 he)) X hX, fun e he => h2 ⟨X, hX, he⟩⟩
  · intro h
    refine ⟨fun e he => Set.mem_sInter.mpr fun X hX => (h hX).1 he, ?_⟩
    rintro e ⟨X, hX, he⟩
    exact (h hX).2 he

/-- A question on structures is monotone (upward closed). -/
def MonoQ (Q : Set E → Prop) : Prop := ∀ X Y, X ⊆ Y → Q X → Q Y

/-- Soundness of the upper search: if no answer `yes` is possible on the join, none is possible
in the family. -/
theorem hull_sound_yes {Q : Set E → Prop} (hQ : MonoQ Q) {F : Set (Set E)} :
    (∃ X ∈ F, Q X) → Q (⋃₀ F) := by
  rintro ⟨X, hX, hq⟩; exact hQ X _ (Set.subset_sUnion_of_mem hX) hq

/-- Soundness of the lower search. -/
theorem hull_sound_no {Q : Set E → Prop} (hQ : MonoQ Q) {F : Set (Set E)} :
    (∃ X ∈ F, ¬ Q X) → ¬ Q (⋂₀ F) := by
  rintro ⟨X, hX, hq⟩ h; exact hq (hQ _ X (Set.sInter_subset_of_mem hX) h)

/-- **Two-search exactness criterion.** For a nonempty family, the two searches (`Q` on the
join, `Q` on the meet) decide the possible answers of **every** monotone question exactly iff
the family contains its own bottom and top. -/
theorem twoSearch_exact_iff (F : Set (Set E)) :
    (∀ Q : Set E → Prop, MonoQ Q →
        ((∃ X ∈ F, Q X) ↔ Q (⋃₀ F)) ∧ ((∃ X ∈ F, ¬ Q X) ↔ ¬ Q (⋂₀ F))) ↔
      (⋂₀ F ∈ F ∧ ⋃₀ F ∈ F) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hQ : MonoQ (fun X => ¬ X ⊆ ⋂₀ F) := fun X Y hXY hX hY => hX (hXY.trans hY)
      obtain ⟨X, hX, hq⟩ := ((h _ hQ).2).mpr (fun hn => hn le_rfl)
      simp only [not_not] at hq
      exact (le_antisymm hq (Set.sInter_subset_of_mem hX)) ▸ hX
    · have hQ : MonoQ (fun X => ⋃₀ F ⊆ X) := fun X Y hXY hX => hX.trans hXY
      obtain ⟨X, hX, hq⟩ := ((h _ hQ).1).mpr le_rfl
      exact (le_antisymm (Set.subset_sUnion_of_mem hX) hq) ▸ hX
  · rintro ⟨hbot, htop⟩ Q hQ
    exact ⟨⟨hull_sound_yes hQ, fun h => ⟨_, htop, h⟩⟩,
      ⟨hull_sound_no hQ, fun h => ⟨_, hbot, h⟩⟩⟩

/-- Every nonempty interval contains its bottom and top, hence is decided exactly by two
searches. -/
theorem interval_bot_top {L U : Set E} (hLU : L ⊆ U) :
    ⋂₀ conc (OrderDual.toDual L, U) = L ∧ ⋃₀ conc (OrderDual.toDual L, U) = U := by
  have hL : L ∈ conc (OrderDual.toDual L, U) := ⟨le_rfl, hLU⟩
  have hU : U ∈ conc (OrderDual.toDual L, U) := ⟨hLU, le_rfl⟩
  refine ⟨le_antisymm (Set.sInter_subset_of_mem hL) ?_, le_antisymm ?_ (Set.subset_sUnion_of_mem hU)⟩
  · exact Set.subset_sInter fun X hX => hX.1
  · exact Set.sUnion_subset fun X hX => hX.2

theorem interval_exact {L U : Set E} (hLU : L ⊆ U) {Q : Set E → Prop} (hQ : MonoQ Q) :
    ((∃ X ∈ conc (OrderDual.toDual L, U), Q X) ↔ Q U) ∧
      ((∃ X ∈ conc (OrderDual.toDual L, U), ¬ Q X) ↔ ¬ Q L) := by
  have hb := interval_bot_top hLU
  have hL : L ∈ conc (OrderDual.toDual L, U) := ⟨le_rfl, hLU⟩
  have hU : U ∈ conc (OrderDual.toDual L, U) := ⟨hLU, le_rfl⟩
  have h1 : ⋂₀ conc (OrderDual.toDual L, U) ∈ conc (OrderDual.toDual L, U) := by
    rw [hb.1]; exact hL
  have h2 : ⋃₀ conc (OrderDual.toDual L, U) ∈ conc (OrderDual.toDual L, U) := by
    rw [hb.2]; exact hU
  have := (twoSearch_exact_iff (conc (OrderDual.toDual L, U))).mpr ⟨h1, h2⟩ Q hQ
  rwa [hb.1, hb.2] at this

/-- **The hull of a correlated family is not complete**: two alternatives, each without a
two-step passage `0 → 1 → 2`, whose join has one (invented passage). -/
theorem hull_not_complete :
    ∃ (F : Set (Set (Fin 3 × Fin 3))) (Q : Set (Fin 3 × Fin 3) → Prop), MonoQ Q ∧
      ¬ (∃ X ∈ F, Q X) ∧ Q (⋃₀ F) := by
  refine ⟨{{(0, 1)}, {(1, 2)}}, fun X => (0, 1) ∈ X ∧ (1, 2) ∈ X,
    fun X Y h hX => ⟨h hX.1, h hX.2⟩, ?_, ?_⟩
  · rintro ⟨X, hX, h1, h2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl <;> simp at h1 h2
  · exact ⟨⟨{(0, 1)}, by simp, rfl⟩, ⟨{(1, 2)}, by simp, rfl⟩⟩

/-- The closure `conc ∘ hull` can strictly enlarge a family: correlation is lost. -/
theorem hull_closure_strict :
    ∃ F : Set (Set (Fin 3 × Fin 3)), F ⊂ conc (hull F) := by
  refine ⟨{{(0, 1)}, {(1, 2)}}, ⟨hull_gc.le_u_l _, fun h => ?_⟩⟩
  have hmem : ({(0, 1), (1, 2)} : Set (Fin 3 × Fin 3)) ∈ conc (hull {{(0, 1)}, {(1, 2)}}) := by
    refine ⟨?_, ?_⟩
    · intro e he
      have h1 := Set.mem_sInter.mp he {(0, 1)} (by simp)
      have h2 := Set.mem_sInter.mp he {(1, 2)} (by simp)
      simp only [Set.mem_singleton_iff] at h1 h2
      rw [h1] at h2; simp at h2
    · rintro e he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl
      · exact ⟨{(0, 1)}, by simp, rfl⟩
      · exact ⟨{(1, 2)}, by simp, rfl⟩
  have := h hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with h' | h'
  · have : ((1 : Fin 3), (2 : Fin 3)) ∈ ({(0, 1)} : Set (Fin 3 × Fin 3)) := by
      rw [← h']; simp
    simp at this
  · have : ((0 : Fin 3), (1 : Fin 3)) ∈ ({(1, 2)} : Set (Fin 3 × Fin 3)) := by
      rw [← h']; simp
    simp at this

end Hull

end Cascade.Family
