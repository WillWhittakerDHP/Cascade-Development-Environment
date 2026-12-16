import CascadeMemory.Corpus.Matching.Selected

/-!
# Matching · composition through a middle region, in both readings

The adopted module proves that matchings compose through a declared middle region and that a composite can
be a matching when its first factor is not.  Here: assignments compose the same way; in the adopted
example the second factor has no matching either; and the same failure occurs for assignments, with its own
witness.
-/

namespace Corpus.Matching
open Organization.Lift

variable {A B C : Type} {R : A → B → Prop} {S : B → C → Prop} {U : Set A} {V : Set B} {W : Set C}

/-- **Assignments compose through the middle region.** -/
theorem assignment_compVia (h₁ : Assignment R U V) (h₂ : Assignment S V W) :
    Assignment (compVia R S V) U W := by
  obtain ⟨f, hf, hR⟩ := h₁
  obtain ⟨g, hg, hS⟩ := h₂
  exact ⟨g ∘ f, hg.comp hf, fun a => ⟨(f a).1, (f a).2, hR a, hS (f a)⟩⟩

/-- **A composite matching, neither factor a matching.**  One point to one point through a two-point
middle region: no matching of one point onto two, and none of two points onto one. -/
theorem composite_matching_neither_factor :
    Matching (compVia (fun (_ : Unit) (_ : Bool) => True) (fun (_ : Bool) (_ : Unit) => True)
        Set.univ) (Set.univ : Set Unit) (Set.univ : Set Unit) ∧
      ¬ Matching (fun (_ : Unit) (_ : Bool) => True) (Set.univ : Set Unit) (Set.univ : Set Bool) ∧
      ¬ Matching (fun (_ : Bool) (_ : Unit) => True) (Set.univ : Set Bool) (Set.univ : Set Unit) := by
  refine ⟨MatchingComposition.composite_matching_no_factor.1,
    MatchingComposition.composite_matching_no_factor.2, ?_⟩
  rintro ⟨f, hf, -⟩
  have h : f ⟨true, trivial⟩ = f ⟨false, trivial⟩ := Subtype.ext (Subsingleton.elim _ _)
  have h2 := congrArg Subtype.val (hf.1 h)
  exact absurd h2 (by decide)

/-- **A composite assignment, neither factor an assignment.**  Two sources both allowed only the middle
point `0`; the middle point `0` allowed both targets and the middle point `1` allowed none.  Through the
middle region the composite allows every pair, so the identity is an assignment; the first factor cannot
separate its two sources and the second has nothing for the middle point `1`. -/
theorem composite_assignment_neither_factor :
    let R : Fin 2 → Fin 2 → Prop := fun _ b => b = 0
    let S : Fin 2 → Fin 2 → Prop := fun b _ => b = 0
    Assignment (compVia R S Set.univ) Set.univ Set.univ ∧
      ¬ Assignment R Set.univ Set.univ ∧ ¬ Assignment S Set.univ Set.univ := by
  intro R S
  refine ⟨⟨id, Function.injective_id, fun _ => ⟨0, trivial, rfl, rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨f, hf, hR⟩
    have h0 : (f ⟨0, trivial⟩).1 = 0 := hR ⟨0, trivial⟩
    have h1 : (f ⟨1, trivial⟩).1 = 0 := hR ⟨1, trivial⟩
    have h := congrArg Subtype.val (hf (Subtype.ext (h0.trans h1.symm)))
    exact absurd h (by decide)
  · rintro ⟨f, -, hS⟩
    have h : (1 : Fin 2) = 0 := hS ⟨1, trivial⟩
    exact absurd h (by decide)

end Corpus.Matching
