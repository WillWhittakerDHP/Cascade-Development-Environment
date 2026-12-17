import Cascade.Support
import Mathlib.Tactic

/-!
# B1-A05 — relevance on a correlated family is §9.4 support theory (the pair encoding)

Research Lean (not adopted).  Formalizes the core of librarian-1's bridge BRG-0005 (B1-A05).

A question `f` on a family `D ⊆ ι → β` (not necessarily a product).  A set `J` of coordinates
**determines** `f` on `D` when members of `D` agreeing on `J` give the same answer (a functional
dependence `J → f`, a dependence atom `=(J, f)`).  Encode it as a premise catalogue of Book I §9.4:
situations are ordered pairs of members with different answers; premise `i` says the pair agrees at
`i`; the question is constant and the excluded set is everything.  Then

* `excludes_iff_determines`: `J` excludes iff `J` determines `f` on `D`;
* `isSupport_iff_minimal`: supports are exactly the minimal determining sets;
* `essential_iff_flip`: §9.4 **essential** (removal from the full catalogue alone) is exactly a single
  flip *inside `D`* that changes the answer;
* `relevant_iff`: §9.4 **relevant** is membership in some minimal determining set;
* `Diag`: on `D = {00, 11}` with `f` the first bit, no coordinate is essential and both are relevant
  — on a correlated family single-flip sensitivity misses coordinates the question depends on, which
  is §9.4's "alternatives".
-/

namespace B1A05.Pair
open Cascade.Support

section General
variable {ι β γ : Type} (D : Set (ι → β)) (f : (ι → β) → γ)

/-- Pairs of members with different answers. -/
def base : Set ((ι → β) × (ι → β)) := {xy | xy.1 ∈ D ∧ xy.2 ∈ D ∧ f xy.1 ≠ f xy.2}

/-- Premise `i`: the pair agrees at `i`. -/
def prem (i : ι) (xy : (ι → β) × (ι → β)) : Prop := xy.1 i = xy.2 i

/-- `J` determines `f` on `D`. -/
def Determines (J : Set ι) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, (∀ i ∈ J, x i = y i) → f x = f y

variable {D f}

theorem excludes_iff_determines (J : Set ι) :
    Excludes (base D f) prem (fun _ => ()) Set.univ J ↔ Determines D f J := by
  constructor
  · intro h x hx y hy hJ
    by_contra hne
    exact h (x, y) ⟨⟨hx, hy, hne⟩, fun i hi => hJ i hi⟩ trivial
  · rintro h ⟨x, y⟩ ⟨⟨hx, hy, hne⟩, hJ⟩ -
    exact hne (h x hx y hy hJ)

/-- The full coordinate set determines `f`. -/
theorem determines_univ : Determines D f Set.univ := by
  intro x _ y _ h
  have : x = y := funext fun i => h i trivial
  rw [this]

/-- **Supports are the minimal determining sets.** -/
theorem isSupport_iff_minimal (S : Set ι) :
    IsSupport (base D f) prem (fun _ => ()) Set.univ Set.univ S ↔
      Determines D f S ∧ ∀ T, T ⊂ S → ¬ Determines D f T := by
  simp only [IsSupport, excludes_iff_determines, Set.subset_univ, true_and]

/-- **§9.4 essential = a single flip inside the family changes the answer.** -/
theorem essential_iff_flip (i : ι) :
    Essential (base D f) prem (fun _ => ()) Set.univ Set.univ i ↔
      ∃ x ∈ D, ∃ y ∈ D, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y := by
  simp only [Essential, Set.mem_univ, true_and, excludes_iff_determines]
  constructor
  · rintro ⟨-, h⟩
    by_contra hn
    push Not at hn
    exact h fun x hx y hy hJ => by
      by_contra hne
      exact hne (hn x hx y hy (fun j hj => hJ j ⟨trivial, hj⟩))
  · rintro ⟨x, hx, y, hy, hag, hne⟩
    exact ⟨determines_univ, fun h => hne (h x hx y hy fun j hj => hag j hj.2)⟩

/-- **§9.4 relevant = in some minimal determining set.** -/
theorem relevant_iff (i : ι) :
    Cascade.Support.Relevant (base D f) prem (fun _ => ()) Set.univ Set.univ i ↔
      ∃ S, (Determines D f S ∧ ∀ T, T ⊂ S → ¬ Determines D f T) ∧ i ∈ S := by
  simp only [Cascade.Support.Relevant, isSupport_iff_minimal]

end General

/-! ## The diagonal: `{00, 11}`, question = first bit -/

namespace Diag

def DD : Set (Fin 2 → Bool) := {x | x 0 = x 1}
def ff : (Fin 2 → Bool) → Bool := fun x => x 0

theorem det_single (i : Fin 2) : Determines DD ff {i} := by
  intro x hx y hy h
  have hxi := h i rfl
  change x 0 = x 1 at hx
  change y 0 = y 1 at hy
  change x 0 = y 0
  fin_cases i
  · exact hxi
  · rw [hx, hy]; exact hxi

theorem not_det_empty : ¬ Determines DD ff ∅ := by
  intro h
  have := h (fun _ => true) rfl (fun _ => false) rfl (fun _ h => absurd h (Set.notMem_empty _))
  simp [ff] at this

/-- No coordinate is essential: no single flip stays inside `DD`. -/
theorem none_essential (i : Fin 2) :
    ¬ Essential (base DD ff) prem (fun _ => ()) Set.univ Set.univ i := by
  rw [essential_iff_flip]
  rintro ⟨x, hx, y, hy, hag, hne⟩
  change x 0 = x 1 at hx
  change y 0 = y 1 at hy
  apply hne
  change x 0 = y 0
  fin_cases i
  · rw [hx, hy]; exact hag 1 (by decide)
  · exact hag 0 (by decide)

/-- Both coordinates are relevant: each alone is a minimal determining set. -/
theorem both_relevant (i : Fin 2) :
    Cascade.Support.Relevant (base DD ff) prem (fun _ => ()) Set.univ Set.univ i := by
  rw [relevant_iff]
  refine ⟨{i}, ⟨det_single i, fun T hT => ?_⟩, rfl⟩
  have : T = ∅ := by
    rcases Set.subset_singleton_iff_eq.1 hT.1 with h | h
    · exact h
    · exact absurd (h ▸ le_refl _) hT.2
  subst this; exact not_det_empty

end Diag

end B1A05.Pair
