import ASIMath.Components

/-!
# BookIII.State — a present formed from members sharing one assignment (core Lean only)

Book III first draft, NEW statements.  Elaborated with Lean 4.35.0, no Mathlib, against the unchanged source
module `ASIMath.Components` (and `ASIMath.Assembly`, which it imports).

A *star*: members `i : I`, each with private values `V i`, all reading one shared centre `σ : S`.  Member `i` offers
the alternatives `A i σ v`.  A *whole* is a centre with one private value per member, all alternatives holding at
that one centre.

* `star_whole_iff`: a whole exists iff some single centre is acceptable to every member.  (The members' private
  values are then chosen independently; classical choice.)
* `star_pairwise_not_whole`: three members, any two of which accept a common centre, with no whole.  A shared
  bearer of multiplicity three is where Book II 3.4(a) (multiplicity at most two) stops applying.
* `formed_iff_centre`: the source's `CPres.Valid` with a balance that always holds is a star per component:
  a formed present with given reference and installed data exists iff every component has one centre acceptable
  to all its members.  With a non-trivial balance the right-hand side is only necessary
  (`centre_of_formed`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BookIII.State

universe u v w

section Star
variable {I : Type u} {S : Type v} {V : I → Type w}

/-- A whole of the star: one centre, one private value per member. -/
def StarWhole (A : ∀ i, S → V i → Prop) : Prop := ∃ (σ : S) (r : ∀ i, V i), ∀ i, A i σ (r i)

/-- Each member, alone, has an acceptable centre. -/
def EachPossible (A : ∀ i, S → V i → Prop) : Prop := ∀ i, ∃ σ v, A i σ v

/-- Any two members accept a common centre. -/
def PairwisePossible (A : ∀ i, S → V i → Prop) : Prop := ∀ i j, ∃ σ, (∃ v, A i σ v) ∧ ∃ v, A j σ v

/-- One centre acceptable to all. -/
def CommonCentre (A : ∀ i, S → V i → Prop) : Prop := ∃ σ, ∀ i, ∃ v, A i σ v

theorem star_whole_iff (A : ∀ i, S → V i → Prop) : StarWhole A ↔ CommonCentre A := by
  constructor
  · rintro ⟨σ, r, h⟩
    exact ⟨σ, fun i => ⟨r i, h i⟩⟩
  · rintro ⟨σ, h⟩
    exact ⟨σ, fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

theorem pairwise_of_common {A : ∀ i, S → V i → Prop} (h : CommonCentre A) : PairwisePossible A := by
  obtain ⟨σ, hσ⟩ := h
  exact fun i j => ⟨σ, hσ i, hσ j⟩

theorem each_of_pairwise {A : ∀ i, S → V i → Prop} (h : PairwisePossible A) : EachPossible A := by
  intro i
  obtain ⟨σ, ⟨v, hv⟩, -⟩ := h i i
  exact ⟨σ, v, hv⟩

end Star

/-- Three members reading a centre in `Fin 3`; member `i` accepts every centre except `i`. -/
def avoid : ∀ _ : Fin 3, Fin 3 → Unit → Prop := fun i σ _ => σ ≠ i

/-- **Pairwise possible, no whole.** -/
theorem star_pairwise_not_whole : PairwisePossible avoid ∧ ¬ StarWhole avoid := by
  constructor
  · intro i j
    have h : ∃ σ : Fin 3, σ ≠ i ∧ σ ≠ j := by
      revert i j
      decide
    obtain ⟨σ, h1, h2⟩ := h
    exact ⟨σ, ⟨(), h1⟩, ⟨(), h2⟩⟩
  · rintro ⟨σ, r, h⟩
    exact h σ rfl

/-! ## The source's formation, with a balance that always holds -/

section Formed
open ASIMath
variable (W : CWhole)

/-- A formed present gives every component a centre acceptable to all its members.  No premise on the balance. -/
theorem centre_of_formed {x : W.X} {a : ∀ b, W.St b}
    (h : ∃ p : CPres W, p.x = x ∧ p.a = a ∧ p.Valid) :
    ∀ c, ∃ s, ∀ b, W.κ b = c → ∃ v, W.law b (a b) x s v := by
  obtain ⟨p, rfl, rfl, hp⟩ := h
  exact fun c => ⟨p.σ c, fun b hb => ⟨p.r b, by rw [← hb]; exact hp.1 b⟩⟩

/-- With a balance that always holds, formation is exactly a common centre per component. -/
theorem formed_iff_centre (hbal : ∀ c x a r, W.bal c x a r) (x : W.X) (a : ∀ b, W.St b) :
    (∃ p : CPres W, p.x = x ∧ p.a = a ∧ p.Valid) ↔
      ∀ c, ∃ s, ∀ b, W.κ b = c → ∃ v, W.law b (a b) x s v := by
  constructor
  · exact centre_of_formed W
  · intro h
    refine ⟨⟨x, a, fun c => Classical.choose (h c),
      fun b => Classical.choose (Classical.choose_spec (h (W.κ b)) b rfl)⟩, rfl, rfl, ?_, ?_⟩
    · intro b
      exact Classical.choose_spec (Classical.choose_spec (h (W.κ b)) b rfl)
    · intro c
      exact hbal c x _ _

end Formed

end BookIII.State
