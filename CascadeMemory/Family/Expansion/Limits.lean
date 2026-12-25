import Cascade.Observation
import Cascade.Answer.Field
import Cascade.Family
import Mathlib.Tactic
import CascadeMemory.Family.Expansion.ToleranceGrades

open Cascade.Family.Expansion.Refinement (Confused)
open Cascade.Family.Expansion.Examples.FourPoint (o s)

/-!
# Grades of progress, and where they come apart

How much an observation `o` contributes beside `s` to a question `q`, short of completing it, has three grades.
`G1'`: some block of the cells of `s` that `o` gives reaches a single answer in a cell that had several.  `G2`: some
nonempty block has fewer answers than its cell.  `G3`: `o` separates some confused pair, which is to say that `o` is
needed beside some further observation (`contributes_iff_needed_somewhere`).  Each gives the next (`G1'.g2`, `G2.g3`),
and at completion, where `s` alone fails, all three hold (`completion_all`): `G1'` and `G2` are the grades up to a
tolerance with equality for the tolerances (`Refinement.exact_grades`).  The hypotheses matter.  Without a cell that had
several answers, `G1` gives neither of the others (`Examples.FirstBlock`); without a nonempty block, `G2bare` does not
give `G3` (`Examples.SecondBareBlock`).  No grade gives the one before: every block of a cell can have fewer answers
than the cell and none a single answer (`Examples.FourAnswers.converse_fails`), and `o` can separate a confused pair and
narrow no cell (`Examples.FourPoint.converse_fails`).  A subfamily has no confused pair that the family lacks
(`Refinement.confused_mono`), so `G3` can be lost under restriction and not gained.
An `o` that resolves `q` alone completes every `s` (`Cascade.Observation.Resolves.trans`).

A coarsest completion can have a joint kernel strictly finer than that of `(s, q)` (`Examples.FinerJoint`).
-/

namespace Cascade.Family.Expansion.Limits

open Cascade.Observation Cascade.Family Classical

section General
variable {M B C A : Type}


/-! ## Contributing at all: separating a confused pair, or being needed beside some `o'` -/

theorem contributes_iff_needed_somewhere {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    (∃ x y, Confused Γ s q x y ∧ o x ≠ o y) ↔
      ∃ o' : M → Option A, Resolves Γ (fun m => (s m, o m, o' m)) q ∧
        ¬ Resolves Γ (fun m => (s m, o' m)) q := by
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hs, hq⟩, ho⟩
    refine ⟨fun m => if m = x ∨ m = y then none else some (q m), ?_, ?_⟩
    · intro m hm m' hm' he
      simp only [Prod.mk.injEq] at he
      obtain ⟨hs', ho', hr⟩ := he
      by_cases h1 : m = x ∨ m = y
      · by_cases h2 : m' = x ∨ m' = y
        · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · rfl
          · exact absurd ho' ho
          · exact absurd ho'.symm ho
          · rfl
        · simp [h1, h2] at hr
      · by_cases h2 : m' = x ∨ m' = y
        · simp [h1, h2] at hr
        · simpa [h1, h2] using hr
    · intro h
      exact hq (h x hx y hy (by simp [hs]))
  · rintro ⟨o', h1, h2⟩
    simp only [Resolves, not_forall] at h2
    obtain ⟨x, hx, y, hy, he, hq⟩ := h2
    simp only [Prod.mk.injEq] at he
    refine ⟨x, y, ⟨hx, hy, he.1, hq⟩, fun ho => hq (h1 x hx y hy ?_)⟩
    simp [he.1, ho, he.2]

/-! ## Grades of progress -/

abbrev Blk (Γ : Set M) (s : M → B) (o : M → C) (b : B) (c : C) : Set M :=
  restrict (restrict Γ fun m => s m = b) fun m => o m = c

abbrev Cell (Γ : Set M) (s : M → B) (b : B) : Set M := restrict Γ fun m => s m = b

/-- Some block reaches a single answer; its cell may have had only that one already. -/
def G1 (Γ : Set M) (s : M → B) (o : M → C) (q : M → A) : Prop :=
  ∃ b c, (Cascade.Answer.Field (Blk Γ s o b c) q).Nonempty ∧
    (Cascade.Answer.Field (Blk Γ s o b c) q).Subsingleton

/-- A block of a cell with several answers reaches a single answer. -/
def G1' (Γ : Set M) (s : M → B) (o : M → C) (q : M → A) : Prop :=
  ∃ b c, (Cascade.Answer.Field (Blk Γ s o b c) q).Nonempty ∧
    (Cascade.Answer.Field (Blk Γ s o b c) q).Subsingleton ∧
    ¬ (Cascade.Answer.Field (Cell Γ s b) q).Subsingleton

/-- Some nonempty block has strictly fewer answers than its cell. -/
def G2 (Γ : Set M) (s : M → B) (o : M → C) (q : M → A) : Prop :=
  ∃ b c, (Cascade.Answer.Field (Blk Γ s o b c) q).Nonempty ∧
    Cascade.Answer.Field (Blk Γ s o b c) q ⊂ Cascade.Answer.Field (Cell Γ s b) q

/-- `G2` without asking that the block be nonempty. -/
def G2bare (Γ : Set M) (s : M → B) (o : M → C) (q : M → A) : Prop :=
  ∃ b c, Cascade.Answer.Field (Blk Γ s o b c) q ⊂ Cascade.Answer.Field (Cell Γ s b) q

/-- `o` separates some confused pair. -/
def G3 (Γ : Set M) (s : M → B) (o : M → C) (q : M → A) : Prop :=
  ∃ x y, Confused Γ s q x y ∧ o x ≠ o y

end General
end Cascade.Family.Expansion.Limits

namespace Cascade.Family.Expansion.Refinement
open Cascade.Answer Cascade.Observation Limits

variable {M B C A : Type} {Γ : Set M} {s : M → B} {o : M → C} {q : M → A}

theorem exact_grades :
    (G1' Γ s o q ↔ ∃ x ∈ Γ, SettlesAt Γ Eq Eq s o q x) ∧ (G2 Γ s o q ↔ ∃ x ∈ Γ, NarrowsAt Γ Eq Eq s o q x) := by
  have hc (x) : leftAt Γ Eq s q x = Field (Cell Γ s (s x)) q := by
    simp only [leftAt, Cell, Cascade.Family.restrict, eq_comm]
  have hb (x) : leftAt Γ (fun a b => a.1 = b.1 ∧ a.2 = b.2) (fun m => (s m, o m)) q x =
      Field (Blk Γ s o (s x) (o x)) q := by
    simp only [leftAt, Blk, Cascade.Family.restrict, eq_comm]
    congr 1; ext; simp [and_assoc]
  have hne {x} (hx : x ∈ Γ) : (Field (Blk Γ s o (s x) (o x)) q).Nonempty := ⟨q x, x, ⟨⟨hx, rfl⟩, rfl⟩, rfl⟩
  simp only [SettlesAt, NarrowsAt, hc, hb, G1', G2]
  constructor <;> constructor
  · rintro ⟨_, _, ⟨_, x, ⟨⟨hx, rfl⟩, rfl⟩, -⟩, h⟩; exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨_, _, hne hx, h⟩
  · rintro ⟨_, _, ⟨_, x, ⟨⟨hx, rfl⟩, rfl⟩, -⟩, h⟩; exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨_, _, hne hx, h⟩

end Cascade.Family.Expansion.Refinement

namespace Cascade.Family.Expansion.Limits
open Cascade.Observation Cascade.Family Classical

section Order
variable {M B C A : Type} {Γ : Set M} {s : M → B} {o : M → C} {q : M → A}

theorem G1'.g2 (h : G1' Γ s o q) : G2 Γ s o q :=
  let ⟨x, hx, h⟩ := Refinement.exact_grades.1.1 h
  Refinement.exact_grades.2.2 ⟨x, hx, h.narrowsAt⟩

theorem G2.g3 (h : G2 Γ s o q) : G3 Γ s o q :=
  let ⟨x, hx, h⟩ := Refinement.exact_grades.2.1 h
  let ⟨y, hy⟩ := h.separates (fun _ => rfl) (fun _ => rfl) hx
  ⟨x, y, hy⟩

theorem completion_all (hs : ¬ Resolves Γ s q) (hc : Resolves Γ (fun m => (s m, o m)) q) :
    G1' Γ s o q ∧ G2 Γ s o q ∧ G3 Γ s o q := by
  have h : G1' Γ s o q := by
    simp only [Resolves, not_forall] at hs
    obtain ⟨x, hx, y, hy, h⟩ := hs
    exact Refinement.exact_grades.1.2 ⟨x, hx, (Refinement.settlesAt_of_completes (fun _ => rfl)
      (fun x hx y hy e => hc x hx y hy (Prod.ext e.1 e.2)) hx).2 ⟨y, hx, hy, h.1, h.2⟩⟩
  exact ⟨h, h.g2, h.g2.g3⟩

end Order

/-! ### `G1` does not imply `G2`: `s` already resolves `q` -/
end Cascade.Family.Expansion.Limits
namespace Cascade.Family.Expansion.Examples.FirstBlock
open Cascade.Observation Cascade.Family Classical
def s : Bool → Bool := id
def q : Bool → Bool := id
def o : Bool → Unit := fun _ => ()

theorem g1 : Limits.G1 Set.univ FirstBlock.s o q := by
  refine ⟨false, (), ⟨false, false, ⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨m, ⟨⟨-, hm⟩, -⟩, rfl⟩ _ ⟨m', ⟨⟨-, hm'⟩, -⟩, rfl⟩
  simp only [FirstBlock.s, q, id] at hm hm' ⊢
  rw [hm, hm']

theorem not_g3 : ¬ Limits.G3 Set.univ FirstBlock.s o q := by
  rintro ⟨x, y, ⟨-, -, hs, hq⟩, -⟩
  exact hq hs

theorem not_g2 : ¬ Limits.G2 Set.univ FirstBlock.s o q := fun h => not_g3 h.g3
end Cascade.Family.Expansion.Examples.FirstBlock

/-! ### `G2bare` does not imply `G3`: a constant `o` and a block that is empty -/

namespace Cascade.Family.Expansion.Examples.SecondBareBlock
open Cascade.Observation Cascade.Family Classical
def s : Bool → Unit := fun _ => ()
def q : Bool → Bool := id
def o : Bool → Bool := fun _ => true

theorem g2bare : Limits.G2bare Set.univ SecondBareBlock.s o q := by
  refine ⟨(), false, ?_⟩
  have he : Cascade.Answer.Field (Limits.Blk Set.univ SecondBareBlock.s o () false) q = ∅ := by
    ext a; simp [Cascade.Answer.Field, Limits.Blk, restrict, o]
  rw [he]
  exact Set.empty_ssubset.2 ⟨false, false, ⟨trivial, rfl⟩, rfl⟩

theorem not_g3 : ¬ Limits.G3 Set.univ SecondBareBlock.s o q := by
  rintro ⟨x, y, -, ho⟩
  exact ho rfl
end Cascade.Family.Expansion.Examples.SecondBareBlock

/-! ### `G2` does not imply `G1`: one cell of four points with answers 0,1,2,3, split {0,1} | {2,3} -/

namespace Cascade.Family.Expansion.Examples.FourAnswers
open Cascade.Observation Cascade.Family

def q : Fin 4 → Fin 4 := id

theorem mem_sub (c : Bool) (a : Fin 4) :
    a ∈ Cascade.Answer.Field (restrict (restrict Set.univ fun m => s m = ()) fun m => o m = c) q ↔
      o a = c := by
  constructor
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    exact hx
  · intro h
    exact ⟨a, ⟨⟨trivial, rfl⟩, h⟩, rfl⟩

theorem parent_univ :
    Cascade.Answer.Field (restrict Set.univ fun m => s m = ()) q = Set.univ :=
  Set.eq_univ_of_forall fun a => ⟨a, ⟨trivial, rfl⟩, rfl⟩

theorem converse_fails :
    (∀ c : Bool,
      Cascade.Answer.Field (restrict (restrict Set.univ fun m => s m = ()) fun m => o m = c) q ⊂
        Cascade.Answer.Field (restrict Set.univ fun m => s m = ()) q) ∧
    (∀ (b : Unit) (c : Bool),
      ¬ (Cascade.Answer.Field (restrict (restrict Set.univ fun m => s m = b) fun m => o m = c) q).Subsingleton) := by
  refine ⟨fun c => ?_, fun b c h => ?_⟩
  · refine (Cascade.Family.restrict_field_sub _ _ q).ssubset_of_ne fun he => ?_
    rw [parent_univ, Set.eq_univ_iff_forall] at he
    cases c
    · have := (mem_sub false 3).1 (he 3)
      exact absurd this (by decide)
    · have := (mem_sub true 0).1 (he 0)
      exact absurd this (by decide)
  · cases b
    cases c
    · have := h ((mem_sub false 0).2 rfl) ((mem_sub false 1).2 rfl)
      exact absurd this (by decide)
    · have := h ((mem_sub true 2).2 rfl) ((mem_sub true 3).2 rfl)
      exact absurd this (by decide)

end Cascade.Family.Expansion.Examples.FourAnswers

/-! ### A coarsest completing `o` whose joint kernel is strictly finer than that of `(s, q)` -/

namespace Cascade.Family.Expansion.Examples.FinerJoint
open Cascade.Observation Cascade.Family Classical
def s : Fin 5 → Bool := ![false, false, false, true, true]
def q : Fin 5 → Bool := ![false, false, true, false, true]
def o : Fin 5 → Fin 3 := ![0, 1, 2, 0, 1]

theorem completes : Resolves Set.univ (fun m => (FinerJoint.s m, o m)) q := by
  intro x _ y _ h
  revert h; revert x y; decide

theorem coarsest {C : Type} (g : Fin 3 → C) (i j : Fin 3) (hij : i ≠ j) (hg : g i = g j) :
    ¬ Resolves Set.univ (fun m => (FinerJoint.s m, g (o m))) q := by
  intro h
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact absurd (h 3 trivial 4 trivial (Prod.ext rfl hg)) (by decide)
  · exact absurd (h 0 trivial 2 trivial (Prod.ext rfl hg)) (by decide)
  · exact absurd (h 4 trivial 3 trivial (Prod.ext rfl hg)) (by decide)
  · exact hij rfl
  · exact absurd (h 1 trivial 2 trivial (Prod.ext rfl hg)) (by decide)
  · exact absurd (h 2 trivial 0 trivial (Prod.ext rfl hg)) (by decide)
  · exact absurd (h 2 trivial 1 trivial (Prod.ext rfl hg)) (by decide)
  · exact hij rfl

theorem strictly_finer : (FinerJoint.s 0, o 0) ≠ (FinerJoint.s 1, o 1) ∧
    (FinerJoint.s 0, q 0) = (FinerJoint.s 1, q 1) := by decide
end Cascade.Family.Expansion.Examples.FinerJoint
