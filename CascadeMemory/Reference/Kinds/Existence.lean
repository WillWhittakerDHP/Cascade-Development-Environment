import Cascade.Answer.Field
import Cascade.Family
import Cascade.Verdict
import CascadeMemory.Language.GapCodes.PairCode
import Mathlib.Data.Set.Insert
import Mathlib.Data.Fintype.Basic

/-!
# Existence, designation and the four fields

1. The field of a Boolean question is one of the four subsets of `Bool` (`bool_field_cases`).
2. Under the law that denotation implies existence, the answer to "does what the description denotes exist?" is *yes* if
   the description denotes and *inapplicable* if not, so never *no* (`refExists_eq_denotes`).
3. In a `DualCase` a designation can concern an absent candidate.  Its restriction to existing candidates (`innerRef`)
   is lawful (`toRefCase_lawful`) and forgets which absent candidate was designated
   (`inner_forgets_absent_designation`); the references that any input of the reference language admits are such
   restrictions (`Designation.toWorld_ofWorld`).  An atomic predication has a neutral, a negative and a positive
   reading.  The negative is the neutral followed by the collapse of *inapplicable* into *no*
   (`negative_eq_collapse_neutral`), which identifies distinct fields (`collapse_loses_fields`).  The positive agrees
   with the neutral where the designated candidate exists (`positive_neutral_agree`) and has a value where it does not,
   the neutral being *inapplicable* there (`positive_answers_absent`).
4. Conformance to a plan is the positive reading of "it exists if it was called for" (`conforms`): it is *no* where a
   candidate that is called for and absent is designated, and every neutral reading is *inapplicable* there.  With the
   designation left open between two candidates, conformance is open and the absence stays determined
   (`Presentations.Counterexamples.planned_open_designation`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Kinds.Existence

open Cascade Cascade.Answer Cascade.Family
open Cascade.Language.GapCodes (collapse)

/-! ## The four fields of a Boolean question -/

section Four
variable {M : Type}

theorem bool_field_cases (Γ : Set M) (q : M → Bool) :
    Field Γ q = ∅ ∨ Field Γ q = {true} ∨ Field Γ q = {false} ∨ Field Γ q = Set.univ := by
  by_cases ht : true ∈ Field Γ q <;> by_cases hf : false ∈ Field Γ q
  · right; right; right
    ext b; cases b <;> simp [ht, hf]
  · right; left
    ext b; cases b <;> simp_all
  · right; right; left
    ext b; cases b <;> simp_all
  · left
    ext b; cases b <;> simp_all

end Four

/-! ## The description-based existence question -/

section Description
variable {C : Type}

/-- One case of a description's reference: what it denotes (if anything) and what exists. -/
structure RefCase (C : Type) where
  ref : Option C
  ex : C → Bool

/-- The law of the reference language: denotation implies existence. -/
def RefCase.Lawful (w : RefCase C) : Prop := ∀ c, w.ref = some c → w.ex c = true

/-- The polar question "does what the description denotes exist?" with presupposition "it denotes". -/
def refExists (w : RefCase C) : Ans :=
  match w.ref with
  | none => .inapplicable
  | some c => if w.ex c = true then .yes else .no

theorem refExists_eq_denotes {w : RefCase C} (hw : w.Lawful) :
    refExists w = if w.ref.isSome then .yes else .inapplicable := by
  unfold refExists
  cases h : w.ref with
  | none => rfl
  | some c => simp [hw c h]

end Description

/-! ## Dual-domain designation -/

section Dual
variable {C : Type}

/-- A case of the dual-domain semantics of positive free logic (Leblanc–Thomason; Lambert).  A designation can concern
any candidate, existing or not; attributes have values at every candidate; `ex` marks the inner domain.  Unlike a term
of the standard semantics, a designation may be to nothing (`desig = none`). -/
structure DualCase (C : Type) where
  desig : Option C
  ex : C → Bool
  called : C → Bool

/-- What is designated, if it exists.  `Cascade.Reference.Designation.nativeRef` is this restriction for numbered
candidates. -/
def innerRef (w : DualCase C) : Option C := w.desig.filter w.ex

/-- The inner restriction is a lawful reference case. -/
def toRefCase (w : DualCase C) : RefCase C := ⟨innerRef w, w.ex⟩

theorem toRefCase_lawful (w : DualCase C) : (toRefCase w).Lawful := by
  exact fun _ h => (Option.filter_eq_some_iff.1 h).2

theorem innerRef_of_exists (w : DualCase C) {c : C} (hd : w.desig = some c) (he : w.ex c = true) :
    innerRef w = some c := by
  simp [innerRef, hd, he]

theorem inner_forgets_absent_designation (w : DualCase C) {c c' : C} (hc : w.ex c = false)
    (hc' : w.ex c' = false) :
    innerRef { w with desig := some c } = innerRef { w with desig := none } ∧
      innerRef { w with desig := some c } = innerRef { w with desig := some c' } := by
  simp [innerRef, Option.filter, hc, hc']

/-- The neutral (presuppositional) reading of a predication of `val`: *inapplicable* unless an existing candidate is
designated. -/
def neutralRead (val : C → Bool) (w : DualCase C) : Ans :=
  match innerRef w with
  | none => .inapplicable
  | some c => if val c = true then .yes else .no

/-- The reading of negative free logic: false unless an existing candidate is designated. -/
def negativeRead (val : C → Bool) (w : DualCase C) : Bool :=
  match innerRef w with
  | none => false
  | some c => val c

/-- The reading of positive free logic: the value at the designated candidate, existing or not; there is a gap only
when nothing is designated. -/
def positiveRead (val : C → Bool) (w : DualCase C) : Option Bool := w.desig.map val

theorem negative_eq_collapse_neutral (val : C → Bool) (w : DualCase C) :
    negativeRead val w = collapse (neutralRead val w) := by
  unfold negativeRead neutralRead
  cases innerRef w with
  | none => rfl
  | some c => cases h : val c <;> simp [h, collapse]

theorem collapse_loses_fields :
    collapse '' {Ans.no} = collapse '' {Ans.inapplicable} ∧
      collapse '' {Ans.inapplicable} = collapse '' {Ans.no, Ans.inapplicable} ∧
      ({Ans.no} : Set Ans) ≠ {Ans.inapplicable} := by
  refine ⟨by simp [collapse], by simp [collapse, Set.image_insert_eq], fun h => ?_⟩
  have : Ans.no ∈ ({Ans.inapplicable} : Set Ans) := h ▸ rfl
  exact absurd this (by simp)

theorem positive_neutral_agree (val : C → Bool) (w : DualCase C) {c : C} (hd : w.desig = some c)
    (he : w.ex c = true) :
    positiveRead val w = some (val c) ∧ neutralRead val w = (if val c = true then .yes else .no) := by
  refine ⟨by simp [positiveRead, hd], ?_⟩
  simp [neutralRead, innerRef_of_exists w hd he]

theorem positive_answers_absent (val : C → Bool) (w : DualCase C) {c : C} (hd : w.desig = some c)
    (he : w.ex c = false) : positiveRead val w = some (val c) ∧ neutralRead val w = .inapplicable := by
  refine ⟨by simp [positiveRead, hd], ?_⟩
  simp [neutralRead, innerRef, Option.filter, hd, he]

end Dual

/-! ## Conformance to a plan -/

section Planned

/-- Two planned candidates for one site. -/
abbrev Cand := Fin 2

/-- Conformance of the designated candidate: it exists if it was called for. -/
def conforms (w : DualCase Cand) : Option Bool := w.desig.map fun c => !w.called c || w.ex c

end Planned

end Cascade.Reference.Kinds.Existence
