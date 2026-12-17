import Cascade.Answer.Field
import Cascade.Family
import Cascade.Verdict
import Cascade.Reference
import Mathlib.Data.Set.Insert
import Mathlib.Data.Fintype.Basic

/-!
# Existence, designation and the four fields

**B3-A07 research module on locked N-r2.**  Nothing here is adopted.

Will: *existence is a Boolean fact of the world, given a four-valued/free-logic format because an attribution
has intended and observable interpretations*.  This module derives what N-r2 already settles and where a
further construction does work.

1. **The four fields of a Boolean question are the four subsets of `Bool`** (`bool_field_cases`).  They are a
   property of the admitted family, not four values of existence: in each case existence is Boolean.
2. **The description-based existence question is a denotation question.**  Under N-r2's law that denotation
   implies existence, "does what `d` denotes exist?" never answers *no* (`refExists_ne_no`), and its answer is
   determined by denotation alone (`refExists_eq_denotes`).  The native formula language has the same feature:
   in every admissible world a declared description that denotes, denotes an existing bearer
   (`native_ref_exists`).  A planned item established to be absent therefore cannot be a *no* to a
   description-based question; there it is *inapplicable*, indistinguishable from failed designation.
3. **Designation as a dual-domain semantics.**  A designation can concern an absent candidate; its attributes
   remain meaningful (`DualCase`).  The construction is a *hybrid*: positive over the outer domain, with a gap
   when nothing is designated.  Its *inner-domain restriction* (`innerRef`) forgets which absent candidate was
   designated (`inner_forgets_absent_designation`); for one native input, `Response.native_ref_is_inner` proves
   that N-r2's admissible references are exactly such inner restrictions.  N-r2 already has non-existent bearer
   tokens; what it lacks is designation of them.
   The neutral (presuppositional) reading, the negative free reading and the positive free reading of one
   atomic predication are three different maps; the negative reading is the neutral reading followed by a
   collapse of *inapplicable* into *no* (`negative_eq_collapse_neutral`), and that collapse identifies
   distinguishable fields (`collapse_loses_fields`).
4. **A planned absent item is a coherent discrepancy, given a supplied designation.**  With designation,
   existence and what was called for kept as separate attributions, and the plan entry designating candidate
   `0`, the family is nonempty and conformance is determined *no* (`planned_absent_discrepancy`), while the
   inner-domain projection only says *inapplicable* (`planned_absent_inner_inapplicable`).  With the designation
   left open, conformance is open while absence stays determined (`Critic.planned_open_designation`).

The positive free semantics is not a new logic invented here: it is the dual-domain semantics of positive free
logic (Leblanc–Thomason; Lambert), where singular terms may denote members of an outer domain of non-existent
objects.  What the research adds is the identification of N-r2's reference with its inner restriction and the
precise information lost.
-/

set_option autoImplicit false

namespace CascadeResearch.A07

open Cascade Cascade.Answer Cascade.Family

/-! ## The four fields of a Boolean question -/

section Four
variable {M : Type}

/-- **The four fields.**  The field of a Boolean question is one of `∅`, `{true}`, `{false}`, `{true, false}`. -/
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

/-- In every case the existence attribution has exactly one Boolean value: the four-way structure belongs to
the family, not to the case. -/
theorem field_singleton_case (m : M) (q : M → Bool) : Field {m} q = {q m} := Set.image_singleton

end Four

/-! ## The description-based existence question -/

section Description
variable {C : Type}

/-- One case of a description's reference: what it denotes (if anything) and what exists. -/
structure RefCase (C : Type) where
  ref : Option C
  ex : C → Bool

/-- N-r2's law: denotation implies existence. -/
def RefCase.Lawful (w : RefCase C) : Prop := ∀ c, w.ref = some c → w.ex c = true

/-- The polar question "does what the description denotes exist?" with presupposition "it denotes". -/
def refExists (w : RefCase C) : Ans :=
  match w.ref with
  | none => .inapplicable
  | some c => if w.ex c = true then .yes else .no

/-- **Never *no*.**  Under denotation-implies-existence the description-based existence question cannot answer
*no*. -/
theorem refExists_ne_no {w : RefCase C} (hw : w.Lawful) : refExists w ≠ .no := by
  unfold refExists
  cases h : w.ref with
  | none => simp
  | some c => simp [hw c h]

/-- **It is a denotation question.**  On lawful cases the answer is *yes* exactly when the description denotes. -/
theorem refExists_eq_denotes {w : RefCase C} (hw : w.Lawful) :
    refExists w = if w.ref.isSome then .yes else .inapplicable := by
  unfold refExists
  cases h : w.ref with
  | none => rfl
  | some c => simp [hw c h]

/-- **The native counterpart.**  In every N-r2 admissible world, a declared description that denotes, denotes
an existing bearer. -/
theorem native_ref_exists (A : Reference.Atoms) (I : Reference.InputA) (W : World)
    (h : Reference.AdmissibleA A I W) {d b : Nat} (hd : d < I.nDesc) (hr : W.ref d = some b) :
    Reference.fsemA A I.nDesc W I.laws [] (.exists_ b) := by
  simp only [Reference.fsemA]; exact h.exist d b hd hr

end Description

/-! ## Dual-domain designation -/

section Dual
variable {C : Type}

/-- **A dual-domain case** (positive free semantics).  A designation can concern any candidate, existing or not;
attributes are meaningful of every candidate; `ex` marks the inner domain. -/
structure DualCase (C : Type) where
  desig : Option C
  ex : C → Bool
  called : C → Bool

/-- **N-r2's reference is the inner-domain restriction of designation.** -/
def innerRef (w : DualCase C) : Option C := w.desig.bind fun c => if w.ex c = true then some c else none

/-- The inner restriction is a lawful reference case. -/
def toRefCase (w : DualCase C) : RefCase C := ⟨innerRef w, w.ex⟩

theorem toRefCase_lawful (w : DualCase C) : (toRefCase w).Lawful := by
  intro c h
  unfold toRefCase innerRef at h
  cases hd : w.desig with
  | none => simp [hd] at h
  | some c' =>
    simp only [hd, Option.bind_some] at h
    by_cases he : w.ex c' = true
    · simp only [he, ite_true, Option.some.injEq] at h; subst h; exact he
    · simp [he] at h

/-- Designation agrees with reference on existing candidates. -/
theorem innerRef_of_exists (w : DualCase C) {c : C} (hd : w.desig = some c) (he : w.ex c = true) :
    innerRef w = some c := by
  simp [innerRef, hd, he]

/-- **The inner restriction forgets absent designation**: designating an absent candidate and designating
nothing have the same reference, and so do designations of two different absent candidates. -/
theorem inner_forgets_absent_designation (w : DualCase C) {c c' : C} (hc : w.ex c = false)
    (hc' : w.ex c' = false) :
    innerRef { w with desig := some c } = innerRef { w with desig := none } ∧
      innerRef { w with desig := some c } = innerRef { w with desig := some c' } := by
  simp [innerRef, hc, hc']

/-- Three readings of an atomic predication `P(d)` with attribute `val`. -/
def neutralRead (val : C → Bool) (w : DualCase C) : Ans :=
  match innerRef w with
  | none => .inapplicable
  | some c => if val c = true then .yes else .no

/-- Negative free logic: a predication of a non-denoting term is false. -/
def negativeRead (val : C → Bool) (w : DualCase C) : Bool :=
  match innerRef w with
  | none => false
  | some c => val c

/-- Positive free logic (dual domain): the predication is evaluated at the designated candidate, existing or
not; only failure to designate is a gap. -/
def positiveRead (val : C → Bool) (w : DualCase C) : Option Bool := w.desig.map val

/-- Collapse *inapplicable* into *no*. -/
def collapse : Ans → Bool
  | .yes => true
  | _ => false

/-- **The negative reading is the neutral reading followed by collapse.** -/
theorem negative_eq_collapse_neutral (val : C → Bool) (w : DualCase C) :
    negativeRead val w = collapse (neutralRead val w) := by
  unfold negativeRead neutralRead
  cases innerRef w with
  | none => rfl
  | some c => cases h : val c <;> simp [h, collapse]

/-- **The collapse loses fields.**  Determined *no*, determined *inapplicable* and their union are three
distinct neutral fields with the same collapsed field. -/
theorem collapse_loses_fields :
    collapse '' {Ans.no} = collapse '' {Ans.inapplicable} ∧
      collapse '' {Ans.inapplicable} = collapse '' {Ans.no, Ans.inapplicable} ∧
      ({Ans.no} : Set Ans) ≠ {Ans.inapplicable} := by
  refine ⟨by simp [collapse], by simp [collapse, Set.image_insert_eq], fun h => ?_⟩
  have : Ans.no ∈ ({Ans.inapplicable} : Set Ans) := h ▸ rfl
  exact absurd this (by simp)

/-- **Positive and neutral readings agree where the designated candidate exists**, and the positive reading
still answers where it does not. -/
theorem positive_neutral_agree (val : C → Bool) (w : DualCase C) {c : C} (hd : w.desig = some c)
    (he : w.ex c = true) :
    positiveRead val w = some (val c) ∧ neutralRead val w = (if val c = true then .yes else .no) := by
  refine ⟨by simp [positiveRead, hd], ?_⟩
  simp [neutralRead, innerRef_of_exists w hd he]

theorem positive_answers_absent (val : C → Bool) (w : DualCase C) {c : C} (hd : w.desig = some c)
    (he : w.ex c = false) : positiveRead val w = some (val c) ∧ neutralRead val w = .inapplicable := by
  refine ⟨by simp [positiveRead, hd], ?_⟩
  simp [neutralRead, innerRef, hd, he]

end Dual

/-! ## A planned item established to be absent -/

section Planned

/-- Two planned candidates for one site. -/
abbrev Cand := Fin 2

/-- The admitted cases: the plan entry designates candidate `0`, `0` was called for, and an observation that
there is no valve at the site establishes that `0` does not exist. -/
def plannedFamily : Set (DualCase Cand) :=
  {w | w.desig = some 0 ∧ w.called 0 = true ∧ w.ex 0 = false}

/-- Conformance of the designated candidate: it exists if it was called for. -/
def conforms (w : DualCase Cand) : Option Bool := w.desig.map fun c => !w.called c || w.ex c

/-- **A coherent discrepancy.**  The family is nonempty; conformance is determined *no*; actual existence is
determined *no*; what was called for is determined *yes*. -/
theorem planned_absent_discrepancy :
    plannedFamily.Nonempty ∧ Field plannedFamily conforms = {some false} ∧
      Field plannedFamily (fun w => w.ex 0) = {false} ∧ Field plannedFamily (fun w => w.called 0) = {true} := by
  have hne : plannedFamily.Nonempty := ⟨⟨some 0, fun _ => false, fun _ => true⟩, rfl, rfl, rfl⟩
  refine ⟨hne, ?_, ?_, ?_⟩ <;>
  · ext a
    constructor
    · rintro ⟨w, ⟨hd, hc, he⟩, rfl⟩
      simp [conforms, hd, hc, he]
    · intro ha
      obtain ⟨w, hw⟩ := hne
      refine ⟨w, hw, ?_⟩
      obtain ⟨hd, hc, he⟩ := hw
      simp only [Set.mem_singleton_iff] at ha
      subst ha
      simp [conforms, hd, hc, he]

/-- **Through the inner restriction the same discrepancy is only *inapplicable*.**  The description-based
question about the planned item never reaches its absence. -/
theorem planned_absent_inner_inapplicable (val : Cand → Bool) :
    Field plannedFamily (neutralRead val) = {.inapplicable} := by
  ext a
  constructor
  · rintro ⟨w, ⟨hd, -, he⟩, rfl⟩
    simp [neutralRead, innerRef, hd, he]
  · intro ha
    simp only [Set.mem_singleton_iff] at ha
    subst ha
    exact ⟨⟨some 0, fun _ => false, fun _ => true⟩, ⟨rfl, rfl, rfl⟩, by simp [neutralRead, innerRef]⟩

end Planned

end CascadeResearch.A07
