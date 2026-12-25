import Mathlib

/-!
# A moisture ledger: when a report is needed, and when learning ends the need

Discrete moisture index with initial value `x ∈ {0,1,2}`; values `≤ 1` are acceptable.  Report `r` establishes `x ≤ 1`.
An unobserved exposure `e ∈ {0,1}` adds a pulse of `2e` at date 1; the value returns to `x` at date 2; a drying cycle
subtracts `d` (floored at `0`) at date 3; a one-unit gain follows at date 4.

`yesOn withR D t` decides whether *acceptable at date t* holds in every compatible history, with or without the report
and with the drying amount known to lie in `D`.

* With `d = 1` the report is needed at dates `0`, `2` and `4` and not at date `3` (`needR_d1`).
* Under the report the exposure decides whether the values stayed acceptable through date `2`
  (`through2_iff_unexposed`).
* With `d ∈ {1,2}` the yes at date `4` needs the report.  Learning `d = 2` ends that need (`retirement_d2`), although
  under the report the courses with `d = 1` and `d = 2` are the same (`courses_agree_under_r`); without it they differ
  (`courses_differ_without_r`).
-/

namespace Cascade.Inquiry.WarrantedDates.Examples.MoistureIndex

/-- The five successive values `x, x+2e, x, max(0,x−d), 1+max(0,x−d)`. -/
def course (x e d : ℕ) : ℕ → ℕ
  | 0 => x
  | 1 => x + 2 * e
  | 2 => x
  | 3 => x - d
  | 4 => 1 + (x - d)
  | _ => 0

/-- Initial values compatible with the retained reports. -/
def initials (withR : Bool) : List ℕ := if withR then [0, 1] else [0, 1, 2]

/-- Whether "acceptable at date `t`" is warranted, given the reports retained and `d ∈ D`. -/
def yesOn (withR : Bool) (D : List ℕ) (t : ℕ) : Bool :=
  (initials withR).all fun x => [0, 1].all fun e => D.all fun d => decide (course x e d t ≤ 1)

/-- Warranted dates among `0..4`. -/
def W (withR : Bool) (D : List ℕ) : List ℕ := (List.range 5).filter (yesOn withR D)

/-- Dates on which the report is indispensable for yes: `W(K) ∖ W(K ∖ {r})`. -/
def needR (D : List ℕ) : List ℕ := (W true D).filter fun t => !(yesOn false D t)

/-! ## d = 1 -/

theorem needR_d1 : needR [1] = [0, 2, 4] := by decide

theorem through2_iff_unexposed (x : ℕ) (hx : x ≤ 1) (e : ℕ) (he : e ≤ 1) (d : ℕ) :
    (∀ t ≤ 2, course x e d t ≤ 1) ↔ e = 0 := by
  constructor
  · intro h
    have := h 1 (by norm_num)
    simp [course] at this
    omega
  · rintro rfl t ht
    interval_cases t <;> simp [course] <;> omega

/-! ## d ∈ {1,2}: learning what happened -/

theorem courses_agree_under_r (x : ℕ) (hx : x ≤ 1) (e : ℕ) : course x e 1 = course x e 2 := by
  funext t
  rcases t with _ | _ | _ | _ | _ | t <;> simp [course] <;> omega

theorem retirement_d2 : 4 ∈ needR [1, 2] ∧ 4 ∉ needR [2] := by decide

theorem courses_differ_without_r : course 2 0 1 4 ≠ course 2 0 2 4 := by decide

end Cascade.Inquiry.WarrantedDates.Examples.MoistureIndex
