import Mathlib

/-!
# A moisture ledger: when a report is needed, and when learning changes the grounds

Discrete moisture index with initial value `x ∈ {0,1,2}`; values `≤ 1` are acceptable.
Report `r` establishes `x ≤ 1`.  An unobserved exposure `e ∈ {0,1}` adds a pulse of `2e`
at date 1; the value returns to `x` at date 2 (a supplied law); a drying cycle subtracts
`d` (floored at `0`) at date 3; a known one-unit gain follows at date 4.

`yesOn withR D t` decides whether *acceptable at date t* holds in every compatible history,
with or without the report and with the drying amount known to lie in `D`.  Everything
below is computed by `decide` on these finite families.
-/

namespace Research.B045.MoistureLedger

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

/-- Is "acceptable at date `t`" warranted, given the reports retained and `d ∈ D`? -/
def yesOn (withR : Bool) (D : List ℕ) (t : ℕ) : Bool :=
  (initials withR).all fun x => [0, 1].all fun e => D.all fun d => decide (course x e d t ≤ 1)

/-- Warranted dates among `0..4`. -/
def W (withR : Bool) (D : List ℕ) : List ℕ := (List.range 5).filter (yesOn withR D)

/-- Dates on which the report is indispensable for yes: `W(K) ∖ W(K ∖ {r})`. -/
def needR (D : List ℕ) : List ℕ := (W true D).filter fun t => !(yesOn false D t)

/-! ## d = 1 -/

theorem W_with_r_d1 : W true [1] = [0, 2, 3, 4] := by decide
theorem W_without_r_d1 : W false [1] = [3] := by decide
/-- The need for the first report disappears at date 3 and returns at date 4. -/
theorem needR_d1 : needR [1] = [0, 2, 4] := by decide

/-- An exact inspection at date 2 cannot distinguish the exposure histories. -/
theorem date2_blind_to_exposure (x d : ℕ) : course x 0 d 2 = course x 1 d 2 := rfl

/-- Under the report, one bit about exposure settles whether the material stayed acceptable
through date 2. -/
theorem through2_iff_unexposed (x : ℕ) (hx : x ≤ 1) (e : ℕ) (he : e ≤ 1) (d : ℕ) :
    (∀ t ≤ 2, course x e d t ≤ 1) ↔ e = 0 := by
  constructor
  · intro h
    have := h 1 (by norm_num)
    simp [course] at this
    omega
  · rintro rfl t ht
    interval_cases t <;> simp [course] <;> omega

/-! ## d ∈ {0,1,2}: learning what happened -/

theorem date4_open : yesOn true [0, 1, 2] 4 = false := by decide
/-- Learning that the dryer ran (`d ≥ 1`) restores yes at date 4, still resting on `r`. -/
theorem date4_ran : yesOn true [1, 2] 4 = true ∧ yesOn false [1, 2] 4 = false := by decide
/-- Learning further that `d = 2` lets yes survive withdrawal of `r`. -/
theorem date4_d2 : yesOn true [2] 4 = true ∧ yesOn false [2] 4 = true := by decide

/-- Under `r`, the courses with `d = 1` and `d = 2` are identical: learning `d = 2` removes no
possible moisture history compatible with the retained record. -/
theorem courses_agree_under_r (x : ℕ) (hx : x ≤ 1) (e : ℕ) : course x e 1 = course x e 2 := by
  funext t
  rcases t with _ | _ | _ | _ | _ | t <;> simp [course] <;> omega

/-- Learning `d ≥ 1` *conscripts* `r` at date 4: before, there was no yes and `r` was not
needed; after, yes holds and rests on `r`.  (Learning only retires grounds for verdicts
already reached: `WarrantedDates.needed_after_learning`.) -/
theorem conscription_d_ge_1 : 4 ∉ needR [0, 1, 2] ∧ 4 ∈ needR [1, 2] := by decide

/-- Learning `d = 2` *retires* `r` at date 4 without changing any course under `r`. -/
theorem retirement_d2 : 4 ∈ needR [1, 2] ∧ 4 ∉ needR [2] := by decide

/-- Without `r`, they differ: the learning acts only on the withdrawn family. -/
theorem courses_differ_without_r : course 2 0 1 4 ≠ course 2 0 2 4 := by decide

/-! ## Alternative supports

A second, abstract ledger: `x ∈ {0,1,2,3}`, question `x ≠ 2`, reports `r₁ : x ≤ 1` and
`r₂ : x ∈ {0,3}`.  Each report is dispensable on its own, yet withdrawing both loses the
verdict.  Single-withdrawal dispensability does not license forgetting. -/

def compat (k₁ k₂ : Bool) : List ℕ :=
  (List.range 4).filter fun x => (!k₁ || decide (x ≤ 1)) && (!k₂ || decide (x = 0 ∨ x = 3))

def yesNe2 (k₁ k₂ : Bool) : Bool := (compat k₁ k₂).all fun x => decide (x ≠ 2)

theorem alternative_supports :
    yesNe2 true true = true ∧ yesNe2 false true = true ∧ yesNe2 true false = true ∧
      yesNe2 false false = false := by decide

end Research.B045.MoistureLedger
