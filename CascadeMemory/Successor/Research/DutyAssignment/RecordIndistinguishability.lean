import Research.DutyAssignment.WeakestRule

/-!
# Duty assignment V: what a record cannot distinguish (B056, item 5)

General form: `Duty.rule_judges_alike` and `Duty.isRule_iff` (in `WeakestRule`).

Witness.  A history records whether a valid call is present and which call was carried (`own` or
`other`).  The record `record` keeps the first and forgets provenance.
* `carryOwn_not_rule` : the duty "carry this (own) call" is not a function of the record.
* `validPresent_rule` : the duty "a valid call is present" is.
* `accepted_carryOwn_empty` : judged on the record, with no existing duties, the weakest sufficient
  rule for "carry own call" accepts nothing.
* `carryOwn_rule_within_ownOnly` : under an existing duty that only own calls are carried, the
  record does decide it: indistinguishability is relative to `L`.
-/

set_option autoImplicit false

namespace Duty.Record

open Duty

/-- Provenance of the carried call. -/
inductive Prov | own | other
  deriving DecidableEq

/-- Histories: (a valid call is present, provenance of the carried call). -/
abbrev Hist := Bool × Prov

/-- The record forgets provenance. -/
def record : Hist → Bool := Prod.fst

/-- Duty: carry this component's own call. -/
def carryOwn : Set Hist := {h | h.1 = true ∧ h.2 = Prov.own}

/-- Duty: a valid call is present. -/
def validPresent : Set Hist := {h | h.1 = true}

theorem record_same : record (true, Prov.own) = record (true, Prov.other) := rfl

/-- Every record rule judges the own-call and other-call histories alike. -/
theorem judged_alike (A : Set Bool) :
    ((true, Prov.own) : Hist) ∈ record ⁻¹' A ↔ ((true, Prov.other) : Hist) ∈ record ⁻¹' A :=
  rule_judges_alike record_same A

/-- "Carry this call" is not a function of the record. -/
theorem carryOwn_not_rule : ¬ ∃ A : Set Bool, carryOwn = record ⁻¹' A := by
  rw [isRule_iff]
  intro h
  have := (h (true, Prov.own) (true, Prov.other) record_same).1 ⟨rfl, rfl⟩
  simp [carryOwn] at this

/-- "A valid call is present" is a function of the record. -/
theorem validPresent_rule : validPresent = record ⁻¹' {true} := rfl

/-- With no existing duties, the weakest sufficient record rule for "carry own call" is empty. -/
theorem accepted_carryOwn_empty : accepted Set.univ carryOwn record = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hv
  cases v
  · have := hv (false, Prov.own) trivial rfl; simp [carryOwn] at this
  · have := hv (true, Prov.other) trivial rfl; simp [carryOwn] at this

/-- Under the existing duty "only own calls are carried", the record decides "carry own call". -/
theorem carryOwn_rule_within_ownOnly :
    ∃ A : Set Bool, ∀ h ∈ {h : Hist | h.2 = Prov.own}, h ∈ carryOwn ↔ record h ∈ A := by
  refine ⟨{true}, ?_⟩
  rintro ⟨x, p⟩ (hp : p = Prov.own)
  subst hp
  simp [carryOwn, record]

end Duty.Record
