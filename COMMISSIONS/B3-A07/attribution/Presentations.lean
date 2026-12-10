import Cascade.Answer.Field
import Cascade.Family
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Function.Basic

/-!
# Candidates with different organizations: a dependent carrier, partial meaning and supply

**B3-A07 research module on locked N-r2.**  Nothing here is adopted.

The preparation (PA-B01) proposed the schematic carrier `Σ r, Σ o : Org(r), Case(o)`: a candidate can carry one
of several possible organizations, each with its own coordinates.  This module makes the carrier precise and
studies the questions it supports.

1. **Absent coordinates are not null values.**  A dependent case is encoded into a product with an optional
   value at every coordinate of a global universe (`nullEncode`).  The encoding is injective
   (`nullEncode_injective`), and its image is exactly the product cases obeying the *domain law*: a coordinate
   carries a value exactly when the organization has it (`mem_range_nullEncode_iff`).  So the null-valued
   product represents the dependent carrier only together with a supplied law, and a "present coordinate with
   a null value" is not a case of any organization (`present_null_not_case`): *value unknown* is a property of
   a family, never of a case.
2. **Partial meaning.**  An interpreted question assigns, per organization, either no interpretation or a
   presuppositional meaning (`IQ`).  Its answers have three statuses beside the empty family:
   *uninterpreted*, *inapplicable*, a value.  *Uninterpreted* is a property of the question at an
   organization, so evidence about configurations cannot remove it while that organization stays possible
   (`uninterpreted_survives_evidence`); only organization-level evidence or supply can.
3. **Supplying meaning and accepting a report are different operations and do not commute**
   (`supply_accept_noncommute`).  A report accepted while its meaning for one organization is missing keeps
   that organization's cases under the conditional policy; supplying the meaning first removes them.  The
   exact condition for commutation is that the newly supplied meaning would agree with the report's
   policy on every admitted case of that organization (`supply_accept_commute_iff`).
4. **Four ways of having no ordinary answer are realized distinctly** on one valve/plate presentation
   (`four_absences`): missing meaning, failed presupposition, an empty family and open evidence.
-/

set_option autoImplicit false

namespace CascadeResearch.A07

open Cascade.Answer Cascade.Family

/-! ## The dependent carrier -/

/-- **A presentation of candidates with possible organizations.** Each organization belongs to a candidate and
has its own coordinates and value types. -/
structure Pres where
  R : Type
  O : Type
  cand : O → R
  Coord : O → Type
  Val : (o : O) → Coord o → Type

namespace Pres
variable (P : Pres)

/-- A configuration of an organization: a value for each of its coordinates. -/
def Cfg (o : P.O) : Type := (c : P.Coord o) → P.Val o c

/-- A case: an organization and one of its configurations (the candidate is `P.cand o`). -/
def Case : Type := Σ o : P.O, P.Cfg o

end Pres

/-! ## Absent coordinates are not null values -/

section Null

/-- A presentation whose coordinates are drawn from one universe `C` with one value type `V`. -/
structure UPres (C V : Type) where
  O : Type
  dom : O → Set C

variable {C V : Type} (U : UPres C V)

/-- A uniform case: an organization and values at its coordinates. -/
def UPres.Case : Type := Σ o : U.O, U.dom o → V

open Classical in
/-- **The null encoding**: a value at present coordinates, `none` at absent ones. -/
noncomputable def nullEncode (x : U.Case) : U.O × (C → Option V) :=
  (x.1, fun c => if h : c ∈ U.dom x.1 then some (x.2 ⟨c, h⟩) else none)

/-- The encoding is faithful to cases. -/
theorem nullEncode_injective : Function.Injective (nullEncode U) := by
  rintro ⟨o, f⟩ ⟨o', f'⟩ h
  simp only [nullEncode, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have hf : f = f' := by
    funext ⟨c, hc⟩
    have := congrFun h2 c
    simpa [hc] using this
  rw [hf]

/-- The **domain law** on product cases: a coordinate carries a value exactly when the organization has it. -/
def DomainLaw (p : U.O × (C → Option V)) : Prop := ∀ c, (p.2 c).isSome = true ↔ c ∈ U.dom p.1

/-- **The image of the null encoding is exactly the domain law.** -/
theorem mem_range_nullEncode_iff (p : U.O × (C → Option V)) :
    p ∈ Set.range (nullEncode U) ↔ DomainLaw U p := by
  classical
  constructor
  · rintro ⟨⟨o, f⟩, rfl⟩ c
    by_cases hc : c ∈ U.dom o <;> simp [nullEncode, hc]
  · intro h
    obtain ⟨o, g⟩ := p
    refine ⟨⟨o, fun c => (g c.1).get ((h c.1).2 c.2)⟩, ?_⟩
    simp only [nullEncode, Prod.mk.injEq, true_and]
    funext c
    by_cases hc : c ∈ U.dom o
    · simp [hc]
    · have hn : g c = none := by
        cases hg : g c with
        | none => rfl
        | some v => exact absurd ((h c).1 (by simp [hg])) hc
      simp [hc, hn]

/-- **A present coordinate with a null value is not a case of any organization.** -/
theorem present_null_not_case (p : U.O × (C → Option V)) {c : C} (hc : c ∈ U.dom p.1) (hn : p.2 c = none) :
    p ∉ Set.range (nullEncode U) := by
  rw [mem_range_nullEncode_iff]
  intro h
  have := (h c).2 hc
  simp [hn] at this

end Null

/-! ## Interpreted questions with partial meaning -/

/-- The status of an answer in one case. -/
inductive Status (A : Type) where
  | uninterpreted
  | inapplicable
  | value (a : A)
  deriving DecidableEq

section Questions
variable {P : Pres} {A : Type}

/-- **An interpreted question.**  For each organization: no interpretation (`none`), or a presuppositional
meaning on its configurations (`some f`, with `f x = none` for failed presupposition). -/
structure IQ (P : Pres) (A : Type) where
  interp : (o : P.O) → Option (P.Cfg o → Option A)

/-- The answer of an interpreted question in one case. -/
def IQ.eval (q : IQ P A) (x : P.Case) : Status A :=
  match q.interp x.1 with
  | none => .uninterpreted
  | some f => match f x.2 with
    | none => .inapplicable
    | some a => .value a

theorem IQ.eval_uninterpreted_iff (q : IQ P A) (x : P.Case) :
    q.eval x = .uninterpreted ↔ q.interp x.1 = none := by
  unfold IQ.eval
  cases q.interp x.1 with
  | none => simp
  | some f => cases hf : f x.2 <;> simp [hf]

/-- *Uninterpreted* occurs in a field exactly when an admitted case has an organization without meaning. -/
theorem uninterpreted_mem_iff (Γ : Set P.Case) (q : IQ P A) :
    Status.uninterpreted ∈ Field Γ q.eval ↔ ∃ x ∈ Γ, q.interp x.1 = none :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, (q.eval_uninterpreted_iff x).1 e⟩,
    fun ⟨x, hx, e⟩ => ⟨x, hx, (q.eval_uninterpreted_iff x).2 e⟩⟩

/-- **Missing meaning is not open evidence.**  While an organization without meaning remains possible after any
evidence, *uninterpreted* remains in the field: no evidence about its configurations removes it. -/
theorem uninterpreted_survives_evidence (Γ : Set P.Case) (q : IQ P A) (e : P.Case → Prop) {o : P.O}
    (ho : q.interp o = none) (hpos : ∃ x ∈ restrict Γ e, x.1 = o) :
    Status.uninterpreted ∈ Field (restrict Γ e) q.eval := by
  obtain ⟨x, hx, rfl⟩ := hpos
  exact (uninterpreted_mem_iff _ q).2 ⟨x, hx, ho⟩

/-- **Supply** a meaning at one organization. -/
def IQ.supply [DecidableEq P.O] (q : IQ P A) (o : P.O) (f : P.Cfg o → Option A) : IQ P A :=
  ⟨fun o' => if h : o' = o then some (h ▸ f) else q.interp o'⟩

/-- **Accept** a report "the answer is `a`" under the conditional policy: it constrains only cases in which the
question has a meaning. -/
def acceptIf (Γ : Set P.Case) (q : IQ P A) (a : A) : Set P.Case :=
  restrict Γ fun x => q.eval x = .value a ∨ q.eval x = .uninterpreted

/-- Accept a report under the strict policy. -/
def acceptStrict (Γ : Set P.Case) (q : IQ P A) (a : A) : Set P.Case :=
  restrict Γ fun x => q.eval x = .value a

/-- **The exact commutation condition** for supplying a meaning and accepting a report under the conditional
policy. -/
theorem supply_accept_commute_iff [DecidableEq P.O] (Γ : Set P.Case) (q : IQ P A) (o : P.O)
    (f : P.Cfg o → Option A) (a : A) :
    acceptIf Γ (q.supply o f) a = acceptIf Γ q a ↔
      ∀ x ∈ Γ, ((q.supply o f).eval x = .value a ∨ (q.supply o f).eval x = .uninterpreted) ↔
        (q.eval x = .value a ∨ q.eval x = .uninterpreted) := by
  constructor
  · intro h x hx
    constructor
    · intro hs
      have : x ∈ acceptIf Γ (q.supply o f) a := ⟨hx, hs⟩
      rw [h] at this; exact this.2
    · intro hs
      have : x ∈ acceptIf Γ q a := ⟨hx, hs⟩
      rw [← h] at this; exact this.2
  · intro h
    ext x
    exact ⟨fun ⟨hx, hs⟩ => ⟨hx, (h x hx).1 hs⟩, fun ⟨hx, hs⟩ => ⟨hx, (h x hx).2 hs⟩⟩

end Questions

/-! ## A valve and a plate -/

section ValvePlate

/-- Two possible organizations of the candidate at one site. -/
inductive VP where
  | valve
  | plate
  deriving DecidableEq

/-- A valve has one Boolean position coordinate; a blank plate has none. -/
abbrev vpPres : Pres where
  R := Unit
  O := VP
  cand := fun _ => ()
  Coord := fun o => match o with
    | .valve => Unit
    | .plate => Empty
  Val := fun _ _ => Bool

instance : DecidableEq vpPres.O := inferInstanceAs (DecidableEq VP)

/-- A valve case with its position. -/
def valveCase (b : Bool) : vpPres.Case := ⟨VP.valve, fun _ => b⟩

/-- The plate case. -/
def plateCase : vpPres.Case := ⟨VP.plate, fun c => nomatch c⟩

/-- "Is it open?", meaningful of valves only. -/
def isOpen : IQ vpPres Bool := ⟨fun o => match o with
  | .valve => some fun f => some (f ())
  | .plate => none⟩

/-- The meaning supplied for plates: the question presupposes a position, which a plate lacks. -/
def plateMeaning : vpPres.Cfg VP.plate → Option Bool := fun _ => none

theorem eval_valve (b : Bool) : isOpen.eval (valveCase b) = .value b := rfl
theorem eval_plate : isOpen.eval plateCase = .uninterpreted := rfl
theorem eval_plate_supplied : (isOpen.supply VP.plate plateMeaning).eval plateCase = .inapplicable := rfl
theorem eval_valve_supplied (b : Bool) :
    (isOpen.supply VP.plate plateMeaning).eval (valveCase b) = .value b := rfl

/-- The three admitted cases. -/
def vpFamily : Set vpPres.Case := {valveCase true, valveCase false, plateCase}

/-- **Supplying meaning and accepting a report do not commute.**  Accept "it is open" conditionally while the
plate is uninterpreted, and the plate survives; supply the plate's meaning first, and it does not. -/
theorem supply_accept_noncommute :
    plateCase ∈ acceptIf vpFamily isOpen true ∧
      plateCase ∉ acceptIf vpFamily (isOpen.supply VP.plate plateMeaning) true := by
  refine ⟨⟨Or.inr (Or.inr rfl), Or.inr rfl⟩, fun h => ?_⟩
  rcases h.2 with h | h
  · exact absurd (eval_plate_supplied.symm.trans h) (by decide)
  · exact absurd (eval_plate_supplied.symm.trans h) (by decide)

theorem valve_ne_plate (b : Bool) : valveCase b ≠ plateCase := fun h => VP.noConfusion (congrArg Sigma.fst h)

/-- **Four absences of an ordinary answer, kept apart.**
(i) missing meaning: *uninterpreted* is possible; (ii) supplied presupposition failure: *inapplicable* is
determined on the plate; (iii) contradictory evidence: the family is empty; (iv) open evidence: both values
are possible. -/
theorem four_absences :
    Status.uninterpreted ∈ Field vpFamily isOpen.eval ∧
      Field {plateCase} (isOpen.supply VP.plate plateMeaning).eval = {.inapplicable} ∧
      acceptStrict (acceptStrict vpFamily isOpen true) isOpen false = ∅ ∧
      Field {valveCase true, valveCase false} isOpen.eval = {.value true, .value false} := by
  refine ⟨⟨plateCase, Or.inr (Or.inr rfl), rfl⟩, ?_, ?_, ?_⟩
  · show _ '' _ = _
    rw [Set.image_singleton]; rfl
  · ext x
    simp only [acceptStrict, restrict, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨-, h1⟩, h2⟩
    rw [h1] at h2
    exact absurd (Status.value.inj h2) (by decide)
  · show _ '' _ = _
    rw [Set.image_insert_eq, Set.image_singleton]; rfl

end ValvePlate

end CascadeResearch.A07
