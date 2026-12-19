import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».Cascade

/-!
# Book I · Admission of a candidate and a composite (1March04 candidate)

STATUS: 1March04 integrated Book I candidate, proposed, not seated.

## Question (I03)

What does admitting a proposed candidate (possibly a composite whole) establish, and what does it
leave open: reference, case support, constituent completeness, and ordered relations between
candidates?

## Account

Stipulated premises (parameters of the model; their warrant lies outside this module):

* **Raw data and proposals.** A raw datum `d : D` may yield a proposal through
  `propose : D → Option Raw`; a proposal `r : Raw` is validated by `validate : Raw → Option Cand`
  (a validated construction). `Admitted validate c` holds when some proposal is admitted as `c`.
* **Case support** `Support : σ → Cand → Prop` is a separate predicate on accounts.
* **Intended reading** `intended : Raw → Cand` names what each proposal was meant to denote.
* **Constituent relation** `partOf : Cand → Cand → Prop`, read `partOf a w` as "`a` is a
  constituent of `w`". No acyclicity, disjointness, transitivity or completeness is assumed.
* **Ordered steps** `step : Cand → Cand → Prop`, an independent relation between candidates.

Derived results:

* A rejected proposal yields no candidate (`rejected_no_candidate`), and a datum without a proposal
  yields none (`fromDatum_none`).
* Admission does not imply support (`admitted_unsupported`).
* Admission can be total yet unfaithful (`total_not_faithful`); a misregistration of two proposals
  with different intended candidates refutes faithfulness (`misregistered_not_faithful`). So
  admission does not certify reference.
* Being a unit at the grain is admission, and does not depend on the constituent relation
  (`unitAtGrain_parthood_irrelevant`); a cyclic constituent relation leaves every candidate a unit
  (`cyclic_parthood_units`).
* Parthood supplies no ordered-step witness (`parthood_no_step`, `step_not_determined_by_parthood`);
  one constituent may lie in two wholes (`overlap_example`).
* What a candidate comprises and how it steps to another candidate are independent: all four
  combinations occur on a two-element candidate type (`comprises_step_independent`).
* A property checked on the admitted constituents of a whole does not extend to all its
  constituents when the constitution is incomplete (`incomplete_check_fails`), and does extend when
  the constitution is complete (`complete_check_extends`).

Elsewhere Book I results are parametric in `Cand` and do not use `partOf`; the cyclic model below
records that nothing in admission or support needs acyclicity. It claims nothing about results
that do use `partOf`.

No axiom, sorry or placeholder is used.
-/

namespace CascadeGen9.BookI.Admission

open Cascade.QuestionStatus

universe u v w x

/-! ## §1 Data, proposals, admission and support -/

section Basic

variable {D : Type x} {Raw : Type u} {Cand : Type v} {σ : Type w}

/-- `c` is an admitted candidate: some proposal validates to `c`. -/
def Admitted (validate : Raw → Option Cand) (c : Cand) : Prop := ∃ r, validate r = some c

/-- A proposal is rejected when validation returns nothing. -/
def Rejected (validate : Raw → Option Cand) (r : Raw) : Prop := validate r = none

/-- From a raw datum through its proposal (if any) to an admitted candidate (if any). -/
def fromDatum (propose : D → Option Raw) (validate : Raw → Option Cand) (d : D) : Option Cand :=
  (propose d).bind validate

/-- A rejected proposal yields no candidate. -/
theorem rejected_no_candidate {validate : Raw → Option Cand} {r : Raw} (h : Rejected validate r) :
    ∀ c, validate r ≠ some c := by
  intro c hc; rw [h] at hc; cases hc

/-- A datum that yields no proposal yields no candidate. -/
theorem fromDatum_none {propose : D → Option Raw} {validate : Raw → Option Cand} {d : D}
    (h : propose d = none) : fromDatum propose validate d = none := by
  simp [fromDatum, h]

/-- Whatever a datum yields is admitted. -/
theorem fromDatum_admitted {propose : D → Option Raw} {validate : Raw → Option Cand} {d : D}
    {c : Cand} (h : fromDatum propose validate d = some c) : Admitted validate c := by
  unfold fromDatum at h
  cases hp : propose d with
  | none => rw [hp] at h; cases h
  | some r => rw [hp] at h; exact ⟨r, h⟩

/-- Admission is faithful to an intended reading when each admitted proposal denotes its intended
candidate. -/
def Faithful (validate : Raw → Option Cand) (intended : Raw → Cand) : Prop :=
  ∀ r c, validate r = some c → c = intended r

/-- A misregistration refutes faithfulness: two proposals admitted as one candidate although their
intended candidates differ. -/
theorem misregistered_not_faithful {validate : Raw → Option Cand} {intended : Raw → Cand}
    {r₁ r₂ : Raw} {c : Cand} (h₁ : validate r₁ = some c) (h₂ : validate r₂ = some c)
    (hne : intended r₁ ≠ intended r₂) : ¬ Faithful validate intended :=
  fun hf => hne ((hf r₁ c h₁).symm.trans (hf r₂ c h₂))

end Basic

/-- **Countermodel: admitted but unsupported.** The one candidate is admitted and is excluded by
the support query on the one-account family. -/
theorem admitted_unsupported :
    Admitted (fun _ : Unit => some ()) () ∧
      Excluded (fun _ : Unit => True) (fun s => (fun (_ : Unit) (_ : Unit) => False) s ()) :=
  ⟨⟨(), rfl⟩, ⟨⟨(), trivial⟩, fun _ _ h => h⟩⟩

/-- **Countermodel: total but unfaithful admission.** Every proposal is admitted, both to the same
candidate, while the intended reading distinguishes them. -/
theorem total_not_faithful :
    (∀ r : Bool, ∃ c, (fun _ : Bool => some false) r = some c) ∧
      ¬ Faithful (fun _ : Bool => some false) id :=
  ⟨fun _ => ⟨false, rfl⟩,
    misregistered_not_faithful (r₁ := true) (r₂ := false) rfl rfl (by decide)⟩

/-! ## §2 Composites, units and parthood -/

section Composite

variable {Raw : Type u} {Cand : Type v}

/-- A candidate is a unit at the grain when it is admitted. The constituent relation is an
argument only to make explicit that it plays no part. -/
def UnitAtGrain (validate : Raw → Option Cand) (_partOf : Cand → Cand → Prop) (c : Cand) : Prop :=
  Admitted validate c

/-- **Unit status does not depend on the constituent relation.** -/
theorem unitAtGrain_parthood_irrelevant (validate : Raw → Option Cand) (p p' : Cand → Cand → Prop)
    (c : Cand) : UnitAtGrain validate p c ↔ UnitAtGrain validate p' c := Iff.rfl

/-- The constituents of `w` that the register records as admitted. -/
def RegisteredConstituents (validate : Raw → Option Cand) (partOf : Cand → Cand → Prop) (w : Cand) :
    Set Cand := {a | partOf a w ∧ Admitted validate a}

/-- The constitution of `w` is incomplete: some true constituent is not admitted. -/
def IncompleteConstitution (validate : Raw → Option Cand) (partOf : Cand → Cand → Prop) (w : Cand) :
    Prop := ∃ a, partOf a w ∧ ¬ Admitted validate a

/-- A check on the registered constituents extends to all constituents when the constitution is
complete. -/
theorem complete_check_extends {validate : Raw → Option Cand} {partOf : Cand → Cand → Prop}
    {w : Cand} {P : Cand → Prop} (hc : ¬ IncompleteConstitution validate partOf w)
    (h : ∀ a ∈ RegisteredConstituents validate partOf w, P a) : ∀ a, partOf a w → P a := by
  intro a ha
  refine h a ⟨ha, ?_⟩
  by_contra hn
  exact hc ⟨a, ha, hn⟩

end Composite

/-- Three candidates for the countermodels. -/
inductive Three
  | w | a | b
  deriving DecidableEq

open Three

/-- **Countermodel: parthood supplies no step.** `a` and `b` are constituents of `w`, all three are
admitted, and the step relation (here empty) relates neither `a` and `b` nor `a` and `w`. -/
theorem parthood_no_step :
    let partOf : Three → Three → Prop := fun x y => y = w ∧ x ≠ w
    let step : Three → Three → Prop := fun _ _ => False
    partOf a w ∧ partOf b w ∧
      (∀ c, Admitted (fun r : Three => some r) c) ∧
      ¬ step a b ∧ ¬ step b a ∧ ¬ step a w ∧ ¬ step w a := by
  intro partOf step
  exact ⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩, fun c => ⟨c, rfl⟩, id, id, id, id⟩

/-- **Step is not a function of parthood and admission.** On the same constituent relation and the
same admission, one step relation relates `a` to `b` and another does not; both are compatible
with the data, so the data supply no step. -/
theorem step_not_determined_by_parthood :
    let partOf : Three → Three → Prop := fun x y => y = w ∧ x ≠ w
    let step₁ : Three → Three → Prop := fun _ _ => True
    let step₂ : Three → Three → Prop := fun _ _ => False
    partOf a w ∧ partOf b w ∧ (∀ c, Admitted (fun r : Three => some r) c) ∧
      step₁ a b ∧ ¬ step₂ a b := by
  intro partOf step₁ step₂
  exact ⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩, fun c => ⟨c, rfl⟩, trivial, id⟩

/-- **Overlap.** One admitted constituent `w` lies in the two distinct admitted wholes `a`, `b`. -/
theorem overlap_example :
    let partOf : Three → Three → Prop := fun x y => x = w ∧ y ≠ w
    partOf w a ∧ partOf w b ∧ a ≠ b ∧ ∀ c, Admitted (fun r : Three => some r) c := by
  intro partOf
  exact ⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩, by decide, fun c => ⟨c, rfl⟩⟩

/-- **Cyclic parthood.** Each of two distinct candidates is a constituent of the other, and every
candidate is still a unit at the grain, with support untouched. -/
theorem cyclic_parthood_units :
    let partOf : Bool → Bool → Prop := fun x y => x ≠ y
    let Support : Unit → Bool → Prop := fun _ c => c = true
    partOf true false ∧ partOf false true ∧ true ≠ false ∧
      (∀ c, UnitAtGrain (fun r : Bool => some r) partOf c) ∧
      (∀ c, UnitAtGrain (fun r : Bool => some r) partOf c ↔
        UnitAtGrain (fun r : Bool => some r) (fun _ _ => False) c) ∧
      Entailed (fun _ : Unit => True) (fun s => Support s true) := by
  intro partOf Support
  exact ⟨by decide, by decide, by decide, fun c => ⟨c, rfl⟩, fun _ => Iff.rfl,
    ⟨⟨(), trivial⟩, fun _ _ => rfl⟩⟩

/-- **What a candidate comprises and how it steps are independent.** On the two-element candidate
type, every combination of "`true` has the constituent `false`" and "`true` steps to `false`" is
realized, with both candidates admitted. -/
theorem comprises_step_independent (p q : Prop) :
    ∃ partOf step : Bool → Bool → Prop,
      (partOf false true ↔ p) ∧ (step true false ↔ q) ∧
        ∀ c, Admitted (fun r : Bool => some r) c :=
  ⟨fun _ _ => p, fun _ _ => q, Iff.rfl, Iff.rfl, fun c => ⟨c, rfl⟩⟩

/-- The four combinations, stated separately. -/
theorem comprises_step_four :
    (∃ partOf step : Bool → Bool → Prop, partOf false true ∧ step true false) ∧
    (∃ partOf step : Bool → Bool → Prop, partOf false true ∧ ¬ step true false) ∧
    (∃ partOf step : Bool → Bool → Prop, ¬ partOf false true ∧ step true false) ∧
    (∃ partOf step : Bool → Bool → Prop, ¬ partOf false true ∧ ¬ step true false) :=
  ⟨⟨fun _ _ => True, fun _ _ => True, trivial, trivial⟩,
    ⟨fun _ _ => True, fun _ _ => False, trivial, id⟩,
    ⟨fun _ _ => False, fun _ _ => True, id, trivial⟩,
    ⟨fun _ _ => False, fun _ _ => False, id, id⟩⟩

/-- **Countermodel: incomplete constitution.** `a` and `b` are constituents of `w`; only `w` and
`a` are admitted. The property "is not `b`" holds of every registered constituent of `w` and fails
of a constituent. -/
theorem incomplete_check_fails :
    let validate : Three → Option Three := fun r => if r = b then none else some r
    let partOf : Three → Three → Prop := fun x y => y = w ∧ x ≠ w
    let P : Three → Prop := fun x => x ≠ b
    IncompleteConstitution validate partOf w ∧
      (∀ x ∈ RegisteredConstituents validate partOf w, P x) ∧
      ¬ ∀ x, partOf x w → P x := by
  intro validate partOf P
  have hb : ¬ Admitted validate b := by
    rintro ⟨r, hr⟩
    by_cases h : r = b
    · simp [validate, h] at hr
    · simp [validate, h] at hr
  refine ⟨⟨b, ⟨rfl, by decide⟩, hb⟩, ?_, ?_⟩
  · rintro x ⟨_, hx⟩ hxb
    exact hb (hxb ▸ hx)
  · intro h
    exact h b ⟨rfl, by decide⟩ rfl

end CascadeGen9.BookI.Admission
