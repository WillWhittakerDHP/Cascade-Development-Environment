import Cascade.Answer.Field
import Organization.Incidence

/-!
# Gen9Coverage.Concerns — carrying a concern across an intervention: function continuity and bearer continuity

Recovered from the Gen 8 governance docket (item on values and attachment; the "Response Identity and
Consequence Transport" trajectory) and the consumer-capability baseline §5: a person's concern must be carried
across changes of the house, and the docket's discriminator is that *"keeping a room warm and retaining that
particular radiator need different continuity judgments"* when the radiator is replaced; under a split or merge
"conflict and incomparability can be correct outcomes".  The first recovery had the mathematical need (a
correspondence across split and merge) without this source.

A concern is read as a question on situations.  An intervention relates situations before to situations after
by a correspondence `ρ` (a relation: one before-situation may have several after-situations, as under a split).
The concern **after** the intervention is a question on after-situations, possibly without an answer there
(`none`: the description it reads no longer denotes).

* `carried` — the answers the concern can take after the intervention, from the before-family.
* `carried_determined_of_preserved` — **function continuity**: if every related pair gives the concern the same
  answer, a concern settled before is settled after, with the same answer.
* `Radiator.function_carried`, `Radiator.bearer_inapplicable` — the docket's discriminator: under replacement
  "the room is heated" is carried, and "that radiator is present" becomes inapplicable — not *no*.
* `Merge.two_answers` — under a merge that is a relation, the carried concern has two answers: the open outcome
  is the correct one.
* `carried_mono`, `carried_comp` — more possible before-situations or a longer chain of interventions never
  removes carried answers; carrying composes along composed correspondences.

What a person's concern is, and which correspondence an intervention induces, are supply.  Time is not used:
the before/after pair is the only temporal structure, so this is the one-step shadow of a Book III statement.
-/

namespace Gen9Coverage.Concerns
open Cascade.Answer

variable {S S' S'' A : Type}


/-- The answers a concern can take Organization.Incidence.exImg the intervention. -/
def carried (ρ : S → S' → Prop) (Γ : Set S) (c' : S' → Option A) : Set (Option A) := Field (Organization.Incidence.exImg ρ Γ) c'

theorem carried_mono (ρ : S → S' → Prop) {Γ Γ' : Set S} (h : Γ ⊆ Γ') (c' : S' → Option A) :
    carried ρ Γ c' ⊆ carried ρ Γ' c' :=
  Field.mono (show Organization.Incidence.exImg ρ Γ ⊆ Organization.Incidence.exImg ρ Γ' from fun _ ht => let ⟨s, hs, hr⟩ := ht; ⟨s, h hs, hr⟩) c'

/-- Carrying composes along composed correspondences. -/
theorem carried_comp (ρ : S → S' → Prop) (ρ' : S' → S'' → Prop) (Γ : Set S) (c'' : S'' → Option A) :
    carried (fun s u => ∃ t, ρ s t ∧ ρ' t u) Γ c'' = carried ρ' (Organization.Incidence.exImg ρ Γ) c'' := by
  unfold carried
  congr 1
  ext u
  constructor
  · rintro ⟨s, hs, t, hst, htu⟩; exact ⟨t, ⟨s, hs, hst⟩, htu⟩
  · rintro ⟨t, ⟨s, hs, hst⟩, htu⟩; exact ⟨s, hs, t, hst, htu⟩

/-- **Function continuity.**  If the correspondence preserves the concern's answer and every before-situation
has an Organization.Incidence.exImg-situation, a settled concern stays settled the same way. -/
theorem carried_determined_of_preserved {ρ : S → S' → Prop} {Γ : Set S} {c : S → A} {c' : S' → Option A}
    {a : A} (hpres : ∀ s t, s ∈ Γ → ρ s t → c' t = some (c s)) (htotal : ∀ s ∈ Γ, ∃ t, ρ s t)
    (hd : Field.Determined Γ c a) : Field.Determined (Organization.Incidence.exImg ρ Γ) c' (some a) := by
  obtain ⟨s, hs⟩ := hd.1
  obtain ⟨t, ht⟩ := htotal s hs
  refine ⟨⟨t, s, hs, ht⟩, ?_⟩
  rintro t' ⟨s', hs', hr⟩
  rw [hpres s' t' hs' hr, hd.2 s' hs']

/-! ## Replacement: the docket's discriminator -/

namespace Radiator

/-- Before: (which radiator is installed, is the room heated).  Radiators are numbered; `0` is "that one". -/
abbrev Sit := ℕ × Bool

/-- Replacement: a different radiator, same heating. -/
def replace : Sit → Sit → Prop := fun s t => t.1 ≠ s.1 ∧ t.2 = s.2

/-- "The room is heated." -/
def heated : Sit → Option Bool := fun t => some t.2

/-- "That radiator (number 0) is working": it has an answer only where radiator 0 is installed. -/
def thatOne : Sit → Option Bool := fun t => if t.1 = 0 then some t.2 else none

/-- The record before: radiator 0 installed, room heated. -/
def Γ : Set Sit := {(0, true)}

/-- **The function concern is carried.** -/
theorem function_carried : Field.Determined (Organization.Incidence.exImg replace Γ) heated (some true) :=
  carried_determined_of_preserved (c := fun s : Sit => s.2) (a := true)
    (fun s t _ hr => by show some t.2 = some s.2; rw [hr.2])
    (fun s _ => ⟨(s.1 + 1, s.2), Nat.succ_ne_self _, rfl⟩)
    ⟨⟨(0, true), rfl⟩, fun s hs => by rw [Set.mem_singleton_iff.1 hs]⟩

/-- **The bearer concern becomes inapplicable** — settled as "no answer", not as "no". -/
theorem bearer_inapplicable : Field.Determined (Organization.Incidence.exImg replace Γ) thatOne none := by
  refine ⟨⟨(1, true), (0, true), rfl, by decide, rfl⟩, ?_⟩
  rintro ⟨n, b⟩ ⟨s, hs, hne, -⟩
  rw [Set.mem_singleton_iff.1 hs] at hne
  have hn : n ≠ 0 := hne
  simp [thatOne, hn]

/-- And before the replacement it had the answer yes. -/
theorem bearer_before : Field.Determined Γ thatOne (some true) :=
  ⟨⟨(0, true), rfl⟩, fun s hs => by rw [Set.mem_singleton_iff.1 hs]; rfl⟩

end Radiator

/-! ## A merge: two answers is the correct outcome -/

namespace Merge

/-- Before: two zones, each warm or not.  After: one merged zone.  The correspondence allows the merged zone to
take either zone's condition. -/
def merge : Bool × Bool → Bool → Prop := fun s t => t = s.1 ∨ t = s.2

/-- "The zone I care about is warm", read on the merged zone. -/
def warm : Bool → Option Bool := some

/-- **One before-situation, two carried answers.** -/
theorem two_answers : Field.Underdetermined (Organization.Incidence.exImg merge {(true, false)}) warm :=
  ⟨true, ⟨(true, false), rfl, Or.inl rfl⟩, false, ⟨(true, false), rfl, Or.inr rfl⟩, by decide⟩

end Merge

end Gen9Coverage.Concerns
