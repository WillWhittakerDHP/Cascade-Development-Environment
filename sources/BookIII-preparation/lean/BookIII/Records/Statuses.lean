import BookI.Families

/-!
# BookIII.Records.Statuses — the four findings of the Dynamics sources are Book I's answer-field outcomes

The Dynamics sources read a question `φ` on the admissible cases compatible with an observation `o`
(`Model`, `Obs`, `Impossible`, `DeterminedTrue`, `DeterminedFalse`, `Mixed` of
`ASIDyn.Dynamics13.Math.Inquiry`).  Each finding is characterized there by a first-order statement
(`impossible_iff`, `determinedTrue_iff`, `determinedFalse_iff`, `mixed_iff`, proved in the source's own
environment).  Those statements, with `Adm` for `M.Adm`, are the left-hand sides below; the right-hand sides
are the current definitions.  So every historical finding is a statement about `Cascade.Answer.Field` over
`Cascade.Family.restrict {c | Adm c} o`, and no separate theory of findings is needed in Book III.
-/

set_option autoImplicit false

namespace Cascade.Record

open Cascade.Answer Cascade.Family

variable {C : Type} (Adm o φ : C → Prop)

/-- The admissible cases compatible with an observation: the source's `Model.fiber`. -/
def fibre : Set C := restrict {c | Adm c} o

/-- `Impossible`: the fibre is empty — no admissible situation, never a vacuous certainty. -/
theorem impossible_iff_empty : (∀ c, Adm c → o c → False) ↔ Field (fibre Adm o) φ = ∅ := by
  rw [Field.eq_empty_iff]
  constructor
  · intro h
    ext c
    exact ⟨fun hc => h c hc.1 hc.2, fun hc => hc.elim⟩
  · intro h c hc ho
    have : c ∈ fibre Adm o := ⟨hc, ho⟩
    rw [h] at this
    exact this

/-- `DeterminedTrue`: the field is the single answer "true". -/
theorem determinedTrue_iff_determined :
    ((∃ c, Adm c ∧ o c) ∧ ∀ c, Adm c → o c → φ c) ↔ Field.Determined (fibre Adm o) φ True :=
  ⟨fun ⟨⟨c, hc, ho⟩, h⟩ => ⟨⟨c, hc, ho⟩, fun c hc => eq_true (h c hc.1 hc.2)⟩,
    fun ⟨⟨c, hc⟩, h⟩ => ⟨⟨c, hc.1, hc.2⟩, fun c hc ho => of_eq_true (h c ⟨hc, ho⟩)⟩⟩

/-- `DeterminedFalse`: the field is the single answer "false". -/
theorem determinedFalse_iff_determined :
    ((∃ c, Adm c ∧ o c) ∧ ∀ c, Adm c → o c → ¬ φ c) ↔ Field.Determined (fibre Adm o) φ False :=
  ⟨fun ⟨⟨c, hc, ho⟩, h⟩ => ⟨⟨c, hc, ho⟩, fun c hc => eq_false (h c hc.1 hc.2)⟩,
    fun ⟨⟨c, hc⟩, h⟩ => ⟨⟨c, hc.1, hc.2⟩, fun c hc ho => of_eq_false (h c ⟨hc, ho⟩)⟩⟩

/-- `Mixed`: two realized compatible cases answer differently. -/
theorem mixed_iff_underdetermined :
    ((∃ c, Adm c ∧ o c ∧ φ c) ∧ ∃ c, Adm c ∧ o c ∧ ¬ φ c) ↔ Field.Underdetermined (fibre Adm o) φ := by
  constructor
  · rintro ⟨⟨c₁, a₁, b₁, p₁⟩, ⟨c₂, a₂, b₂, p₂⟩⟩
    exact ⟨c₁, ⟨a₁, b₁⟩, c₂, ⟨a₂, b₂⟩, fun e => p₂ (e ▸ p₁)⟩
  · rintro ⟨c₁, h₁, c₂, h₂, hne⟩
    by_cases p₁ : φ c₁
    · have p₂ : ¬ φ c₂ := fun p₂ => hne (propext ⟨fun _ => p₂, fun _ => p₁⟩)
      exact ⟨⟨c₁, h₁.1, h₁.2, p₁⟩, ⟨c₂, h₂.1, h₂.2, p₂⟩⟩
    · have p₂ : φ c₂ := Classical.byContradiction fun p₂ =>
        hne (propext ⟨fun h => absurd h p₁, fun h => absurd h p₂⟩)
      exact ⟨⟨c₂, h₂.1, h₂.2, p₂⟩, ⟨c₁, h₁.1, h₁.2, p₁⟩⟩

/-- The source's "findings are exclusive and exhaustive" is the trichotomy of the answer field. -/
theorem findings_trichotomy :
    fibre Adm o = ∅ ∨ (∃ a, Field.Determined (fibre Adm o) φ a) ∨ Field.Underdetermined (fibre Adm o) φ :=
  Field.trichotomy _ _

/-- The source's `DeterminedTrue.refine` (a smaller model or more observations keep a determined finding,
given a surviving case) is `Cascade.Family.restrict_determined`. -/
theorem determined_refine {a : Prop} (e : C → Prop) (h : Field.Determined (fibre Adm o) φ a)
    (hne : (restrict (fibre Adm o) e).Nonempty) : Field.Determined (restrict (fibre Adm o) e) φ a :=
  restrict_determined e h hne

end Cascade.Record
