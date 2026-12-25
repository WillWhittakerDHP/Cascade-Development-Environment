import CascadeMemory.Inquiry.Revision.Redesignation

/-!
# Moving an entry between differently organized subjects

Two subjects have two parts each, and `Works` is read through the organization: in series both parts have to work, in
parallel one is enough, and with a lead part that part decides.  The first subject is in series or in parallel, which
is not known; the second has a lead part.  Entry `0` says that the subject works, entry `1` that its second part does
not; both are attributed to the first subject.

`moved_entry` moves entry `0` to the second subject.  The first then has what entry `1` alone warrants of it, so that
it may work or not, and the second is warranted to work.  If moreover the first subject is in series, it does not
work; and if the subject as first described is put in series, it does not work afterwards.  What moving an entry
leaves for subjects no law links is `Cascade.Inquiry.Revision.Redesignation.redesignate_warrant_iff`.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.MovedEntries

open Cascade.Inquiry.Revision.Redesignation

inductive Organization
  | series
  | parallel
  | lead

/-- An organization and which of the two parts work. -/
abbrev State := Organization × Bool × Bool

/-- "It works", read through the organization. -/
def Works : State → Prop
  | (.series, a, b) => a = true ∧ b = true
  | (.parallel, a, b) => a = true ∨ b = true
  | (.lead, a, _) => a = true

/-- What an entry says of its subject. -/
def content (r : Fin 2) (x : State) : Prop := if r = 0 then Works x else x.2.2 = false

/-- What is known of the organization of the two subjects. -/
def Known (h : Bearer → State) : Prop := (h .v1).1 ≠ .lead ∧ (h .v2).1 = .lead

/-- The former attribution. -/
def former : Fin 2 → Bearer := fun _ => .v1

/-- The corrected attribution: entry `0` concerns the second subject. -/
def moved : Fin 2 → Bearer := Function.update former 0 .v2

/-- Put the first subject in series and leave the parts as they are. -/
def reorganize (h : Bearer → State) : Bearer → State := Function.update h .v1 (.series, (h .v1).2)

theorem moved_entry :
    let before := Fam Known content former everyReport
    let after := Fam Known content moved everyReport
    (Warranted before .v1 Works ∧ Warranted before .v1 (·.1 = .parallel) ∧ ¬ Warranted before .v2 Works) ∧
      (∀ Q, Warranted after .v1 Q ↔ Warranted (Fam Known content former (allBut 0)) .v1 Q) ∧
      (Possible after .v1 Works ∧ Possible after .v1 (¬ Works ·) ∧ Warranted after .v2 Works) ∧
      Warranted (fun h => after h ∧ (h .v1).1 = .series) .v1 (¬ Works ·) ∧
      Warranted (fun h => ∃ h₀, before h₀ ∧ reorganize h₀ = h) .v1 (¬ Works ·) := by
  intro before after
  have hb : ∀ h, before h ↔ Known h ∧ Works (h .v1) ∧ (h .v1).2.2 = false := fun h => by
    simp [before, Fam, everyReport, content, former, Fin.forall_fin_two]
  have ha : ∀ h, after h ↔ Known h ∧ Works (h .v2) ∧ (h .v1).2.2 = false := fun h => by
    simp [after, Fam, everyReport, content, moved, former, Fin.forall_fin_two]
  have hp : ∀ h, before h → (h .v1).1 = .parallel := fun h => by
    rw [hb]; rcases e : h .v1 with ⟨_ | _ | _, a, b⟩ <;> simp +contextual [Known, Works, e]
  let g (o : Organization) (a : Bool) : Bearer → State := glue (o, true, false) (.lead, a, false)
  have h0 (a) : before (g .parallel a) := by simp [hb, g, glue, Known, Works]
  have h1 : after (g .parallel true) := by simp [ha, g, glue, Known, Works]
  have h2 : after (g .series true) := by simp [ha, g, glue, Known, Works]
  refine ⟨⟨⟨⟨_, h0 true⟩, fun h H => ((hb h).1 H).2.1⟩, ⟨⟨_, h0 true⟩, hp⟩, fun H => ?_⟩, fun Q => ?_,
    ⟨⟨_, h1, .inl rfl⟩, ⟨_, h2, by simp [g, glue, Works]⟩, ⟨_, h1⟩, fun h H => ((ha h).1 H).2.1⟩,
    ⟨⟨_, h2, rfl⟩, ?_⟩, ⟨⟨_, _, h0 true, rfl⟩, ?_⟩⟩
  · exact absurd (H.2 _ (h0 false)) (by simp [g, glue, Works])
  · refine (redesignate_warrant_iff (L1 := (·.1 ≠ .lead)) (L2 := (·.1 = .lead)) (fun _ => Iff.rfl) content former 0
      Q).trans (and_iff_right ⟨(.lead, true, false), rfl, by simp [content, Works], by simp [former]⟩)
  · rintro h ⟨H, hs⟩
    have := ((ha h).1 H).2.2
    rcases e : h .v1 with ⟨o, a, b⟩
    simp_all [Works]
  · rintro _ ⟨h, H, rfl⟩
    have := ((hb h).1 H).2.2
    simp [reorganize, Works, this]

end Cascade.Inquiry.Revision.MovedEntries
