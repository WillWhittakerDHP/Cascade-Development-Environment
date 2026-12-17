import Cascade.Answer.Field
import Cascade.Family

/-!
# Gen9Coverage.KindsOfChange — when a change of guidance is silent about the house

Recovered from the pre-Gen 9 planning discussion (`Post_ASI_Pre_Gen9_Plan.md`, "There are several kinds of change
here", in the material Will brought in): physical change, evidential change, interpretive change, guidance
change and requirement change are distinct; *"The roof does not undergo a physical transition merely because
guidance changes.  Nevertheless, the conclusions we can responsibly draw about it may change."*  And the
readiness test: *whether a new source can change an applicable requirement, an operating assumption or our
confidence without forcing us to rebuild the entire physical account — or silently changing what its existing
statements mean.*

Take a situation to be a pair: a physical account and a body of guidance (requirements, editions, professional
recommendations).  A family of situations is what the record leaves possible.  A **guidance act** restricts the
family by a condition on the guidance coordinate alone.  Over Version N:

* `physical_fields_iff` — a guidance act leaves the answer field of **every** physical question unchanged iff it
  removes no physical account from the family (`Prod.fst '' Γ' = Prod.fst '' Γ`).
* `rectangle_silent` — if physical account and guidance are independent in the family (a rectangle), every
  guidance act that leaves some guidance standing is silent about the house.
* `Correlated.guidance_act_changes_physics` — if they are correlated (which edition applies is itself evidence
  about the building), a guidance act can settle a physical question: the readiness test can fail without any
  statement changing its meaning.
* `Compliance.silent_and_conclusion_changes` — a question that reads both coordinates (compliance) can be
  settled by a silent guidance act: conclusions change, the house does not.
* `physical_act_silent_iff` — the mirror statement for evidence about the house and questions about guidance.

This is the family-level content of "conservative" in Version N (`Cascade.Family.expand_all_questions_iff`,
`Cascade.Supply`), read for two coordinates.  It needs no time: dating the two kinds of change separately is a
further, Book III, matter.
-/

namespace Gen9Coverage.KindsOfChange
open Cascade.Answer

variable {P G A : Type}

/-- Restrict a family by a condition on the guidance coordinate alone. -/
def guidanceAct (Γ : Set (P × G)) (g : G → Prop) : Set (P × G) := {s | s ∈ Γ ∧ g s.2}

/-- Restrict a family by a condition on the physical coordinate alone. -/
def physicalAct (Γ : Set (P × G)) (p : P → Prop) : Set (P × G) := {s | s ∈ Γ ∧ p s.1}

theorem guidanceAct_subset (Γ : Set (P × G)) (g : G → Prop) : guidanceAct Γ g ⊆ Γ := fun _ h => h.1

/-- **A guidance act is silent about the house iff it removes no physical account.** -/
theorem physical_fields_iff (Γ : Set (P × G)) (g : G → Prop) :
    (∀ (B : Type) (q : P → B), Field (guidanceAct Γ g) (q ∘ Prod.fst) = Field Γ (q ∘ Prod.fst)) ↔
      Prod.fst '' guidanceAct Γ g = Prod.fst '' Γ := by
  simp only [Field.comp]; exact Field.eq_iff_forall

/-- It never adds a possible physical answer. -/
theorem physical_field_sub (Γ : Set (P × G)) (g : G → Prop) (q : P → A) :
    Field (guidanceAct Γ g) (q ∘ Prod.fst) ⊆ Field Γ (q ∘ Prod.fst) := Field.mono (guidanceAct_subset Γ g) _

/-- **Independence makes every surviving guidance act silent.** -/
theorem rectangle_silent (S : Set P) (T : Set G) (g : G → Prop) (hg : ∃ t ∈ T, g t) :
    Prod.fst '' guidanceAct (S ×ˢ T) g = Prod.fst '' (S ×ˢ T) := by
  obtain ⟨t, ht, hgt⟩ := hg
  apply Set.Subset.antisymm
  · exact Set.image_mono (guidanceAct_subset _ g)
  · rintro _ ⟨⟨p, t'⟩, ⟨hp, -⟩, rfl⟩
    exact ⟨(p, t), ⟨⟨hp, ht⟩, hgt⟩, rfl⟩

/-- The mirror statement: evidence about the house is silent about guidance iff it removes no guidance. -/
theorem physical_act_silent_iff (Γ : Set (P × G)) (p : P → Prop) :
    (∀ (B : Type) (q : G → B), Field (physicalAct Γ p) (q ∘ Prod.snd) = Field Γ (q ∘ Prod.snd)) ↔
      Prod.snd '' physicalAct Γ p = Prod.snd '' Γ := by
  simp only [Field.comp]; exact Field.eq_iff_forall

/-! ## Correlated account and guidance -/

namespace Correlated

/-- Physical account: built before (`false`) or after (`true`) a change of practice.  Guidance: which edition
applies, old (`false`) or new (`true`).  The record leaves two situations: old building under the old edition,
new building under the new one. -/
def Γ : Set (Bool × Bool) := {s | s.1 = s.2}

/-- **Learning which edition applies settles a physical question** that was open. -/
theorem guidance_act_changes_physics :
    Field.Underdetermined Γ (id ∘ Prod.fst) ∧
      Field.Determined (guidanceAct Γ (fun e => e = true)) (id ∘ Prod.fst) true := by
  refine ⟨⟨(false, false), rfl, (true, true), rfl, by decide⟩, ⟨(true, true), rfl, rfl⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨h1, h2⟩
  have h1' : a = b := h1
  have h2' : b = true := h2
  show a = true
  rw [h1']; exact h2'

/-- So this act is not silent, although no statement about the building changed meaning. -/
theorem not_silent : Prod.fst '' guidanceAct Γ (fun e => e = true) ≠ Prod.fst '' Γ := by
  intro h
  have : false ∈ Prod.fst '' Γ := ⟨(false, false), rfl, rfl⟩
  rw [← h] at this
  obtain ⟨⟨a, b⟩, ⟨h1, h2⟩, h3⟩ := this
  have h1' : a = b := h1
  have h2' : b = true := h2
  have h3' : a = false := h3
  rw [h1', h2'] at h3'
  exact Bool.noConfusion h3'

end Correlated

/-! ## A silent act can still change a conclusion -/

namespace Compliance

/-- One definite physical account; the applicable edition is open, old (`false`) or new (`true`). -/
def Γ : Set (Unit × Bool) := Set.univ

/-- "The installation meets the applicable edition": it meets the old one only. -/
def complies : Unit × Bool → Bool := fun s => !s.2

/-- **The house is untouched and the conclusion changes**: fixing the edition removes no physical account, and
settles a compliance question that was open. -/
theorem silent_and_conclusion_changes :
    Prod.fst '' guidanceAct Γ (fun e => e = true) = Prod.fst '' Γ ∧
      Field.Underdetermined Γ complies ∧
      Field.Determined (guidanceAct Γ (fun e => e = true)) complies false := by
  refine ⟨?_, ⟨((), false), trivial, ((), true), trivial, by decide⟩, ⟨((), true), trivial, rfl⟩, ?_⟩
  · ext u
    exact ⟨fun _ => ⟨((), false), trivial, rfl⟩, fun _ => ⟨((), true), ⟨trivial, rfl⟩, rfl⟩⟩
  · rintro ⟨u, b⟩ ⟨-, hb⟩
    have hb' : b = true := hb
    show (!b) = false
    rw [hb']; rfl

end Compliance

end Gen9Coverage.KindsOfChange
