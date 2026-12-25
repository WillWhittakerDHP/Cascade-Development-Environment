import Mathlib.Data.Fintype.Prod
import Cascade.Assembly
import Cascade.Abstraction
import CascadeMemory.DutyAssignment.Services.Division
import CascadeMemory.Inspection.HiddenConditions.SealAndCheckValve

/-!
# Part-compliance and isolation of a drain under two organizations

The configurations `Inside`, the passage laws `passes`, the organizations `orgOut` and `orgIn`, the whole condition
`isolates` and the local rule `allPartsOK` are those of `Cascade.Inspection.HiddenConditions.SealAndCheckValve`.

* Under `orgIn` every part-compliant configuration fails to isolate (`allPartsOK_orgIn_fails`), under `orgOut` every
  one isolates (`allPartsOK_orgOut_isolates`), and there are such configurations.
* A division of duties is sound (`Cascade.DutyAssignment.Services.Division.Sound`) exactly when it has no compliant
  failures (`sound_iff_compliantFailures_empty`).  With `Γ` all configurations, the four part conditions of
  `allPartsOK` as duties, each reading only its own part, and isolation as `W`, the guarantee holds for `orgOut` and
  fails for `orgIn`, where the compliant failures are the `allPartsOK` configurations.
-/

namespace Cascade.Organization.Guarantees.Drain

open Inspection.HiddenConditions.SealAndCheckValve
open DutyAssignment.Services.Division (Sound)

/-! ## 1. The two organizations, decided over all 64 configurations -/

theorem allPartsOK_orgIn_fails :
    ∀ x : Inside, allPartsOK x = true → isolates orgIn x = «false» := by decide

theorem allPartsOK_orgOut_isolates :
    ∀ x : Inside, allPartsOK x = true → isolates orgOut x = «true» :=
  organization_decides.1

theorem allPartsOK_nonempty : ∃ x : Inside, allPartsOK x = «true» :=
  ⟨xs 2 .closes .seated .clear .quiet, by decide⟩

/-! ## 2. The abstract setting: soundness of a duty division -/

/-- The compliant failures: admitted configurations meeting every duty and lacking the service. -/
def compliantFailures {α J : Type*} (Γ W : Set α) (D : J → Set α) : Set α :=
  (Γ ∩ ⋂ j, D j) \ W

theorem sound_iff_compliantFailures_empty {α J : Type*} (Γ W : Set α) (D : J → Set α) :
    Sound Γ W D ↔ compliantFailures Γ W D = ∅ := by
  simp [Sound, compliantFailures, Set.sdiff_eq_empty]

/-- The four part duties of `allPartsOK`, one per part. -/
def duty : Part → Set Inside
  | .trap => {x | trapOK x = true}
  | .check => {x | x.check = .closes}
  | .cleanout => {x | x.plug = .seated}
  | .vent => {x | x.vent = .clear}

/-- Agreement on a part's window (the field the part owns). -/
def AgreeOnPart : Part → Inside → Inside → Prop
  | .trap, x, y => x.depth = y.depth
  | .check, x, y => x.check = y.check
  | .cleanout, x, y => x.plug = y.plug
  | .vent, x, y => x.vent = y.vent

theorem duty_windowLocal (j : Part) (x y : Inside) (h : AgreeOnPart j x y) :
    x ∈ duty j ↔ y ∈ duty j := by
  cases j <;> simp only [AgreeOnPart] at h <;> simp [duty, trapOK, h]

theorem mem_iInter_duty (x : Inside) : x ∈ (⋂ j, duty j) ↔ allPartsOK x = «true» := by
  simp only [Set.mem_iInter]
  constructor
  · intro h
    have h1 := h .trap; have h2 := h .check; have h3 := h .cleanout; have h4 := h .vent
    simp only [duty, Set.mem_ofPred_eq] at h1 h2 h3 h4
    simp [allPartsOK, h1, h2, h3, h4]
  · intro h j
    simp only [allPartsOK, Bool.and_eq_true, beq_iff_eq] at h
    cases j <;> simp [duty, h]

/-- The service: isolation under an organization. -/
def W (org : Inspection.HiddenConditions.SealAndCheckValve.Org) : Set Inside := {x | isolates org x = true}

theorem sound_orgOut : Sound Set.univ (W orgOut) duty := by
  rintro x ⟨-, hx⟩
  exact allPartsOK_orgOut_isolates x ((mem_iInter_duty x).1 hx)

theorem not_sound_orgIn : ¬ Sound Set.univ (W orgIn) duty := by
  intro h
  obtain ⟨x, hx⟩ := allPartsOK_nonempty
  have := h ⟨Set.mem_univ x, (mem_iInter_duty x).2 hx⟩
  simp [W, allPartsOK_orgIn_fails x hx] at this

theorem compliantFailures_orgIn :
    compliantFailures Set.univ (W orgIn) duty = {x | allPartsOK x = true} := by
  ext x
  simp only [compliantFailures, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_univ, true_and,
    mem_iInter_duty, W, Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.1
  · intro hx; exact ⟨hx, by simp [allPartsOK_orgIn_fails x hx]⟩

end Cascade.Organization.Guarantees.Drain
