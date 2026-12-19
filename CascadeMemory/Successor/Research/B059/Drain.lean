import Mathlib.Data.Fintype.Prod
import Cascade.Assembly
import Cascade.Abstraction
import COMMISSIONS.«B3-A05».exterior.Redundant

open B3A05.Redundant (Inside Org Part allPartsOK isolates orgIn orgOut organization_decides passes trapOK xs Γ)


/-!
# The drain model of mf6y7y54: organization decides what part-compliance guarantees (B059)

Definitions are imported unchanged from `Research/B059/Redundant.lean`, a verbatim copy of
`B3A05.Redundant` (COMMISSIONS/B3-A05/exterior/Redundant.lean at
exp:3559da1cc73d3a95e9812e4c0c7be7614f429560): configurations `Inside`, passage laws `passes`,
organizations `orgOut` / `orgIn`, the whole condition `isolates`, and the local rule `allPartsOK`.

New here:
* `allPartsOK_orgIn_fails` — every part-compliant configuration fails to isolate under `orgIn`
  (the argued paragraph of mf6y7y54, now decided);
* `allPartsOK_orgOut_isolates` — conjunct 1 of `organization_decides`, restated alone;
* §2: the abstract reading.  `Sound Γ W D := Γ ∩ ⋂ j, D j ⊆ W` has the body of
  `B055.DutyDivision.Sound` (je8trn4m, exp:71f0da6c), stated here for an arbitrary carrier
  (B055 states it for Π-type histories; `Inside` is a structure).  With Γ = all configurations,
  duties = the four part conditions of `allPartsOK` (each reading only its own part), and
  W = isolation, the guarantee holds for `orgOut`, fails for `orgIn`, and the compliant failures
  under `orgIn` are exactly the `allPartsOK` configurations.
-/

namespace B059.Drain

open B3A05.Redundant

/-! ## 1. The two organizations, decided over all 64 configurations -/

/-- (a) Under the indoor organization, every part-compliant configuration fails isolation. -/
theorem allPartsOK_orgIn_fails :
    ∀ x : Inside, allPartsOK x = true → isolates orgIn x = false := by decide

/-- (b) Under the outdoor organization, every part-compliant configuration isolates
(conjunct 1 of `B3A05.Redundant.organization_decides`). -/
theorem allPartsOK_orgOut_isolates :
    ∀ x : Inside, allPartsOK x = true → isolates orgOut x = true :=
  organization_decides.1

/-- Part-compliant configurations exist (so (a) is not vacuous). -/
theorem allPartsOK_nonempty : ∃ x : Inside, allPartsOK x = true :=
  ⟨xs 2 .closes .seated .clear .quiet, by decide⟩

/-- There are exactly 4 part-compliant configurations (depth ∈ {2,3}, sewer free, the other
parts fixed), out of 64. -/
theorem card_allPartsOK :
    (Finset.univ.filter (fun x : Inside => allPartsOK x = true)).card = 4 ∧
      Fintype.card Inside = 64 := by decide

/-! ## 2. The abstract setting: soundness of a duty division -/

/-- Soundness of a duty assignment `D` for a service `W` on an admitted family `Γ`: every
admitted configuration meeting every duty has the service.  Same body as
`B055.DutyDivision.Sound`, on an arbitrary carrier. -/
def Sound {α J : Type*} (Γ W : Set α) (D : J → Set α) : Prop := Γ ∩ ⋂ j, D j ⊆ W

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

/-- Each duty reads only its own part (window-locality with singleton windows). -/
theorem duty_windowLocal (j : Part) (x y : Inside) (h : AgreeOnPart j x y) :
    x ∈ duty j ↔ y ∈ duty j := by
  cases j <;> simp only [AgreeOnPart] at h <;> simp [duty, trapOK, h]

/-- Meeting every duty is `allPartsOK`. -/
theorem mem_iInter_duty (x : Inside) : x ∈ (⋂ j, duty j) ↔ allPartsOK x = true := by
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
def W (org : Org) : Set Inside := {x | isolates org x = true}

/-- (c1) With Γ = all configurations, the part duties are a sound division of isolation under
`orgOut`. -/
theorem sound_orgOut : Sound Set.univ (W orgOut) duty := by
  rintro x ⟨-, hx⟩
  exact allPartsOK_orgOut_isolates x ((mem_iInter_duty x).1 hx)

/-- (c2) The same duties are not sound under `orgIn`. -/
theorem not_sound_orgIn : ¬ Sound Set.univ (W orgIn) duty := by
  intro h
  obtain ⟨x, hx⟩ := allPartsOK_nonempty
  have := h ⟨Set.mem_univ x, (mem_iInter_duty x).2 hx⟩
  simp [W, allPartsOK_orgIn_fails x hx] at this

/-- (c3) Under `orgIn` the compliant failures are exactly the part-compliant configurations. -/
theorem compliantFailures_orgIn :
    compliantFailures Set.univ (W orgIn) duty = {x | allPartsOK x = true} := by
  ext x
  simp only [compliantFailures, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_univ, true_and,
    mem_iInter_duty, W, Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.1
  · intro hx; exact ⟨hx, by simp [allPartsOK_orgIn_fails x hx]⟩

/-- Under `orgOut` there are no compliant failures. -/
theorem compliantFailures_orgOut : compliantFailures Set.univ (W orgOut) duty = ∅ :=
  (sound_iff_compliantFailures_empty _ _ _).1 sound_orgOut

/-- Packaged: one and the same window-local duty assignment is a sound division of isolation
under the outdoor organization and fails under the indoor one, where every compliant
configuration is a failure. -/
theorem organization_decides_soundness :
    Sound Set.univ (W orgOut) duty ∧ ¬ Sound Set.univ (W orgIn) duty ∧
      compliantFailures Set.univ (W orgIn) duty = {x | allPartsOK x = true} :=
  ⟨sound_orgOut, not_sound_orgIn, compliantFailures_orgIn⟩

end B059.Drain
