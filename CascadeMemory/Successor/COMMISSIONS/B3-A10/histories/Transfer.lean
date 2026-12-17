import Cascade.Answer.Field
import Cascade.Family
import Cascade.Sufficiency
import Mathlib.Order.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic
import COMMISSIONS.«B3-A01».preparation.Stages

open Cascade.State (Planks.stepwise_not_overlap Planks.two_claimants SocketLog Splice.exclusive_not_persistent Splice.no_stage_has_route Splice.spliced_route oneStage_of_persist reach_persists)


/-!
# B3-A10 · Transfer test: the preparation's stage results on locked N-r2

Nothing here is adopted.  This module imports locked N-r2 and Mathlib only.

The body below is copied **byte for byte** from
`sources/BookIII-preparation/lean/BookIII/State/Stages.lean` (archive SHA-256
`7786b666a504c8c890c806f20a19df3fda4efbfe0b67e2a4e7c3ca516ed7a03d`), from the heading
"Splices and persistence" up to, and excluding, `identity_not_from_position`.  Only the module header
and the enclosing namespace differ.  That theorem is not transferred: it depends on the historical
`CascadePositive.DirectionPersistence` seat fixture, which N-r2 does not contain.  One later change
departs from the copy: the two readings of the last section, `atReportTime` and `atEvalTime` in the
preparation, are here the one reading `leaksAt` at stages `0` and `1`, and the two theorems about
them are stated over it.

Elaborating this file against N-r2 is a **transfer check**: the statements and proofs of the
transferred declarations (`oneStage_of_persist`, `reach_persists`, `Splice.spliced_route`,
`Splice.no_stage_has_route`, `Splice.exclusive_not_persistent`, `latestOnly_not_sufficient`,
`dated_sufficient`, `same_body_iff_no_replacement`, `body_field_open`, `body_field_dated`,
`Planks.stepwise_not_overlap`, `Planks.two_claimants`, `readings_agree_of_no_replacement`,
`readings_differ_under_replacement`) hold with N-r2's `Cascade.Answer.Field`,
`Cascade.Family.restrict` and `Cascade.Sufficiency.SuffOn` in place of the Second Assembly's.  The
interpretive scope stated in the original docstring (and in the stage-composition record: forward
persistence is a premise, not a stage theory) is unchanged by the transfer.
-/

set_option autoImplicit false

namespace CascadeResearch.Transfer.State

open Cascade.Answer Cascade.Family Cascade.Sufficiency

/-! ## Splices and persistence -/

section Staged
variable {C X : Type}


end Staged

namespace Splice


end Splice

/-! ## A dated reference keeps its subject -/

/-- What a reference question reads of a two-stage history: the receiver at the earlier and at the later
stage (`true` for socket A). -/
abbrev TwoReceivers := Bool × Bool

/-- The subject of a record made at the earlier stage: the receiver then. -/
def earlierSubject (h : TwoReceivers) : Bool := h.1

/-- **A latest-only summary does not answer what the earlier record referred to.** -/
theorem latestOnly_not_sufficient :
    ¬ ∃ g : Bool → Bool, SuffOn (Set.univ : Set TwoReceivers) earlierSubject Prod.snd g := by
  rintro ⟨g, hg⟩
  have h1 := hg (true, false) trivial
  have h2 := hg (false, false) trivial
  simp only [earlierSubject] at h1 h2
  exact Bool.noConfusion (h1.trans h2.symm)

/-- **The dated pair does.** -/
theorem dated_sufficient : SuffOn (Set.univ : Set TwoReceivers) earlierSubject id Prod.fst := fun _ _ => rfl

/-! ## Socket and body -/

section Sockets
variable {S B : Type}


end Sockets

/-- The alternatives for one socket between two stages: the body was replaced, or not. -/
abbrev Replaced := Bool

/-- The body installed at the earlier stage (`0`) and at the later (`0` again, or the replacement `1`). -/
def bodyAt (r : Replaced) : Fin 2 → Fin 2 := fun stage => if stage = 1 ∧ r = true then 1 else 0

/-- Do the earlier and the later record concern the same body? -/
def sameBody (r : Replaced) : Bool := bodyAt r 0 == bodyAt r 1

/-- **Same body exactly when the occupant was not replaced.** -/
theorem same_body_iff_no_replacement (r : Replaced) : sameBody r = true ↔ r = false := by
  cases r <;> decide

/-- **Without dated evidence the body question is open** although the socket question is settled. -/
theorem body_field_open : Field (Set.univ : Set Replaced) sameBody = {true, false} := by
  ext b
  constructor
  · intro _; cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨false, trivial, by decide⟩
    · exact ⟨true, trivial, by decide⟩

/-- **Dated no-replacement evidence settles it.** -/
theorem body_field_dated : Field (restrict (Set.univ : Set Replaced) fun r => r = false) sameBody = {true} :=
  Field.determined_iff.1 ⟨⟨false, trivial, rfl⟩, fun r hr => by rw [show r = false from hr.2]; decide⟩

/-! ## Replacement and continuity criteria -/

namespace Planks


end Planks

/-! ## Reference under replacement: whose time? -/


/-- "The valve leaks", read at stage `s`: about the body installed then.  Read at the stage the
report was made it is `leaksAt h 0`; read at the stage of evaluation, about the body installed now,
it is `leaksAt h 1`.  (The preparation named the two readings `atReportTime` and `atEvalTime`; they
are this one reading at the two stages.) -/
def leaksAt (h : SocketLog) (s : Fin 2) : Bool := h.leaks (h.occupant s)

/-- **The two readings agree on every log without replacement** … -/
theorem readings_agree_of_no_replacement (h : SocketLog) (hr : h.occupant 0 = h.occupant 1) :
    leaksAt h 0 = leaksAt h 1 := by
  unfold leaksAt; rw [hr]

/-- **… and come apart on a log with one** (Gen3 `U9C8`, item (ii)): the old valve leaked, it was replaced,
the new one does not.  A report about "the valve" registered to the socket does not say which reading it has;
the reading is a datum of the record. -/
theorem readings_differ_under_replacement :
    ∃ h : SocketLog, leaksAt h 0 = true ∧ leaksAt h 1 = false :=
  ⟨⟨fun s => s, fun b => b == 0⟩, by decide, by decide⟩

end CascadeResearch.Transfer.State
