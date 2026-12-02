import BookIII.Furnace.Orders
import BookI.Families
import Cascade.Agreement
import Cascade.Sufficiency
import Mathlib.Data.Multiset.Defs

/-!
# BookIII.Furnace.Field — the furnace at clock 4 as an answer field of Book I

The first result of Book III, stated with the current definitions of inquiry
(`Cascade.Answer.Field`, `Cascade.Family.restrict`, `Cascade.Sufficiency.SuffOn`, `Cascade.Agreement`).

* **Family** (`family`): every lawful history of the declared furnace over `[0, 15]` that starts at `s0`.
  Its provenance is the model: the laws F, S, O of the source; no member is selected by its answer.
* **Observation** (`unorderedLog`): the timed log entries as a multiset — which entries were recorded, with
  their stamps, and nothing about their order.
* **Question** (`firingTime`): the total time the burner fired over `[0, 15]`.

`field_at_four`: on the histories whose record is the four entries at clock `4`, the answer field is exactly
`{11, 0}` (`underdetermined_at_four`).  The two members are not a chosen pair: `ops_of_bucket` shows the family
has no third ordered log with that record.

What settles the question: the ordered log (`suffOn_orderedLog`), and already the order of the entries of the
burner monitor (`suffOn_monitor`); on the record's fibre, the burner at the stop (`suffOn_stopBurner_at_four`).
The same record DOES settle the demand time (`demand_field_at_four`): the call's step maps do not commute
either, but their composites agree at the value reached.
-/

set_option autoImplicit false

namespace Cascade.History.Furnace

open ASIMath ASIMath.Inquiry ASIMath.Duration
open ASIInterp.Dynamics.Furnace ASIInterp.Dynamics14.Furnace ASIInterp.Dynamics16.Furnace
open Cascade.Answer Cascade.Family Cascade.Sufficiency

/-- **The family**: lawful histories of the declared furnace over `[0, 15]` from `s0`. -/
def family : Set RCase := {h | h.start = s0}

/-- **The observation**: the timed entries of the log, without their order. -/
def unorderedLog (h : RCase) : Multiset (ℝ × Op) := (h.ops : Multiset (ℝ × Op))

/-- The record under discussion: the four entries, all stamped `4`. -/
def recordAtFour : Multiset (ℝ × Op) := ((bucketAt 4 : List (ℝ × Op)) : Multiset (ℝ × Op))

/-- **The question**: the total time the burner fired over `[0, 15]`. -/
noncomputable def firingTime (h : RCase) : ℝ := dur (h.hist.timesAny Firing) 0 15

/-- The time the thermostat called over `[0, 15]`. -/
noncomputable def demandTime (h : RCase) : ℝ := dur (h.hist.timesAny Demand) 0 15

/-- The histories of the family with the record at clock `4`. -/
def atFour : Set RCase := restrict family fun h => unorderedLog h = recordAtFour

/-- On the family, the firing time is the scan of the ORDERED log from "burner off". -/
theorem firingTime_eq_scan {h : RCase} (hs : h ∈ family) :
    firingTime h = Hist.logScan burnerStep false 0 15 h.ops := by
  have hb : h.start.burner = false := by rw [show h.start = s0 from hs]; rfl
  have := firing_of_log h.hist (l := h.ops) rfl
  rw [hb] at this
  exact dur_eq this

theorem demandTime_eq_scan {h : RCase} (hs : h ∈ family) :
    demandTime h = Hist.logScan callStep true 0 15 h.ops := by
  have hb : h.start.call = true := by rw [show h.start = s0 from hs]; rfl
  have := demand_of_log h.hist (l := h.ops) rfl
  rw [hb] at this
  exact dur_eq this

/-- A member of the family with the record at `4` has one of the two ordered logs. -/
theorem ops_atFour {h : RCase} (hh : h ∈ atFour) :
    (h.ops = releaseThenFire.map (fun o => ((4 : ℝ), o)) ∧ h.stop = sR) ∨
      (h.ops = fireThenRelease.map (fun o => ((4 : ℝ), o)) ∧ h.stop = s0) := by
  obtain ⟨hs, hrec⟩ := hh
  obtain ⟨start, stop, hist⟩ := h
  have hs' : start = s0 := hs
  subst hs'
  exact ops_of_bucket hist (Multiset.coe_eq_coe.1 hrec)

theorem relThenFire_atFour : relThenFire ∈ atFour := ⟨rfl, rfl⟩

theorem fireThenRel_atFour : fireThenRel ∈ atFour :=
  ⟨rfl, Multiset.coe_eq_coe.2 (List.perm_append_comm (l₁ := [((4 : ℝ), Op.attempt), (4, Op.ignite)])
    (l₂ := [((4 : ℝ), Op.callOff), (4, Op.callOn)]))⟩

/-- **The answer field at clock 4.**  Knowing which four entries were recorded at clock `4`, the total firing
time is `11` or `0`, and nothing else. -/
theorem field_at_four : Field atFour firingTime = {11, 0} := by
  ext d
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [firingTime_eq_scan hh.1]
    rcases ops_atFour hh with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · left; norm_num [Hist.logScan, burnerStep, releaseThenFire]
    · right; norm_num [Hist.logScan, burnerStep, fireThenRelease]
  · rintro (rfl | rfl)
    · exact ⟨relThenFire, relThenFire_atFour, dur_eq relThenFire_firing⟩
    · exact ⟨fireThenRel, fireThenRel_atFour, dur_eq fireThenRel_firing⟩

/-- Two realized members of the family, with the same record, answer differently. -/
theorem underdetermined_at_four : Field.Underdetermined atFour firingTime :=
  ⟨relThenFire, relThenFire_atFour, fireThenRel, fireThenRel_atFour, by
    rw [show firingTime relThenFire = 11 from dur_eq relThenFire_firing,
      show firingTime fireThenRel = 0 from dur_eq fireThenRel_firing]
    norm_num⟩

/-- So the firing time is a function of no reading of the unordered record: it does not factor through
`unorderedLog` on the family (`Cascade.Agreement.factors_iff`, on the family as carrier). -/
theorem not_factors_through_unorderedLog :
    ¬ ∃ g : (Unit → Multiset (ℝ × Op)) → ℝ, ∀ m : family,
      firingTime m.1 = g (Cascade.Agreement.view (fun (_ : Unit) (m : family) => unorderedLog m.1) m) := by
  rw [Cascade.Agreement.factors_iff (fun (_ : Unit) (m : family) => unorderedLog m.1) (fun m => firingTime m.1)]
  intro h
  have e := h ⟨relThenFire, relThenFire_atFour.1⟩ ⟨fireThenRel, fireThenRel_atFour.1⟩
    (fun _ => relThenFire_atFour.2.trans fireThenRel_atFour.2.symm)
  have e' : (11 : ℝ) = 0 := by
    rw [← show firingTime relThenFire = 11 from dur_eq relThenFire_firing,
      ← show firingTime fireThenRel = 0 from dur_eq fireThenRel_firing]
    exact e
  norm_num at e'

/-! ## What further information suffices -/

/-- **The ordered log suffices**, on the whole family. -/
theorem suffOn_orderedLog : SuffOn family firingTime HistCase.ops (Hist.logScan burnerStep false 0 15) :=
  fun _ hh => firingTime_eq_scan hh

/-- The burner-monitor record: the entries `ignite`, `shutdown`, `callOff`, in order. -/
def monitor (h : RCase) : List (ℝ × Op) := h.ops.filter fun e => burnerOp e.2

/-- **The order of the burner-monitor entries suffices**, on the whole family: at clock `4`, whether `callOff`
came before `ignite`. -/
theorem suffOn_monitor : SuffOn family firingTime monitor (Hist.logScan burnerStep false 0 15) := fun h hh => by
  rw [firingTime_eq_scan hh, monitor, monitor_scan]

/-- On the record's fibre the two monitor records are the two orders of `callOff` and `ignite`. -/
theorem monitor_field_at_four :
    Field atFour monitor = {[((4 : ℝ), Op.callOff), (4, Op.ignite)], [((4 : ℝ), Op.ignite), (4, Op.callOff)]} := by
  ext m
  constructor
  · rintro ⟨h, hh, rfl⟩
    rcases ops_atFour hh with ⟨e, -⟩ | ⟨e, -⟩
    · left; show h.ops.filter _ = _; rw [e]; rfl
    · right; show h.ops.filter _ = _; rw [e]; rfl
  · rintro (rfl | rfl)
    · exact ⟨relThenFire, relThenFire_atFour, rfl⟩
    · exact ⟨fireThenRel, fireThenRel_atFour, rfl⟩

/-- **On the record's fibre, the burner at the stop suffices**: the firing time is `11` when the history ends
with the burner on and `0` when it ends with it off.  (The last place of the chain at clock `4` is held to the
stop.)  This is a statement about the fibre, not about the family. -/
theorem suffOn_stopBurner_at_four :
    SuffOn atFour firingTime (fun h => h.stop.burner) (fun b => if b = true then 11 else 0) := fun h hh => by
  show firingTime h = if h.stop.burner = true then 11 else 0
  rw [firingTime_eq_scan hh.1]
  rcases ops_atFour hh with ⟨e, hy⟩ | ⟨e, hy⟩ <;> rw [e, hy]
  · norm_num [Hist.logScan, burnerStep, releaseThenFire, sR]
  · norm_num [Hist.logScan, burnerStep, fireThenRelease, s0]

/-! ## The same record settles the demand time -/

/-- **The demand time is determined by the same record**: `15`. -/
theorem demand_field_at_four : Field atFour demandTime = {15} := by
  refine Field.determined_iff.1 ⟨⟨relThenFire, relThenFire_atFour⟩, fun h hh => ?_⟩
  rw [demandTime_eq_scan hh.1]
  rcases ops_atFour hh with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  · norm_num [Hist.logScan, callStep, releaseThenFire]
  · norm_num [Hist.logScan, callStep, fireThenRelease]

end Cascade.History.Furnace
