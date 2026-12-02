import ASI_Dynamics18
import ASIDyn.Dynamics17.Interp.Furnace

/-!
# ASIDyn.Dynamics18.Interp.Furnace — consumer check: laws, witness, record, duration, answer

STATUS: Private candidate of the isolated ASI extension (Dynamics18; not accepted, not promoted; Cascade unchanged).
A consumer of the public entry `ASI_Dynamics18`.  Declared model only; no inference about an appliance.

**Access beyond the public entry** (checked mechanically: separated review `REVIEW_DYN18_A`, probe `P_access`;
re-run as `verification/AccessD18.lean`).  This module imports the retained interpretation module
`ASIDyn.Dynamics17.Interp.Furnace` (and through it Dynamics12/14/16 furnace modules).  Definitions used: `Pres`,
`Op`, `Formed`, `Ev`, `fur` (= `Dyn.ofFormation Formed (ConstOn id) (∃ o, Ev o)`) (D12), `s0` (D12), `M`, `RCase`
(D14), `Firing`, `burnerStep`, `firedAtLeast`, `logUpToOrder`, `late`, `relThenFire`, `fireThenRel` (D16).  Retained
results cited in proofs: `ev_formed` (D12), `burner_law`, `segConstB_fur`, `late_adm`, `relThenFire_adm`,
`fireThenRel_adm`, `relThenFire_ops`, `fireThenRel_ops` (D16).  The retained duration results `late_firing` (D16)
and `order_eleven_zero` (D17) are cited only in `recovered_equals_retained`; `firing_in_M` and `exactLog_answers`
are not used.
Generic steps reached through the public entry: `Hist.visits_formed`, `Hist.timeIn_of_log`, `Dur.of_eq`,
`Dur.atLeast_iff`, `DeterminedTrue.intro`, `Mixed.intro`.

## The traced check (`late_trace`)

| ingredient | supplied by | used as |
|---|---|---|
| present law | `Formed` (law F) via `fur.Φ`; steps relate formed presents (`ev_formed`) | every visited present is formed (`Hist.visits_formed`) |
| segment law | `fur.L` = formed throughout ∧ `ConstOn id`; read as `segConstB_fur` | the burner is constant on every segment (`SegConstB`) |
| event law | `Ev o x y := Formed x ∧ Pre o x ∧ y = post o x`; read as `burner_law` | burner after a step = `burnerStep o` of before |
| start present | the model `M` (start `s0`, burner off) | start value `false` |
| history witness | `late` (attempt 1, ignite 2, shutdown 6) | `late_adm`, survivor of the record |
| observation | exact ordered typed log `h.ops = lateLog` | the record fiber |
| duration premise | generic `Hist.timeIn_of_log` (Dynamics16) | `TimeIn Firing 0 15 4` on EVERY case of the fiber |
| answer | `Dur.atLeast_iff`, `DeterminedTrue.intro` | "fired at least `4`": determined true |

The certificate premise is the log-scan theorem's: segment constancy, step law and the start value; occupancy is the
any-side reading (`timesAny`) at the three stamps, which `Dur` ignores (finitely many instants).
-/

set_option autoImplicit false

namespace ASIInterp.Dynamics18.Furnace

open ASIMath ASIMath.Dynamics ASIMath.Inquiry ASIMath.Duration
open ASIInterp.Dynamics.Furnace ASIInterp.Dynamics14.Furnace ASIInterp.Dynamics16.Furnace

noncomputable section

/-- The exact ordered log of `late`. -/
def lateLog : List (ℝ × Op) := [(1, Op.attempt), (2, Op.ignite), (6, Op.shutdown)]

theorem scan_late : Hist.logScan burnerStep false 0 15 lateLog = 4 := by
  norm_num [Hist.logScan, burnerStep, lateLog]

/-- **Every visited present of a furnace history is formed** (present law + event law, generic route). -/
theorem formed_of_visit {a c : ℝ} {x y : Pres} (h : Hist fur Ev a c x y) {t : ℝ} {v : Pres} (hv : h.Visits t v) :
    Formed v :=
  Hist.visits_formed (D := fur) (fun _ _ _ hE => ev_formed hE) h hv

/-- **Duration on the record fiber, from the laws.**  Every case of `M` whose exact log is `lateLog` fires exactly
`4` over `[0, 15]`. -/
theorem trace_time (h : RCase) (hadm : M.Adm h) (hl : h.ops = lateLog) : h.hist.TimeIn Firing 0 15 4 := by
  -- start present: fixed by the model (`s0`, burner off)
  have hstart : (fun v : Pres => v.burner) h.start = false := by
    rw [show h.start = s0 from hadm]; rfl
  -- segment law: the burner is constant on every segment (`fur.L` includes `ConstOn id`)
  have hS : h.hist.SegConstB (fun v : Pres => v.burner) := segConstB_fur _ h.hist
  -- event law: the burner after a typed step is `burnerStep` of the burner before
  have hE : ∀ o u w, Ev o u w → (fun v : Pres => v.burner) w = burnerStep o ((fun v : Pres => v.burner) u) :=
    burner_law
  -- generic duration premise with the exact log
  exact (Hist.timeIn_of_log (fun v : Pres => v.burner) burnerStep hE h.hist hS hstart hl).of_eq scan_late

/-- **The traced check, start to answer.**  Laws → witness → record → duration → status. -/
theorem late_trace :
    (∀ t v, late.hist.Visits t v → Formed v) ∧
    late.hist.SegConstB (fun v : Pres => v.burner) ∧
    M.Adm late ∧ late.ops = lateLog ∧
    late.hist.TimeIn Firing 0 15 4 ∧
    DeterminedTrue M (fun h => h.ops = lateLog) (firedAtLeast 4) :=
  ⟨fun _ _ hv => formed_of_visit late.hist hv, segConstB_fur _ late.hist, late_adm, rfl,
    trace_time late late_adm rfl,
    DeterminedTrue.intro late late_adm rfl fun h ha hl => (trace_time h ha hl).atLeast_iff.2 le_rfl⟩

/-! ## Same-stamp order: `11` against `0` under the order-erasing record -/

theorem scan_relThenFire :
    Hist.logScan burnerStep false 0 15 [(4, Op.callOff), (4, Op.callOn), (4, Op.attempt), (4, Op.ignite)] = 11 := by
  norm_num [Hist.logScan, burnerStep]

theorem scan_fireThenRel :
    Hist.logScan burnerStep false 0 15 [(4, Op.attempt), (4, Op.ignite), (4, Op.callOff), (4, Op.callOn)] = 0 := by
  norm_num [Hist.logScan, burnerStep]

/-- The exact-log route on any case of `M` (start burner off). -/
theorem time_of_log (h : RCase) (hadm : M.Adm h) {l : List (ℝ × Op)} (hl : h.ops = l) :
    h.hist.TimeIn Firing 0 15 (Hist.logScan burnerStep false 0 15 l) := by
  have hstart : (fun v : Pres => v.burner) h.start = false := by
    rw [show h.start = s0 from hadm]; rfl
  exact Hist.timeIn_of_log (fun v : Pres => v.burner) burnerStep burner_law h.hist (segConstB_fur _ h.hist) hstart hl

theorem eleven : relThenFire.hist.TimeIn Firing 0 15 11 :=
  (time_of_log relThenFire relThenFire_adm relThenFire_ops).of_eq scan_relThenFire

theorem zero : fireThenRel.hist.TimeIn Firing 0 15 0 :=
  (time_of_log fireThenRel fireThenRel_adm fireThenRel_ops).of_eq scan_fireThenRel

/-- **The order-erasing record leaves "fired at least `1`" mixed** (`11` against `0`). -/
theorem order_erasing_mixed :
    Mixed M (logUpToOrder [(4, Op.attempt), (4, Op.ignite), (4, Op.callOff), (4, Op.callOn)]) (firedAtLeast 1) := by
  refine Mixed.intro relThenFire fireThenRel relThenFire_adm ?_ (eleven.atLeast_iff.2 (by norm_num))
    fireThenRel_adm ?_ ?_
  · show relThenFire.ops.Perm _
    rw [relThenFire_ops]
    exact List.perm_append_comm (l₁ := [((4 : ℝ), Op.callOff), (4, Op.callOn)])
      (l₂ := [((4 : ℝ), Op.attempt), (4, Op.ignite)])
  · show fireThenRel.ops.Perm _
    rw [fireThenRel_ops]
  · intro hq
    have := zero.atLeast_iff.1 hq
    norm_num at this

/-- **And the exact ordered log decides it**, on each fiber. -/
theorem ordered_log_decides :
    DeterminedTrue M (fun h => h.ops = [(4, Op.callOff), (4, Op.callOn), (4, Op.attempt), (4, Op.ignite)])
      (firedAtLeast 1) ∧
    DeterminedFalse M (fun h => h.ops = [(4, Op.attempt), (4, Op.ignite), (4, Op.callOff), (4, Op.callOn)])
      (firedAtLeast 1) :=
  ⟨DeterminedTrue.intro relThenFire relThenFire_adm relThenFire_ops fun h ha hl =>
      ((time_of_log h ha hl).of_eq scan_relThenFire).atLeast_iff.2 (by norm_num),
    DeterminedFalse.intro fireThenRel fireThenRel_adm fireThenRel_ops fun h ha hl hq => by
      have := ((time_of_log h ha hl).of_eq scan_fireThenRel).atLeast_iff.1 hq
      norm_num at this⟩

/-- The recovered statements are the retained ones (independent proofs, same propositions). -/
theorem recovered_equals_retained :
    (late.hist.TimeIn Firing 0 15 4 ∧ relThenFire.hist.TimeIn Firing 0 15 11 ∧ fireThenRel.hist.TimeIn Firing 0 15 0)
    ∧ (late.hist.TimeIn Firing 0 15 4 ∧ relThenFire.hist.TimeIn Firing 0 15 11 ∧
      fireThenRel.hist.TimeIn Firing 0 15 0) :=
  ⟨⟨trace_time late late_adm rfl, eleven, zero⟩,
    ⟨late_firing, (ASIInterp.Dynamics17.Furnace.order_eleven_zero).1, (ASIInterp.Dynamics17.Furnace.order_eleven_zero).2.1⟩⟩

end

end ASIInterp.Dynamics18.Furnace
