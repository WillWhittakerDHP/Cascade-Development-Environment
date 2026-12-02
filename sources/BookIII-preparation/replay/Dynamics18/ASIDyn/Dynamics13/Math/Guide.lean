import ASIDyn.Dynamics13.Math.Finite
import ASIDyn.Dynamics13.Math.History
import ASIMath.Context

/-!
# ASIDyn.Dynamics13.Math.Guide — how to use the interface, on two neutral toys

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics13 construction.  A usage guide.  The two toys are not among the commission's cases.

## The routine

1. **Declare the model.**  Choose the type `C` of cases and write `M : Model C` (its `Adm`).  For histories use
   `segModel`, `histModel`, `histModelFrom` or `endpointModel` (file `History`), or `Model.prod` and
   `Model.restrict` to pair and to connect.
2. **Enter the observations.**  Build each one as an `Obs C`: `Probe.reports` for a reading with subject, stamp and
   resolution, `Obs.reading` for a bare readout, the `HistCase` observations for histories.  Conjoin with `Obs.and`
   or `Obs.all`.
3. **Pose the question.**  A fixed `φ : C → Prop`.
4. **Apply a rule.**  One of
   * `Impossible.intro` — refute every admissible compatible case;
   * `DeterminedTrue.intro` / `DeterminedFalse.intro` — exhibit one admissible compatible case and prove the answer
     on all of them;
   * `Mixed.intro` — exhibit two admissible compatible cases with opposite answers;
   * on a `Fintype` with decidable predicates, `verdict` with `verdict_finding`.
   Wrap as a `Finding` if a tag is wanted.  `Finding.unique` then says no other tag is correct.
5. **If a premise is missing**, say so with a `Pending`: `DeterminedTrue.pending c hc ho` holds the surviving case
   and names the missing universal proof; `Pending.close` finishes when it is supplied.
   If what is missing is an observation, name it with `Settles M o ρ φ`: a reading of `ρ` added to `o` leaves no
   mixed fiber.  If the question is "is there a compatible case at all", the answers are `Feasible M o` and
   `Impossible M o`; on a model with no case (`Model.Vacant`) every record is impossible, so say which it is.
6. **Change the input** and reuse: `Mixed.weaken`, `DeterminedTrue.refine`, `Impossible.mono`, or start again at 4.
   To move between case types (history to endpoints, joint to pair) use an explicit map with `Mixed.push`,
   `DeterminedTrue.pull`, `Impossible.pull`, `Feasible.push`, and `Probe.comap` for the readings.

## Practical notes

* The subject and stamp of a `Probe` are labels: no rule reads them.  `At t V` with `At.probe` makes the stamps of
  the readings of one present agree by construction, and that is all it does (`At.probe_reports_reindex`).  Two
  readings are "of the same present" because they read one case.  A record spanning two instants needs a case type
  that holds both: a pair of presents or a history.
* For the computed `verdict`, the case type needs a `Fintype` instance and the model, record and question need
  `DecidablePred` instances.  `deriving Fintype` is not available in this pinned build closure; write the instance
  by hand (a `Finset` of the cases and a proof that it is complete) or use a `Fin n`-indexed type.  Declare records
  with `abbrev` (or supply the instance) so the decidability instances of `Obs.and`, `Obs.reading` and
  `Probe.reports` are found.
* A sample of a history at an instant (`HistCase.sample`) is an observation, not a `Probe`: at an event instant
  the history visits more than one present, so two different sample readings at one instant need not conflict.

## Toy 1 — a two-bit register (static, finite)

Cases: `Fin 4`, all admissible.  Probes: the low bit and the high bit.  Question: "the value is at least 2".

## Toy 2 — a tally with a tick (history)

Presents: `ℕ`.  Segments keep the tally constant.  One operation `tick` adds one.  A history over `[0, 2]` with a
tick at time `1`.
-/

set_option autoImplicit false

namespace ASIMath.Inquiry.Guide

open ASIMath ASIMath.Dynamics ASIMath.Inquiry

/-! ## Toy 1 -/

/-- Step 1: the model.  Every value of the register is admissible. -/
def reg : Model (Fin 4) := ⟨fun _ => True⟩

instance : DecidablePred reg.Adm := fun _ => inferInstanceAs (Decidable True)

/-- Step 2: two probes, each with a subject, no time in the case data, and a one-bit resolution. -/
def lowBit : Probe (Fin 4) String Unit (Fin 4) ℕ := ⟨"register", Stamp.untimed, id, fun c => c.val % 2⟩

def highBit : Probe (Fin 4) String Unit (Fin 4) ℕ := ⟨"register", Stamp.untimed, id, fun c => c.val / 2⟩

/-- Step 3: the question. -/
def atLeastTwo (c : Fin 4) : Prop := 2 ≤ c.val

instance : DecidablePred atLeastTwo := fun c => inferInstanceAs (Decidable (2 ≤ c.val))

/-- Step 4, mixed: the low bit `0` leaves `0` and `2`. -/
theorem low_only_mixed : Mixed reg (lowBit.reports 0) atLeastTwo :=
  Mixed.intro (2 : Fin 4) (0 : Fin 4) trivial rfl (by decide) trivial rfl (by decide)

/-- Step 4, determined: adding the high bit `1` leaves `2` only. -/
theorem both_determined : DeterminedTrue reg ((lowBit.reports 0).and (highBit.reports 1)) atLeastTwo :=
  DeterminedTrue.intro (2 : Fin 4) trivial ⟨rfl, rfl⟩ (by decide)

/-- Step 4, impossible: two different reports of one probe. -/
theorem conflict_impossible : Impossible reg ((lowBit.reports 0).and (lowBit.reports 1)) :=
  impossible_of_conflicting_reports reg lowBit (by decide)

/-- Step 4, by computation: the same three findings from the finite search. -/
theorem computed :
    verdict reg (lowBit.reports 0) atLeastTwo = Verdict.mixed ∧
      verdict reg ((lowBit.reports 0).and (highBit.reports 1)) atLeastTwo = Verdict.yes ∧
      verdict reg ((lowBit.reports 0).and (lowBit.reports 1)) atLeastTwo = Verdict.impossible := by
  decide

/-- The computed tag as a proof-bearing finding (`verdict_finding`). -/
theorem computed_finding : Finding reg (lowBit.reports 0) atLeastTwo Verdict.mixed := by
  have h := verdict_finding reg (lowBit.reports 0) atLeastTwo
  rwa [computed.1] at h

/-- The tag is unique: the low bit alone is not determined true. -/
theorem low_only_not_determined : ¬ DeterminedTrue reg (lowBit.reports 0) atLeastTwo :=
  fun h => absurd ((Finding.yes h).unique (Finding.mixed low_only_mixed)) (by decide)

/-- Step 5: with only the case `2` in hand, the determined-true rule is pending; its missing premise is the
universal proof on the fiber. -/
def low_only_pending : Pending (DeterminedTrue reg (lowBit.reports 0) atLeastTwo) :=
  DeterminedTrue.pending (2 : Fin 4) trivial rfl

/-- The missing premise of that rule is false here (the case `0` refutes it), so this rule cannot fire. -/
theorem low_only_pending_refuted : ¬ low_only_pending.Missing :=
  fun h => absurd (h (0 : Fin 4) trivial rfl) (by decide)

/-- Step 5, a missing observation named: on the low-bit record, a reading of the high bit settles the question. -/
theorem high_settles : Settles reg (lowBit.reports 0) highBit.value atLeastTwo := by
  rintro b ⟨⟨c₁, ⟨-, -, h₁⟩, p₁⟩, ⟨c₂, ⟨-, -, h₂⟩, p₂⟩⟩
  have e₁ : c₁.val / 2 = b := h₁
  have e₂ : c₂.val / 2 = b := h₂
  have q₁ : 2 ≤ c₁.val := p₁
  have q₂ : ¬ 2 ≤ c₂.val := p₂
  omega

/-- Existence: the low-bit record is feasible; this is not a finding about the question. -/
theorem low_only_feasible : Feasible reg (lowBit.reports 0) := low_only_mixed.feasible

/-- A reading of one present at a declared instant: the case type fixes the instant and the probe's stamp is it. -/
def lowBitNow : Probe (At (0 : ℕ) (Fin 4)) String ℕ (Fin 4) ℕ := At.probe "register" id fun c => c.val % 2

theorem lowBitNow_stamp : lowBitNow.stamp = Stamp.at 0 := rfl

/-- Records across cases: the low bit conflates `2` and `0` on the question, so it does not determine it. -/
theorem low_conflates : Cascade.Determination.Conflates reg.family lowBit.value atLeastTwo :=
  low_only_mixed.conflates

/-! ## Toy 2 -/

/-- The one operation. -/
inductive TOp : Type
  | tick
  deriving DecidableEq

/-- Typed steps: a tick adds one. -/
def TEv : TOp → ℕ → ℕ → Prop := fun _ x y => y = x + 1

/-- Step 1: the dynamics.  Every tally is formed; a segment keeps the tally; an event is a tick. -/
def tally : Dyn ℕ ℕ :=
  Dyn.ofFormation (fun _ => True) (ConstOn (fun x : ℕ => x)) (fun x y => y = x + 1)
    (fun a x _ => constOn_unit _ a x) (fun _ => ⟨trivial, trivial⟩)

theorem tEv_event : ∀ o x y, TEv o x y → tally.E x y := fun _ _ _ h => h

/-- A constant behaviour is an admissible segment. -/
theorem const_adm (a b n : ℕ) : tally.L.Adm a b (fun _ => n) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => rfl⟩

/-- An actual history: tally `0` on `[0, 1]`, a tick at `1`, tally `1` on `[1, 2]`. -/
def oneTick : HistCase tally TEv 0 2 :=
  ⟨0, 1,
    Hist.seg (fun _ => 0) (by decide) (const_adm 0 1 0) rfl
      (Hist.evt TOp.tick (rfl : TEv TOp.tick 0 1)
        (Hist.seg (fun _ => 1) (by decide) (const_adm 1 2 1) rfl (Hist.done 2 1 trivial)))⟩

/-- An actual history with no tick: tally `0` on `[0, 2]`. -/
def noTick : HistCase tally TEv 0 2 :=
  ⟨0, 0, Hist.seg (fun _ => 0) (by decide) (const_adm 0 2 0) rfl (Hist.done 2 0 trivial)⟩

theorem oneTick_ops : oneTick.ops = [(1, TOp.tick)] := rfl

theorem noTick_ops : noTick.ops = [] := rfl

/-- Step 3: an event question. -/
def ticked : HistCase tally TEv 0 2 → Prop := HistCase.occurs fun _ o => o = TOp.tick

/-- Step 2 and 4: with the start reading alone, both histories survive and the question is mixed. -/
theorem start_only_mixed :
    Mixed (histModel tally TEv 0 2) ((HistCase.startProbe "tally" id id).reports 0) ticked :=
  Mixed.intro oneTick noTick trivial rfl ⟨(1, TOp.tick), List.mem_cons_self, rfl⟩ trivial rfl
    (fun ⟨_, he, _⟩ => absurd he List.not_mem_nil)

/-- A complete log settles it (rule `determinedTrue_of_log`). -/
theorem log_determined :
    DeterminedTrue (histModel tally TEv 0 2) (HistCase.log [(1, TOp.tick)]) ticked :=
  determinedTrue_of_log oneTick trivial rfl ⟨(1, TOp.tick), List.mem_cons_self, rfl⟩

/-- The actual history is a run between its endpoints (the explicit map to endpoint cases). -/
theorem oneTick_run : Run tally 0 2 0 1 := oneTick.endpoints_adm tEv_event

/-- Its retained word is an attainable future from its start (Dynamics07's `attain`), at the full key. -/
theorem oneTick_attainable :
    (oneTick.hist.word id, (1 : ℕ)) ∈
      RecordBridge.attain tally TEv id 0 2 (fun _ => True) 0 :=
  oneTick.hist.mem_attain id _ trivial

/-- Both histories start at `0`, so the attainable set of the start is the same for both: it does not say which
one happened. -/
theorem attain_does_not_answer :
    Cascade.Determination.Conflates (histModelFrom tally TEv 0 2 (fun x => x = 0)).family
      (fun h : HistCase tally TEv 0 2 => RecordBridge.attain tally TEv id 0 2 (fun _ => True) h.start)
      ticked :=
  attain_conflates _ 0 (o := Obs.none)
    (Mixed.intro oneTick noTick rfl trivial ⟨(1, TOp.tick), List.mem_cons_self, rfl⟩ rfl trivial
      (fun ⟨_, he, _⟩ => absurd he List.not_mem_nil))

end ASIMath.Inquiry.Guide
