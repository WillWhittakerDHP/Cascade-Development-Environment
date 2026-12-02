import BookIII.Records.Forgetting
import BookIII.Furnace.Bucket

/-!
# BookIII.Records.Recorder — a recorder separate from the history: three orders

In the Dynamics sources the "log" of a history is the history's own list of timed operations, so the order in
which entries are written, the order of occurrences at one clock reading and the order of their stamps cannot
come apart.  Here a **record** is separate data: a list of entries in the order written, each with the valid
time it reports, the operation, and the time it was recorded.

Three orders, with operational meanings:
* **valid time** — `Entry.valid`: when the occurrence is said to have happened;
* **record-entry order** — position in the list, and `Entry.recorded`: when the entry was admitted;
* **order at one clock** — the order of the history's own occurrences sharing a stamp; a record carries it only
  if the recorder is `Exact` (or otherwise known to write ties in order).

Results, on the furnace family:
* `exact_record_suffices`: an exact record determines the firing time (the source's exact-log theorem, now
  with its recorder hypothesis explicit).
* **Delayed entries** `delayed_record_two_histories`, `delayed_record_field`: one record — sound, complete with
  multiplicity, every entry recorded after its valid time, written in increasing record time — is a record of
  both histories at clock `4`; on it the firing time is `11` or `0`.  Record-entry order is not order at a
  clock.
* **Omission** `omission_leaves_open`: a sound record that omits entries is compatible with firing `0` and
  with firing `11`; silence is not evidence.
* **Record time against valid time** `knownBy_grows`, `known_at_six_open`, `known_at_eight_exact`: what a
  record shows as of record time `τ` grows with `τ`; as of record time `6` the same exact record leaves the
  firing time open, and as of `8` it settles it — for the same valid time `4`.
-/

set_option autoImplicit false

namespace Cascade.Record

open ASIMath ASIMath.Inquiry ASIMath.Duration Cascade.Answer Cascade.Family
open ASIInterp.Dynamics.Furnace ASIInterp.Dynamics14.Furnace ASIInterp.Dynamics16.Furnace
open Cascade.History.Furnace Cascade.Record.Furnace

/-- **An entry of a record**: the valid time it reports, the operation, and when it was recorded. -/
structure Entry where
  valid : ℝ
  op : Op
  recorded : ℝ

/-- **A record**: entries in the order they were written. -/
abbrev Rec := List Entry

/-- What the record says occurred, in written order. -/
def claims (ρ : Rec) : List (ℝ × Op) := ρ.map fun e => (e.valid, e.op)

/-- Every entry reports an occurrence of the history. -/
def Sound (ρ : Rec) (h : RCase) : Prop := ∀ c ∈ claims ρ, c ∈ h.ops

/-- The record has the history's occurrences, with multiplicity (in some order). -/
def CompleteWithMultiplicity (ρ : Rec) (h : RCase) : Prop := (claims ρ).Perm h.ops

/-- The record's written order is the history's own order: the "exact log" of the Dynamics sources. -/
def Exact (ρ : Rec) (h : RCase) : Prop := claims ρ = h.ops

/-- No entry is recorded before the time it reports, and entries are written in increasing record time. -/
def Timely (ρ : Rec) : Prop := (∀ e ∈ ρ, e.valid ≤ e.recorded) ∧ ρ.Pairwise fun e e' => e.recorded ≤ e'.recorded

/-- **An exact record determines the firing time**, on the family. -/
theorem exact_record_suffices {ρ : Rec} {h : RCase} (hh : h ∈ family) (hρ : Exact ρ h) :
    firingTime h = Hist.logScan burnerStep false 0 15 (claims ρ) := by
  rw [firingTime_eq_scan hh, hρ]

/-! ## Delayed entries -/

/-- Four entries, all reporting valid time `4`, written at record times `5, 6, 7, 8`: attempt, ignite,
callOff, callOn. -/
def delayed : Rec := [⟨4, Op.attempt, 5⟩, ⟨4, Op.ignite, 6⟩, ⟨4, Op.callOff, 7⟩, ⟨4, Op.callOn, 8⟩]

theorem delayed_timely : Timely delayed := by
  refine ⟨fun e he => ?_, ?_⟩
  · simp only [delayed, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> norm_num
  · simp only [delayed, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    norm_num

/-- **One timely, sound and complete record of two histories.**  The record `delayed` is exact for the
fire-then-release history; for the release-then-fire history it is sound, complete with multiplicity and
timely — only its written order is not the order at clock `4`. -/
theorem delayed_record_two_histories :
    Exact delayed fireThenRel ∧ Sound delayed relThenFire ∧ CompleteWithMultiplicity delayed relThenFire ∧
      ¬ Exact delayed relThenFire := by
  have hperm : (claims delayed).Perm relThenFire.ops :=
    List.perm_append_comm (l₁ := [((4 : ℝ), Op.attempt), (4, Op.ignite)])
      (l₂ := [((4 : ℝ), Op.callOff), (4, Op.callOn)])
  refine ⟨rfl, fun c hc => hperm.subset hc, hperm, fun e => ?_⟩
  have : (claims delayed).map Prod.snd = relThenFire.ops.map Prod.snd := congrArg _ e
  exact absurd this (by decide)

/-- **On a record that is sound, complete and timely but not known to be exact, the firing time is open.** -/
theorem delayed_record_field :
    Field (restrict family fun h => Sound delayed h ∧ CompleteWithMultiplicity delayed h) firingTime = {11, 0} := by
  have key : (restrict family fun h => Sound delayed h ∧ CompleteWithMultiplicity delayed h) = atFour := by
    ext h
    constructor
    · rintro ⟨hf, -, hc⟩
      exact ⟨hf, Multiset.coe_eq_coe.2 (hc.symm.trans
        (List.perm_append_comm (l₁ := [((4 : ℝ), Op.attempt), (4, Op.ignite)])
          (l₂ := [((4 : ℝ), Op.callOff), (4, Op.callOn)])))⟩
    · rintro ⟨hf, hrec⟩
      have hp : h.ops.Perm (bucketAt 4) := Multiset.coe_eq_coe.1 hrec
      have hc : (claims delayed).Perm h.ops :=
        (List.perm_append_comm (l₁ := [((4 : ℝ), Op.attempt), (4, Op.ignite)])
          (l₂ := [((4 : ℝ), Op.callOff), (4, Op.callOn)])).trans hp.symm
      exact ⟨hf, fun c hcm => hc.subset hcm, hc⟩
  rw [key, field_at_four]

/-! ## Omission -/

/-- A record with two entries: attempt and ignite at valid time `4`. -/
def partialRec : Rec := [⟨4, Op.attempt, 4⟩, ⟨4, Op.ignite, 4⟩]

/-- **Silence is not evidence.**  The two-entry record is sound for the fire-then-release history (which also
released and restored the call, firing `0`) and exact for the history that only attempted and ignited at `4`
(firing `11`). -/
theorem omission_leaves_open :
    Sound partialRec fireThenRel ∧ firingTime fireThenRel = 0 ∧
      Exact partialRec (igniteAt 4 (by norm_num) (by norm_num)) ∧
      firingTime (igniteAt 4 (by norm_num) (by norm_num)) = 11 := by
  refine ⟨fun c hc => ?_, dur_eq fireThenRel_firing, rfl, by rw [igniteAt_firing]; norm_num⟩
  have hc' : c = (4, Op.attempt) ∨ c = (4, Op.ignite) := by simpa [claims, partialRec] using hc
  show c ∈ fireThenRel.hist.ops
  rw [show fireThenRel.hist.ops = _ from fireThenRel_ops]
  rcases hc' with rfl | rfl <;> simp

/-! ## Record time against valid time -/

/-- What the record shows as of record time `τ`. -/
noncomputable def knownBy (τ : ℝ) (ρ : Rec) : Rec := ρ.filter fun e => decide (e.recorded ≤ τ)

/-- What is known grows with record time. -/
theorem knownBy_grows {τ τ' : ℝ} (h : τ ≤ τ') (ρ : Rec) : (knownBy τ ρ).Sublist (knownBy τ' ρ) := by
  unfold knownBy
  induction ρ with
  | nil => exact List.Sublist.slnil
  | cons e ρ ih =>
    by_cases h1 : e.recorded ≤ τ
    · rw [List.filter_cons_of_pos (by simpa using h1), List.filter_cons_of_pos (by simpa using le_trans h1 h)]
      exact ih.cons₂ e
    · rw [List.filter_cons_of_neg (by simpa using h1)]
      by_cases h2 : e.recorded ≤ τ'
      · rw [List.filter_cons_of_pos (by simpa using h2)]
        exact ih.cons e
      · rw [List.filter_cons_of_neg (by simpa using h2)]
        exact ih

/-- As of record time `6` the delayed record shows two of its four entries, all about valid time `4`. -/
theorem known_at_six : claims (knownBy 6 delayed) = [(4, Op.attempt), (4, Op.ignite)] := by
  norm_num [knownBy, delayed, claims, List.filter]

/-- **As of record time `6` the firing time is open** even granting that everything shown is sound: the record
then shown is `partialRec`'s claims. -/
theorem known_at_six_open :
    claims (knownBy 6 delayed) = claims partialRec ∧ Sound partialRec fireThenRel ∧
      Exact partialRec (igniteAt 4 (by norm_num) (by norm_num)) :=
  ⟨known_at_six.trans rfl, omission_leaves_open.1, omission_leaves_open.2.2.1⟩

/-- **As of record time `8` the whole record is shown**, and if it is exact the firing time is `0`. -/
theorem known_at_eight_exact : knownBy 8 delayed = delayed ∧ ∀ h ∈ family, Exact delayed h → firingTime h = 0 := by
  refine ⟨by norm_num [knownBy, delayed, List.filter], fun h hh he => ?_⟩
  rw [exact_record_suffices hh he]
  norm_num [claims, delayed, Hist.logScan, burnerStep]

end Cascade.Record
