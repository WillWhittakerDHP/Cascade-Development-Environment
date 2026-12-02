import ASIDyn.Dynamics13.Math.Inquiry
import ASIDyn.Dynamics13.Math.History
import ASIMath.TimedInput.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ASIDyn.Dynamics13.Interp.Interval — two tracks with an equality connector

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics13 interpretation case.  It uses the common interface (`Inquiry`, `History`) and the inherited interval
and joint mathematics (`ILaw`, `Dyn`, `Run`, `pairDyn`, `pair_run_proj`).

## The case

Two event-free tracks with real presents, every present formed.  Time is `ℝ`; the span is `[0, 1]`.
In an admissible segment of a track the increment from `s` to `t` is `g t - g s` (`incLaw g`, `track g`).
Track 1 has `g = lin` (`t ↦ t`).  Track 2 has `g = cube` (`t ↦ t ^ 3`); in the changed case it has `g = lin`.
The joint law is the inherited `pairDyn` with the connector "the two readings are equal", required at every
instant of every joint segment (`joint g₁ g₂`).  Both tracks are recorded at `0` at time `0` and `1` at time `1`.

## Models (all through the interface)

| model | cases | what a case retains |
|---|---|---|
| `localModel g` | `SegCase (track g).L 0 1` | one track's whole profile on `[0, 1]` |
| `pairedModel g₁ g₂` | pairs of local cases (`Model.prod`) | two separate profiles, no condition between them |
| `connectedModel g₁ g₂` | the same pairs, `Model.restrict EqThroughout` | pairs equal throughout `[0, 1]` |
| `jointSegModel g₁ g₂` | `SegCase (joint g₁ g₂).L 0 1` | one lawful joint profile |
| `jointHistModel g₁ g₂` | `HistCase (joint g₁ g₂) noEv 0 1` | a chain of lawful joint segments, no operation |
| `jointEndModel g₁ g₂` | `endpointModel (joint g₁ g₂) 0 1` | start and stop pair of a joint run, nothing inside |
| `sepEndModel g₁ g₂` | `Model.prod` of the two component `endpointModel`s | two separate endpoint pairs |

Explicit maps: `split` (joint profile → pair of profiles) with `merge` as its section on connected pairs;
`SegCase.endpoints` and `HistCase.endpoints` (profile or history → endpoint pair); `regroup` (joint endpoint pair
↔ pair of component endpoint pairs, `regroup_adm` from the inherited `pair_run_proj`).

## Questions

* `EqThroughout` on a pair of separate local histories: the readings agree at every instant of `[0, 1]`.  This is
  the connector, asked as a question before it is imposed.
* `FromJoint g₁ g₂` on a pair of component endpoint cases: is it the endpoint pair of one lawful joint run?
* `OnLine` (changed case): both tracks read `t` at every instant `t` of `[0, 1]`.

## Rules used

Interface: `DeterminedTrue.intro`, `DeterminedFalse.intro`, `Mixed.intro`, `Feasible.intro`,
`DeterminedFalse.impossible_restrict`, `DeterminedTrue.feasible_restrict`, `Impossible.pull`, `Feasible.push`,
`DeterminedTrue.pull`, `Impossible.of_vacant`, `Model.Vacant`, `Probe.comap`, `Mixed.not_determines`,
`DeterminedFalse.feasible`, `Feasible.not_impossible`, `Hist.maintains`, `Hist.visits_exists`.  No rule is local
to this file.

## Findings, each with its controlling declaration

Original laws (`lin`, `cube`).

| finding | statement | rule | controlled by |
|---|---|---|---|
| `orig_paired` | separate histories, endpoint record: `EqThroughout` determined false | `DeterminedFalse.intro` | survivor `origWitness` (`t`, `t ^ 3`); `orig_not_eq` |
| `orig_paired_norecord` | the same with no record | `DeterminedFalse.intro` | `orig_not_eq` |
| `orig_paired_feasible` | separate histories exist under the record | `DeterminedFalse.feasible` | `origWitness`, `origWitness_record` |
| `orig_mid` | separate histories read `1/2` and `1/8` at the instant `1/2` | `DeterminedTrue.intro` | `orig_mid_values` (`seg_value`, `lin_half`, `cube_half`, start readings) |
| `orig_connected` | connected pairs: endpoint record impossible | `DeterminedFalse.impossible_restrict` | `orig_paired` |
| `orig_connected_empty` | the connected family is `Vacant` | — | `orig_not_eq` |
| `orig_connected_any` | connected pairs: every record impossible | `Impossible.of_vacant` | `orig_connected_empty` |
| `orig_jointSeg` | lawful joint profiles: endpoint record impossible | `Impossible.pull split` | `orig_connected`, `split_connected` |
| `orig_jointSeg_empty`, `orig_jointSeg_any` | that model is `Vacant`; every record impossible | `Impossible.of_vacant` | `orig_connected_empty`, `split_connected` |
| `orig_jointEnd_empty` | no lawful joint run over `[0, 1]`: the endpoint model is `Vacant` | — | `joint_run_increments` at `1/2`, `lin_half`, `cube_half` |
| `orig_jointEnd` | joint endpoint cases: endpoint record impossible | `Impossible.of_vacant` | `orig_jointEnd_empty` |
| `orig_jointHist` | lawful joint histories: endpoint record impossible | `Impossible.pull HistCase.endpoints` | `orig_jointEnd`, `hist_to_end` |
| `orig_jointHist_empty`, `orig_jointHist_any` | that model is `Vacant`; every record impossible | `Impossible.of_vacant` | `orig_jointEnd_empty`, `HistCase.endpoints_adm` |
| `orig_sep` | separate endpoint cases, endpoint record: `FromJoint` determined false | `DeterminedFalse.intro` | survivor `((0,1),(0,1))` (`orig_sep_adm`); `orig_jointEnd_empty` |
| `orig_sep_feasible` | separate component runs exist under the record | `DeterminedFalse.feasible` | `orig_sep_adm` |
| `any_interior_instant` | a pair equal at `0` differs at every instant `t` with `0 < t < 1` | — | `seg_value`, `lin_inc`, `cube_inc`, `cube_ne_self` |
| `stop_redundant_orig` | a pair with the start readings has the stop readings | — | `seg_value`, `lin_full`, `cube_full` |

The controlling refutation is `orig_not_eq`: no pair of local histories is equal throughout, whatever it reads.
It reads the two increment laws on `[0, t]` and the connector at the two instants `0` and `t`, for one interior
instant `t`.  The proofs take `t = 1/2` (`lin_half`, `cube_half`: increments `1/2` and `1/8`).  The instant `1/2`
is a choice: every instant with `0 < t < 1` refutes equality (`any_interior_instant`).  No reading of the record
is used.  The lawful joint models are `Vacant`, so their impossible findings are about the model and say nothing
special about this record.

Changed law (`lin`, `lin`).

| finding | statement | rule | controlled by |
|---|---|---|---|
| `changed_paired` | separate histories, endpoint record: `EqThroughout` determined true | `DeterminedTrue.intro` | survivor `changedWitness` (`t`, `t`); `changed_line` (start readings and both laws), `eq_of_line` |
| `changed_paired_norecord` | with no record `EqThroughout` is mixed | `Mixed.intro` | `changedWitness`; `shifted` (`t + 1`), `shifted_not_eq` |
| `changed_connected_feasible` | a connected pair exists under the record | `DeterminedTrue.feasible_restrict` | `changed_paired` |
| `changed_connected` | connected pairs, endpoint record: `OnLine` determined true | `DeterminedTrue.intro` | `changedWitness`, `changed_line` |
| `changed_jointSeg` | lawful joint profiles, endpoint record: on the line | `DeterminedTrue.pull split` | `changed_connected`; witness `diag` |
| `changed_joint_feasible` | a lawful joint profile exists under the record | `Feasible.intro` | witness `diag` (`t ↦ (t, t)`), `diag_record` |
| `changed_joint_not_impossible` | the record is not impossible | `Feasible.not_impossible` | `changed_joint_feasible` |
| `diag_run` | a lawful joint run from `(0,0)` to `(1,1)` | interface `SegCase.run` | `diag` |
| `changed_sep` | separate endpoint cases, endpoint record: `FromJoint` determined true | `DeterminedTrue.intro` | `diag_run` |
| `changed_jointHist` | lawful joint histories, endpoint record: every visited present on the line | `DeterminedTrue.intro`, `Hist.maintains` | witness `diagHist`; `line_seg` |
| `changed_jointHist_feasible` | a lawful joint history exists under the record | `Feasible.intro` | witness `diagHist` (no operation: `diagHist_ops`) |
| `changed_jointEnd_feasible` | a lawful joint endpoint case exists under the record | `Feasible.push HistCase.endpoints` | `changed_jointHist_feasible`, `hist_to_end` |
| `changed_hist_mid` | a compatible joint history reads `(1/2, 1/2)` at the instant `1/2` | `DeterminedTrue.intro`, `Hist.visits_exists` | `changed_jointHist` |
| `stop_redundant_changed` | a pair with the start readings has the stop readings | — | `lin_value` |

The second law left open.

| finding | statement | rule | controlled by |
|---|---|---|---|
| `open_mixed` | the endpoint record alone: `EqThroughout` mixed | `Mixed.intro` | yes-case `openYes` (changed pair), no-case `openNo` (original pair, `orig_not_eq`) |
| `endpoint_record_does_not_determine` | the endpoint readout does not determine `EqThroughout` | `Mixed.not_determines` | `open_mixed` |

What the endpoint record alone gives: it is component-feasible under both laws and satisfies the connector at the
two recorded instants; it does not say whether the interiors agree.

The stop readings.  Under either pair of laws the stop readings follow from the start readings
(`stop_redundant_orig`, `stop_redundant_changed`): a local history is fixed on `[0, 1]` by its start reading and
its law, and each of the laws has increment `1` over `[0, 1]`.  So `stopRecord` excludes no case once `startRecord`
holds.

## Comparison with the inherited adverse example

The inherited file `ASIMath.TimedInput.Joint` ends with `trackDyn`, `trackDyn_run` and
`hidden_independent_not_joint`.

Same.
* The component law.  `trackDyn g` has the increment condition of `IncOn g`, every present formed, no event.
  `track g` is built through `Dyn.ofFormation`, so its segment law also carries the trivial formation clause; the
  two have the same admissible segments and the same runs (`track_adm_iff_trackDyn`, `run_iff_trackDyn`).
* The joint dynamics: `pairDyn … id id` with equality (`joint_run_to_inherited`).
* The endpoint route and the chosen instant.  Both cut a joint run at `1/2` with `Run.cut_witness`, project with
  `pair_run_proj`, read each component from its start, and use that the cut witness is formed.

Different.
* The laws.  The inherited example has `t` and `t ^ 2` (`1/2` against `1/4` at the cut).  This case has `t` and
  `t ^ 3` (`1/2` against `1/8`), and the changed case `t` and `t`.
* The run increment.  The inherited `trackDyn_run` is an induction on `Run`; `run_value` here goes through
  `Run.maintains`.
* The profile route.  `orig_not_eq` works on pairs of whole local profiles with the connector as a question.
  It uses no `Run` and no cut.  The inherited example has no counterpart.
* What is said about the record.  The inherited theorem is one conjunction: each component runs from `0` to
  `1`; `0 = 0` and `1 = 1`; no joint run starts at `(0, 0)` at time `0` and ends at time `1`.  Its proof
  subtracts the start values, so it uses the start reading; the stop is left free.  Read as a finding it is
  `inherited_as_finding`: the start report `(0, 0)` is impossible for joint endpoint cases.
* What is said about an empty family.  The inherited theorem does not say the joint family is empty.  It is:
  formation of the start already gives equal start readings, so `joint_run_increments` needs no reading
  (`inherited_laws_vacant` for the inherited laws, `orig_jointEnd_empty` for this case).  Read through this
  interface, the inherited statement alone would look like a conflict with the start report; the vacancy shows it
  is a property of the two laws.
* Feasible cases.  The inherited theorem exhibits the two component runs, as `orig_sep_adm` does here.  It has
  no feasible joint case: nothing there corresponds to the changed law and its joint history `diag`.
* The inherited example does not keep model, observation and question apart, and does not state what the endpoint
  record leaves open.

Scope.  The declared family is the stated laws on `[0, 1]`.  Nothing here says a physical pair of tracks obeys them.
-/

set_option autoImplicit false

namespace ASIInterp.Dynamics13.Interval

open ASIMath ASIMath.Inquiry
open ASIMath.TimedInput (pairDyn pair_run_proj trackDyn hidden_independent_not_joint)

noncomputable section

/-! ## The increment law of a track -/

/-- On `[a, b]` the increment of `p` from `s` to `t` is `g t - g s`. -/
def IncOn (g : ℝ → ℝ) (a b : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ s t, a ≤ s → s ≤ t → t ≤ b → p t - p s = g t - g s

theorem incOn_ext {g : ℝ → ℝ} {a b : ℝ} {p q : ℝ → ℝ} (h : ∀ t, a ≤ t → t ≤ b → p t = q t)
    (hp : IncOn g a b p) : IncOn g a b q := by
  intro s t h1 h2 h3
  rw [← h s h1 (le_trans h2 h3), ← h t (le_trans h1 h2) h3]
  exact hp s t h1 h2 h3

theorem incOn_glue {g : ℝ → ℝ} {a b c : ℝ} {p : ℝ → ℝ} (h₁ : IncOn g a b p) (h₂ : IncOn g b c p) :
    IncOn g a c p := by
  intro s t h1 h2 h3
  rcases le_total t b with ht | ht
  · exact h₁ s t h1 h2 ht
  · rcases le_total b s with hs | hs
    · exact h₂ s t hs h2 h3
    · have e₁ := h₁ s b h1 hs (le_refl b)
      have e₂ := h₂ b t (le_refl b) ht h3
      linarith

theorem incOn_mono {g : ℝ → ℝ} {a b a' b' : ℝ} {p : ℝ → ℝ} (h1 : a ≤ a') (h3 : b' ≤ b)
    (hp : IncOn g a b p) : IncOn g a' b' p :=
  fun s t k1 k2 k3 => hp s t (le_trans h1 k1) k2 (le_trans k3 h3)

/-- At one instant the increment law says nothing. -/
theorem incOn_unit (g : ℝ → ℝ) (a x : ℝ) : IncOn g a a (fun _ => x) := by
  intro s t h1 h2 h3
  have e : s = t := le_antisymm h2 (le_trans h3 h1)
  subst e
  simp

/-- **The increment law** as an inherited interval law. -/
def incLaw (g : ℝ → ℝ) : ILaw ℝ ℝ where
  Adm := IncOn g
  ext := incOn_ext
  glue := fun _ _ h₁ h₂ => incOn_glue h₁ h₂
  mono := fun h1 _ h3 hp => incOn_mono h1 h3 hp

/-- **A track**: every present formed, segments obey the increment law, no event. -/
def track (g : ℝ → ℝ) : Dyn ℝ ℝ :=
  Dyn.ofFormation (fun _ => True) (incLaw g) (fun _ _ => False) (fun a x _ => incOn_unit g a x)
    (fun h => False.elim h)

theorem track_inc {g : ℝ → ℝ} {a b : ℝ} {p : ℝ → ℝ} (h : (track g).L.Adm a b p) : IncOn g a b p := h.2

theorem track_adm {g : ℝ → ℝ} {a b : ℝ} {p : ℝ → ℝ} (h : IncOn g a b p) : (track g).L.Adm a b p :=
  ⟨fun _ _ _ => trivial, h⟩

/-- **A segment is fixed by its start**: the present at `t` is the start present plus the law's increment. -/
theorem seg_value {g : ℝ → ℝ} {a b : ℝ} {p : ℝ → ℝ} (h : (track g).L.Adm a b p) {t : ℝ} (h1 : a ≤ t)
    (h2 : t ≤ b) : p t = p a + (g t - g a) := by
  have e := track_inc h a t (le_refl a) h1 h2
  linarith

/-- **A run is fixed by its start** (inherited `Run.maintains`; the event premise is vacuous). -/
theorem run_value {g : ℝ → ℝ} {a c x y : ℝ} (r : Run (track g) a c x y) : y = x + (g c - g a) := by
  refine Run.maintains (Inv := fun t v => v = x + (g t - g a)) ?_ ?_ r ?_
  · intro a' b' p hab hp h0
    have h0' : p a' = x + (g a' - g a) := h0
    have e : p b' = p a' + (g b' - g a') := seg_value hp hab (le_refl b')
    show p b' = x + (g b' - g a)
    linarith
  · exact fun h _ => False.elim h
  · show x = x + (g a - g a)
    ring

/-! ## The joint dynamics: the inherited `pairDyn` with the equality connector -/

/-- The connector: the two readings are equal. -/
def conn : ℝ → ℝ → Prop := fun x y => x = y

/-- **The joint dynamics.**  Segments are pairs of track segments over one interval, equal at every instant of
it; the only events would be track events, and there are none. -/
def joint (g₁ g₂ : ℝ → ℝ) : Dyn ℝ (ℝ × ℝ) := pairDyn (track g₁) (track g₂) id id conn

theorem joint_formed {g₁ g₂ : ℝ → ℝ} {x : ℝ × ℝ} (h : (joint g₁ g₂).Φ x) : x.1 = x.2 := h.2.2

theorem joint_no_event {g₁ g₂ : ℝ → ℝ} {x y : ℝ × ℝ} (h : (joint g₁ g₂).E x y) : False :=
  h.1.elim (fun k => k.1) (fun k => k.1)

/-- **What a joint run needs inside its span.**  Cut the run at `t` (inherited `Run.cut_witness`), project the
first part to the tracks (inherited `pair_run_proj`), and read the witness: it is formed, so its two readings
are equal, and each is fixed by the start. -/
theorem joint_run_interior {g₁ g₂ : ℝ → ℝ} {a c : ℝ} {x y : ℝ × ℝ} (r : Run (joint g₁ g₂) a c x y) {t : ℝ}
    (h1 : a ≤ t) (h2 : t ≤ c) : x.1 + (g₁ t - g₁ a) = x.2 + (g₂ t - g₂ a) := by
  obtain ⟨w, hw, r₁, -⟩ := r.cut_witness h1 h2
  have p := pair_run_proj r₁
  rw [← run_value p.1, ← run_value p.2]
  exact joint_formed hw

/-- **The two laws must give the same increments from the start of a joint run.** -/
theorem joint_run_increments {g₁ g₂ : ℝ → ℝ} {a c : ℝ} {x y : ℝ × ℝ} (r : Run (joint g₁ g₂) a c x y) {t : ℝ}
    (h1 : a ≤ t) (h2 : t ≤ c) : g₁ t - g₁ a = g₂ t - g₂ a := by
  have e := joint_run_interior r h1 h2
  have e0 : x.1 = x.2 := joint_formed r.valid.1
  linarith

/-! ## The stated laws -/

/-- Track 1, and track 2 in the changed case: increment `t - s`. -/
def lin : ℝ → ℝ := fun t => t

/-- Track 2: increment `t ^ 3 - s ^ 3`. -/
def cube : ℝ → ℝ := fun t => t ^ 3

theorem cube_zero : cube 0 = 0 := by norm_num [cube]

theorem cube_one : cube 1 = 1 := by norm_num [cube]

/-- At the chosen instant `1/2`: over `[0, 1/2]` the first law's increment is `1/2`. -/
theorem lin_half : lin (1 / 2) - lin 0 = 1 / 2 := by norm_num [lin]

/-- Over `[0, 1/2]` the cubic law's increment is `1/8`. -/
theorem cube_half : cube (1 / 2) - cube 0 = 1 / 8 := by norm_num [cube]

theorem half_mem : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num

/-- Over `[0, 1]` the first law's increment is `1`. -/
theorem lin_full : lin 1 - lin 0 = 1 := by norm_num [lin]

/-- Over `[0, 1]` the cubic law's increment is `1`. -/
theorem cube_full : cube 1 - cube 0 = 1 := by norm_num [cube]

/-- Over `[0, t]` the first law's increment is `t`. -/
theorem lin_inc (t : ℝ) : lin t - lin 0 = t := by simp [lin]

/-- Over `[0, t]` the cubic law's increment is `t ^ 3`. -/
theorem cube_inc (t : ℝ) : cube t - cube 0 = t ^ 3 := by simp [cube]

/-- Strictly inside `(0, 1)` the two increments differ. -/
theorem cube_ne_self {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : t ≠ t ^ 3 := by
  intro h
  nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) (sub_pos.2 h1), sq_nonneg t]

/-! ## Separate local histories and the paired family -/

/-- A local history of a track on `[0, 1]`: one admissible profile. -/
abbrev Local (g : ℝ → ℝ) : Type := SegCase (track g).L 0 1

/-- **The local model** of a track. -/
def localModel (g : ℝ → ℝ) : Model (Local g) := segModel (track g).L 0 1

/-- The profile `g` itself is a local history of `track g`. -/
def canon (g : ℝ → ℝ) : Local g := ⟨g, track_adm fun _ _ _ _ _ => rfl⟩

/-- A reading of one track at the instant `t` of the span, at full resolution. -/
def readAt (g : ℝ → ℝ) (name : String) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Probe (Local g) String ℝ ℝ ℝ :=
  SegCase.probeAt name t h0 h1 id id

/-- Pairs of separate local histories. -/
abbrev Paired (g₁ g₂ : ℝ → ℝ) : Type := Local g₁ × Local g₂

/-- **The paired family**: no condition between the two histories. -/
def pairedModel (g₁ g₂ : ℝ → ℝ) : Model (Paired g₁ g₂) := Model.prod (localModel g₁) (localModel g₂)

/-- **The connector as a question on paired local histories**: equal readings at every instant of `[0, 1]`. -/
def EqThroughout {g₁ g₂ : ℝ → ℝ} (c : Paired g₁ g₂) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c.1.path t = c.2.path t

/-- **The connected family**: the connector imposed on the paired family. -/
def connectedModel (g₁ g₂ : ℝ → ℝ) : Model (Paired g₁ g₂) := (pairedModel g₁ g₂).restrict EqThroughout

/-- Track 1 read at `t`, on a pair. -/
def first (g₁ g₂ : ℝ → ℝ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Probe (Paired g₁ g₂) String ℝ ℝ ℝ :=
  (readAt g₁ "track 1" t h0 h1).comap Prod.fst

/-- Track 2 read at `t`, on a pair. -/
def second (g₁ g₂ : ℝ → ℝ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Probe (Paired g₁ g₂) String ℝ ℝ ℝ :=
  (readAt g₂ "track 2" t h0 h1).comap Prod.snd

/-- Both tracks read `0` at time `0`. -/
def startRecord (g₁ g₂ : ℝ → ℝ) : Obs (Paired g₁ g₂) :=
  ((first g₁ g₂ 0 (le_refl 0) zero_le_one).reports 0).and ((second g₁ g₂ 0 (le_refl 0) zero_le_one).reports 0)

/-- Both tracks read `1` at time `1`. -/
def stopRecord (g₁ g₂ : ℝ → ℝ) : Obs (Paired g₁ g₂) :=
  ((first g₁ g₂ 1 zero_le_one (le_refl 1)).reports 1).and ((second g₁ g₂ 1 zero_le_one (le_refl 1)).reports 1)

/-- **The endpoint record.** -/
def endRecord (g₁ g₂ : ℝ → ℝ) : Obs (Paired g₁ g₂) := (startRecord g₁ g₂).and (stopRecord g₁ g₂)

theorem startRecord_iff {g₁ g₂ : ℝ → ℝ} {c : Paired g₁ g₂} :
    startRecord g₁ g₂ c ↔ c.1.path 0 = 0 ∧ c.2.path 0 = 0 := Iff.rfl

theorem stopRecord_iff {g₁ g₂ : ℝ → ℝ} {c : Paired g₁ g₂} :
    stopRecord g₁ g₂ c ↔ c.1.path 1 = 1 ∧ c.2.path 1 = 1 := Iff.rfl

/-! ## Lawful joint profiles and the map to pairs -/

/-- A lawful joint profile on `[0, 1]`. -/
abbrev JointSeg (g₁ g₂ : ℝ → ℝ) : Type := SegCase (joint g₁ g₂).L 0 1

/-- **The model of lawful joint profiles.** -/
def jointSegModel (g₁ g₂ : ℝ → ℝ) : Model (JointSeg g₁ g₂) := segModel (joint g₁ g₂).L 0 1

/-- **The explicit map**: a joint profile is a pair of local histories. -/
def split {g₁ g₂ : ℝ → ℝ} (c : JointSeg g₁ g₂) : Paired g₁ g₂ :=
  (⟨fun t => (c.path t).1, c.adm.1⟩, ⟨fun t => (c.path t).2, c.adm.2.1⟩)

/-- A pair equal throughout is a joint profile. -/
def merge {g₁ g₂ : ℝ → ℝ} (c : Paired g₁ g₂) (h : EqThroughout c) : JointSeg g₁ g₂ :=
  ⟨fun t => (c.1.path t, c.2.path t), ⟨c.1.adm, c.2.adm, h⟩⟩

theorem split_merge {g₁ g₂ : ℝ → ℝ} (c : Paired g₁ g₂) (h : EqThroughout c) : split (merge c h) = c := rfl

/-- Direction joint → pair: the image is a connected pair. -/
theorem split_connected {g₁ g₂ : ℝ → ℝ} (c : JointSeg g₁ g₂) : (connectedModel g₁ g₂).Adm (split c) :=
  ⟨⟨trivial, trivial⟩, fun t h0 h1 => c.adm.2.2 t h0 h1⟩

/-- Direction pair → joint: every connected pair is the image of a joint profile. -/
theorem split_covers {g₁ g₂ : ℝ → ℝ} (c : Paired g₁ g₂) (hc : (connectedModel g₁ g₂).Adm c) :
    ∃ j : JointSeg g₁ g₂, split j = c :=
  ⟨merge c hc.2, rfl⟩

/-- A reading of one channel of the joint profile at the instant `t`. -/
def jRead (g₁ g₂ : ℝ → ℝ) (name : String) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (ch : ℝ × ℝ → ℝ) :
    Probe (JointSeg g₁ g₂) String ℝ ℝ ℝ :=
  SegCase.probeAt name t h0 h1 ch id

def jStartRecord (g₁ g₂ : ℝ → ℝ) : Obs (JointSeg g₁ g₂) :=
  ((jRead g₁ g₂ "track 1" 0 (le_refl 0) zero_le_one Prod.fst).reports 0).and
    ((jRead g₁ g₂ "track 2" 0 (le_refl 0) zero_le_one Prod.snd).reports 0)

def jStopRecord (g₁ g₂ : ℝ → ℝ) : Obs (JointSeg g₁ g₂) :=
  ((jRead g₁ g₂ "track 1" 1 zero_le_one (le_refl 1) Prod.fst).reports 1).and
    ((jRead g₁ g₂ "track 2" 1 zero_le_one (le_refl 1) Prod.snd).reports 1)

/-- **The endpoint record on a joint profile.** -/
def jEndRecord (g₁ g₂ : ℝ → ℝ) : Obs (JointSeg g₁ g₂) := (jStartRecord g₁ g₂).and (jStopRecord g₁ g₂)

/-- The joint record is the paired record read through `split`. -/
theorem jEndRecord_iff {g₁ g₂ : ℝ → ℝ} {c : JointSeg g₁ g₂} :
    jEndRecord g₁ g₂ c ↔ endRecord g₁ g₂ (split c) := Iff.rfl

/-! ## Endpoint cases: joint runs against separate component runs -/

/-- Two pairs of reals.  As a joint endpoint case: `(start pair, stop pair)`.  As a pair of component endpoint
cases: `((start₁, stop₁), (start₂, stop₂))`. -/
abbrev Quad : Type := (ℝ × ℝ) × (ℝ × ℝ)

/-- **Endpoint cases of lawful joint runs** over `[0, 1]`.  Nothing inside the span is retained. -/
def jointEndModel (g₁ g₂ : ℝ → ℝ) : Model Quad := endpointModel (joint g₁ g₂) 0 1

/-- **Pairs of endpoint cases of separate component runs** over `[0, 1]`. -/
def sepEndModel (g₁ g₂ : ℝ → ℝ) : Model Quad :=
  Model.prod (endpointModel (track g₁) 0 1) (endpointModel (track g₂) 0 1)

/-- **The explicit map** between the two groupings (its own inverse). -/
def regroup (e : Quad) : Quad := ((e.1.1, e.2.1), (e.1.2, e.2.2))

theorem regroup_regroup (e : Quad) : regroup (regroup e) = e := rfl

/-- Direction joint → separate (inherited `pair_run_proj`): the endpoints of a lawful joint run are endpoints of
separate component runs.  The converse is the question `FromJoint`. -/
theorem regroup_adm {g₁ g₂ : ℝ → ℝ} (e : Quad) (he : (jointEndModel g₁ g₂).Adm e) :
    (sepEndModel g₁ g₂).Adm (regroup e) := by
  have r : Run (joint g₁ g₂) 0 1 e.1 e.2 := he
  exact pair_run_proj r

/-- **The question on separate endpoint cases**: do they come from one lawful joint run? -/
def FromJoint (g₁ g₂ : ℝ → ℝ) (e : Quad) : Prop := (jointEndModel g₁ g₂).Adm (regroup e)

/-- The start pair of a joint endpoint case, stamped `0`, at full resolution. -/
def epStart : Probe Quad String ℝ (ℝ × ℝ) (ℝ × ℝ) := Probe.exact "tracks 1 and 2" (Stamp.at 0) Prod.fst

/-- The stop pair of a joint endpoint case, stamped `1`. -/
def epStop : Probe Quad String ℝ (ℝ × ℝ) (ℝ × ℝ) := Probe.exact "tracks 1 and 2" (Stamp.at 1) Prod.snd

/-- **The endpoint record on joint endpoint cases.** -/
def epRecord : Obs Quad := (epStart.reports (0, 0)).and (epStop.reports (1, 1))

/-- **The endpoint record on separate endpoint cases**: the joint record read through `regroup`. -/
def sepRecord : Obs Quad := fun e => epRecord (regroup e)

theorem sepRecord_iff {e : Quad} : sepRecord e ↔ (e.1.1, e.2.1) = (0, 0) ∧ (e.1.2, e.2.2) = (1, 1) := Iff.rfl

/-- The profile `g` is a run of `track g` between its endpoint values. -/
theorem canon_run (g : ℝ → ℝ) {x y : ℝ} (hx : g 0 = x) (hy : g 1 = y) : Run (track g) 0 1 x y := by
  subst hx hy
  exact SegCase.run (D := track g) zero_le_one (canon g)

/-! ## Labelled joint histories with no operation -/

/-- No operation: the tracks are event-free. -/
def noEv : Empty → ℝ × ℝ → ℝ × ℝ → Prop := fun _ _ _ => False

theorem noEv_event {g₁ g₂ : ℝ → ℝ} : ∀ o x y, noEv o x y → (joint g₁ g₂).E x y := fun _ _ _ h => False.elim h

/-- A labelled joint history over `[0, 1]`: a chain of lawful joint segments. -/
abbrev JointHist (g₁ g₂ : ℝ → ℝ) : Type := HistCase (joint g₁ g₂) noEv 0 1

/-- **The model of lawful joint histories.** -/
def jointHistModel (g₁ g₂ : ℝ → ℝ) : Model (JointHist g₁ g₂) := histModel (joint g₁ g₂) noEv 0 1

/-- **The endpoint record on a joint history**: start pair `(0, 0)` at time `0`, stop pair `(1, 1)` at time `1`. -/
def hRecord (g₁ g₂ : ℝ → ℝ) : Obs (JointHist g₁ g₂) :=
  ((HistCase.startProbe "tracks 1 and 2" id id).reports (0, 0)).and
    ((HistCase.stopProbe "tracks 1 and 2" id id).reports (1, 1))

/-- Direction history → endpoints, with the record. -/
theorem hist_to_end {g₁ g₂ : ℝ → ℝ} (h : JointHist g₁ g₂) (ho : hRecord g₁ g₂ h) :
    (jointEndModel g₁ g₂).Adm h.endpoints ∧ epRecord h.endpoints :=
  ⟨h.endpoints_adm noEv_event, ho⟩

/-! ## Original laws: track 1 `lin`, track 2 `cube` -/

/-- The separate component histories `t` and `t ^ 3`. -/
def origWitness : Paired lin cube := (canon lin, canon cube)

theorem origWitness_record : endRecord lin cube origWitness :=
  ⟨⟨rfl, cube_zero⟩, ⟨rfl, cube_one⟩⟩

/-- **The controlling refutation.**  No pair of local histories of the two laws is equal throughout: equality at
`0` and at the chosen instant `1/2` contradicts the increments `1/2` and `1/8` over `[0, 1/2]`.  No reading is
used.  Any interior instant would do (`any_interior_instant`). -/
theorem orig_not_eq (c : Paired lin cube) : ¬ EqThroughout c := by
  intro heq
  have e0 := heq 0 (le_refl 0) zero_le_one
  have e := heq (1 / 2) half_mem.1 half_mem.2
  have v₁ := seg_value c.1.adm half_mem.1 half_mem.2
  have v₂ := seg_value c.2.adm half_mem.1 half_mem.2
  rw [lin_half] at v₁
  rw [cube_half] at v₂
  linarith

/-- **Every interior instant refutes equality.**  A pair of local histories of the two laws that agrees at `0`
differs at every instant strictly inside `(0, 1)`. -/
theorem any_interior_instant (c : Paired lin cube) (t : ℝ) (h0 : 0 < t) (h1 : t < 1)
    (e0 : c.1.path 0 = c.2.path 0) : c.1.path t ≠ c.2.path t := by
  intro e
  have v₁ := seg_value c.1.adm h0.le h1.le
  have v₂ := seg_value c.2.adm h0.le h1.le
  rw [lin_inc] at v₁
  rw [cube_inc] at v₂
  exact cube_ne_self h0 h1 (by linarith)

/-- **The stop readings follow from the start readings** under the original laws: `stopRecord` excludes no pair
that `startRecord` admits. -/
theorem stop_redundant_orig (c : Paired lin cube) (h : startRecord lin cube c) : stopRecord lin cube c := by
  obtain ⟨h1, h2⟩ := startRecord_iff.1 h
  have v₁ := seg_value c.1.adm zero_le_one (le_refl (1 : ℝ))
  have v₂ := seg_value c.2.adm zero_le_one (le_refl (1 : ℝ))
  rw [lin_full] at v₁
  rw [cube_full] at v₂
  exact stopRecord_iff.2 ⟨by linarith, by linarith⟩

/-- **Separate component histories, endpoint record.**  The record is feasible (`origWitness` survives) and
equality throughout is determined false. -/
theorem orig_paired : DeterminedFalse (pairedModel lin cube) (endRecord lin cube) EqThroughout :=
  DeterminedFalse.intro origWitness ⟨trivial, trivial⟩ origWitness_record fun c _ _ => orig_not_eq c

/-- The same with no record at all: the finding does not come from the readings. -/
theorem orig_paired_norecord : DeterminedFalse (pairedModel lin cube) Obs.none EqThroughout :=
  DeterminedFalse.intro origWitness ⟨trivial, trivial⟩ trivial fun c _ _ => orig_not_eq c

/-- **Connector imposed.**  The endpoint record is impossible for connected pairs. -/
theorem orig_connected : Impossible (connectedModel lin cube) (endRecord lin cube) :=
  orig_paired.impossible_restrict

/-- **The connected family has no case.** -/
theorem orig_connected_empty : (connectedModel lin cube).Vacant :=
  fun c hc => orig_not_eq c hc.2

/-- So every record is impossible for it. -/
theorem orig_connected_any (o : Obs (Paired lin cube)) : Impossible (connectedModel lin cube) o :=
  Impossible.of_vacant orig_connected_empty o

/-- **Lawful joint profiles.**  The endpoint record is impossible (pulled along `split`). -/
theorem orig_jointSeg : Impossible (jointSegModel lin cube) (jEndRecord lin cube) :=
  Impossible.pull split (fun c _ ho => ⟨split_connected c, ho⟩) orig_connected

/-- **No lawful joint run over `[0, 1]`** (endpoint relation; inherited `Run.cut_witness`, `Run.valid`,
`Run.maintains`, `pair_run_proj` through `joint_run_increments`, at the instant `1/2`). -/
theorem orig_jointEnd_empty : (jointEndModel lin cube).Vacant := by
  intro e he
  have r : Run (joint lin cube) 0 1 e.1 e.2 := he
  have k := joint_run_increments r half_mem.1 half_mem.2
  rw [lin_half, cube_half] at k
  norm_num at k

/-- **Joint endpoint cases.**  The endpoint record is impossible. -/
theorem orig_jointEnd : Impossible (jointEndModel lin cube) epRecord :=
  Impossible.of_vacant orig_jointEnd_empty epRecord

/-- **Lawful joint histories.**  The endpoint record is impossible (pulled along `HistCase.endpoints`). -/
theorem orig_jointHist : Impossible (jointHistModel lin cube) (hRecord lin cube) :=
  Impossible.pull HistCase.endpoints (fun h _ ho => hist_to_end h ho) orig_jointEnd

/-- **The model of lawful joint profiles has no case** (through `split`). -/
theorem orig_jointSeg_empty : (jointSegModel lin cube).Vacant :=
  fun c _ => orig_connected_empty (split c) (split_connected c)

/-- So every record is impossible for it. -/
theorem orig_jointSeg_any (o : Obs (JointSeg lin cube)) : Impossible (jointSegModel lin cube) o :=
  Impossible.of_vacant orig_jointSeg_empty o

/-- **The model of lawful joint histories has no case** (through `HistCase.endpoints`). -/
theorem orig_jointHist_empty : (jointHistModel lin cube).Vacant :=
  fun h _ => orig_jointEnd_empty h.endpoints (h.endpoints_adm noEv_event)

/-- So every record is impossible for it. -/
theorem orig_jointHist_any (o : Obs (JointHist lin cube)) : Impossible (jointHistModel lin cube) o :=
  Impossible.of_vacant orig_jointHist_empty o

/-- **Separate component histories exist under the endpoint record.** -/
theorem orig_paired_feasible : Feasible (pairedModel lin cube) (endRecord lin cube) := orig_paired.feasible

/-- The two tracks read at the instant `1/2`: `1/2` and `1/8`. -/
def midReadings : Obs (Paired lin cube) :=
  ((first lin cube (1 / 2) half_mem.1 half_mem.2).reports (1 / 2)).and
    ((second lin cube (1 / 2) half_mem.1 half_mem.2).reports (1 / 8))

theorem orig_mid_values {c : Paired lin cube} (h : startRecord lin cube c) :
    c.1.path (1 / 2) = 1 / 2 ∧ c.2.path (1 / 2) = 1 / 8 := by
  obtain ⟨h1, h2⟩ := startRecord_iff.1 h
  have v₁ := seg_value c.1.adm half_mem.1 half_mem.2
  have v₂ := seg_value c.2.adm half_mem.1 half_mem.2
  rw [lin_half] at v₁
  rw [cube_half] at v₂
  exact ⟨by linarith, by linarith⟩

/-- **What the record and the laws fix for the separate histories**: at the instant `1/2` the tracks read `1/2`
and `1/8`.  The interior readings are determined, and they differ. -/
theorem orig_mid : DeterminedTrue (pairedModel lin cube) (endRecord lin cube) midReadings :=
  DeterminedTrue.intro origWitness ⟨trivial, trivial⟩ origWitness_record fun _ _ ho => orig_mid_values ho.1

/-- The record on separate endpoint cases is feasible: each track has a run from `0` to `1`. -/
theorem orig_sep_adm : (sepEndModel lin cube).Adm ((0, 1), (0, 1)) :=
  ⟨canon_run lin rfl rfl, canon_run cube cube_zero cube_one⟩

/-- **Separate endpoint cases.**  The endpoint record is feasible for separate component runs and does not come
from a lawful joint run. -/
theorem orig_sep : DeterminedFalse (sepEndModel lin cube) sepRecord (FromJoint lin cube) :=
  DeterminedFalse.intro ((0, 1), (0, 1)) orig_sep_adm ⟨rfl, rfl⟩ fun e _ _ => orig_jointEnd_empty (regroup e)

/-- **Separate component runs exist under the endpoint record.** -/
theorem orig_sep_feasible : Feasible (sepEndModel lin cube) sepRecord := orig_sep.feasible

/-! ## Changed law: both tracks `lin` -/

/-- The separate component histories `t` and `t`. -/
def changedWitness : Paired lin lin := (canon lin, canon lin)

theorem changedWitness_record : endRecord lin lin changedWitness := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem changedWitness_eq : EqThroughout changedWitness := fun _ _ _ => rfl

/-- A local history of `lin` that reads `0` at time `0` reads `t` at time `t`. -/
theorem lin_value {c : Local lin} (h : c.path 0 = 0) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : c.path t = t := by
  have e := seg_value c.adm h0 h1
  have l : lin t - lin 0 = t := by simp [lin]
  linarith

/-- **The stop readings follow from the start readings** under the changed law. -/
theorem stop_redundant_changed (c : Paired lin lin) (h : startRecord lin lin c) : stopRecord lin lin c := by
  obtain ⟨h1, h2⟩ := startRecord_iff.1 h
  exact stopRecord_iff.2 ⟨lin_value h1 zero_le_one (le_refl 1), lin_value h2 zero_le_one (le_refl 1)⟩

/-- **The question for the changed case**: both tracks read `t` at every instant `t` of `[0, 1]`. -/
def OnLine (c : Paired lin lin) : Prop := ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c.1.path t = t ∧ c.2.path t = t

/-- **The controlling proof.**  The two start readings and the two increment laws put both tracks on the line. -/
theorem changed_line {c : Paired lin lin} (h : startRecord lin lin c) : OnLine c :=
  fun _ h0 h1 => ⟨lin_value (startRecord_iff.1 h).1 h0 h1, lin_value (startRecord_iff.1 h).2 h0 h1⟩

theorem eq_of_line {c : Paired lin lin} (h : OnLine c) : EqThroughout c :=
  fun t h0 h1 => (h t h0 h1).1.trans (h t h0 h1).2.symm

/-- **Separate component histories, endpoint record.**  Equality throughout is determined true. -/
theorem changed_paired : DeterminedTrue (pairedModel lin lin) (endRecord lin lin) EqThroughout :=
  DeterminedTrue.intro changedWitness ⟨trivial, trivial⟩ changedWitness_record
    fun _ _ ho => eq_of_line (changed_line ho.1)

/-- A local history of `lin` that starts at `1`. -/
def shifted : Local lin := ⟨fun t => t + 1, track_adm fun s t _ _ _ => by show t + 1 - (s + 1) = t - s; ring⟩

theorem shifted_not_eq : ¬ EqThroughout ((canon lin, shifted) : Paired lin lin) := by
  intro h
  have e : (0 : ℝ) = 0 + 1 := h 0 (le_refl 0) zero_le_one
  norm_num at e

/-- With no record the changed case is mixed: here the start readings do control the answer. -/
theorem changed_paired_norecord : Mixed (pairedModel lin lin) Obs.none EqThroughout :=
  Mixed.intro changedWitness (canon lin, shifted) ⟨trivial, trivial⟩ trivial changedWitness_eq
    ⟨trivial, trivial⟩ trivial shifted_not_eq

/-- **Connector imposed.**  A connected pair survives the endpoint record and every surviving one is on the line. -/
theorem changed_connected : DeterminedTrue (connectedModel lin lin) (endRecord lin lin) OnLine :=
  DeterminedTrue.intro changedWitness ⟨⟨trivial, trivial⟩, changedWitness_eq⟩ changedWitness_record
    fun _ _ ho => changed_line ho.1

/-- The connector, asked first and found determined true, leaves a compatible connected pair. -/
theorem changed_connected_feasible : Feasible (connectedModel lin lin) (endRecord lin lin) :=
  changed_paired.feasible_restrict

/-- **The lawful joint profile** `t ↦ (t, t)`. -/
def diag : JointSeg lin lin := merge changedWitness changedWitness_eq

theorem diag_record : jEndRecord lin lin diag := changedWitness_record

/-- **Lawful joint profiles.**  The endpoint record is feasible and every compatible joint profile is on the
line (pulled along `split` from the connected family). -/
theorem changed_jointSeg :
    DeterminedTrue (jointSegModel lin lin) (jEndRecord lin lin) (fun c => OnLine (split c)) :=
  DeterminedTrue.pull split (fun c _ ho => ⟨split_connected c, ho⟩) diag trivial diag_record changed_connected

/-- **The answer to "is there a compatible joint history": yes.**  Witness `diag`. -/
theorem changed_joint_feasible : Feasible (jointSegModel lin lin) (jEndRecord lin lin) :=
  Feasible.intro diag trivial diag_record

/-- The same as the negation of the impossible finding. -/
theorem changed_joint_not_impossible : ¬ Impossible (jointSegModel lin lin) (jEndRecord lin lin) :=
  changed_joint_feasible.not_impossible

/-- The joint profile is a lawful joint run from `(0, 0)` to `(1, 1)`. -/
theorem diag_run : Run (joint lin lin) 0 1 (0, 0) (1, 1) :=
  SegCase.run (D := joint lin lin) zero_le_one diag

/-- **Separate endpoint cases.**  The endpoint record is feasible and comes from a lawful joint run. -/
theorem changed_sep : DeterminedTrue (sepEndModel lin lin) sepRecord (FromJoint lin lin) := by
  refine DeterminedTrue.intro ((0, 1), (0, 1)) ⟨canon_run lin rfl rfl, canon_run lin rfl rfl⟩ ⟨rfl, rfl⟩ ?_
  intro e _ ho
  obtain ⟨h0, h1⟩ := sepRecord_iff.1 ho
  show Run (joint lin lin) 0 1 (e.1.1, e.2.1) (e.1.2, e.2.2)
  rw [h0, h1]
  exact diag_run

/-- **The lawful joint history**: the joint profile as a one-segment history with no operation. -/
def diagHist : JointHist lin lin := SegCase.toHist zero_le_one diag

theorem diagHist_record : hRecord lin lin diagHist := ⟨rfl, rfl⟩

theorem diagHist_ops : diagHist.ops = [] := rfl

/-- One joint segment of the changed laws that starts on the line stays on it. -/
theorem line_seg {a b : ℝ} {p : ℝ → ℝ × ℝ} (hp : (joint lin lin).L.Adm a b p) (h0 : p a = (a, a)) (t : ℝ)
    (h1 : a ≤ t) (h2 : t ≤ b) : p t = (t, t) := by
  have e₁ : (p t).1 = (p a).1 + (lin t - lin a) := seg_value hp.1 h1 h2
  have e₂ : (p t).2 = (p a).2 + (lin t - lin a) := seg_value hp.2.1 h1 h2
  have a₁ : (p a).1 = a := by rw [h0]
  have a₂ : (p a).2 = a := by rw [h0]
  have l : lin t - lin a = t - a := rfl
  exact Prod.ext (by show (p t).1 = t; linarith) (by show (p t).2 = t; linarith)

/-- **The question on a joint history**: every present visited at time `t` is `(t, t)`. -/
def OnLineH (h : JointHist lin lin) : Prop := ∀ t v, h.hist.Visits t v → v = (t, t)

/-- **Lawful joint histories.**  The endpoint record is feasible (`diagHist`) and every compatible history is
on the line at every visited present (interface `Hist.maintains`; the event premise is vacuous). -/
theorem changed_jointHist : DeterminedTrue (jointHistModel lin lin) (hRecord lin lin) OnLineH :=
  DeterminedTrue.intro diagHist trivial diagHist_record fun h _ ho =>
    Hist.maintains (Inv := fun t v => v = (t, t)) (fun _ hp h0 => line_seg hp h0)
      (fun hE _ => False.elim hE) h.hist ho.1

/-- **A lawful joint history exists under the endpoint record.**  Witness `diagHist`. -/
theorem changed_jointHist_feasible : Feasible (jointHistModel lin lin) (hRecord lin lin) :=
  Feasible.intro diagHist trivial diagHist_record

/-- **A lawful joint run exists under the endpoint record** (pushed along `HistCase.endpoints`). -/
theorem changed_jointEnd_feasible : Feasible (jointEndModel lin lin) epRecord :=
  Feasible.push HistCase.endpoints (fun h _ ho => hist_to_end h ho) changed_jointHist_feasible

/-- **The reading of a compatible joint history at the instant `1/2`** is `(1/2, 1/2)` (interface
`Hist.visits_exists`: the instant is visited; `changed_jointHist`: what is visited there is on the line). -/
theorem changed_hist_mid :
    DeterminedTrue (jointHistModel lin lin) (hRecord lin lin)
      (HistCase.sample (1 / 2) id id (((1 : ℝ) / 2, (1 : ℝ) / 2))) :=
  DeterminedTrue.intro diagHist trivial diagHist_record fun h hc ho => by
    obtain ⟨v, hv⟩ := h.hist.visits_exists half_mem.1 half_mem.2
    exact ⟨v, hv, changed_jointHist.2 h ⟨hc, ho⟩ _ v hv⟩

/-! ## What the endpoint record gives when the second law is left open -/

/-- The two stated laws for track 2. -/
def secondLaw : Bool → ℝ → ℝ
  | true => cube
  | false => lin

/-- A choice of the second law together with a pair of separate local histories. -/
abbrev OpenCase : Type := Σ b : Bool, Paired lin (secondLaw b)

/-- The model with the second law left open. -/
def openModel : Model OpenCase := ⟨fun _ => True⟩

/-- The endpoint readout: both start readings, both stop readings. -/
def openReadout (c : OpenCase) : Quad := ((c.2.1.path 0, c.2.2.path 0), (c.2.1.path 1, c.2.2.path 1))

/-- Equality throughout, on an open case. -/
def OpenEq (c : OpenCase) : Prop := EqThroughout c.2

def openYes : OpenCase := ⟨false, changedWitness⟩

def openNo : OpenCase := ⟨true, origWitness⟩

theorem openNo_readout : openReadout openNo = ((0, 0), (1, 1)) := by
  show ((lin 0, cube 0), (lin 1, cube 1)) = ((0, 0), (1, 1))
  rw [cube_zero, cube_one]
  rfl

/-- **The endpoint record by itself is mixed** on equality throughout. -/
theorem open_mixed : Mixed openModel (Obs.reading openReadout ((0, 0), (1, 1))) OpenEq :=
  Mixed.intro openYes openNo trivial rfl changedWitness_eq trivial openNo_readout (orig_not_eq origWitness)

/-- **The endpoint record does not determine equality throughout** when the law is not supplied (interface
`Mixed.not_determines`, inherited `not_determines_of_conflates`). -/
theorem endpoint_record_does_not_determine :
    ¬ Cascade.Determination.Determines openModel.family openReadout OpenEq :=
  open_mixed.not_determines

/-! ## Comparison with the inherited adverse example (`ASIMath.TimedInput.trackDyn`) -/

/-- **Same segments.**  `track g` and the inherited `trackDyn g` have the same admissible behaviours on every
interval. -/
theorem track_adm_iff_trackDyn {g : ℝ → ℝ} {a b : ℝ} {p : ℝ → ℝ} :
    (track g).L.Adm a b p ↔ (trackDyn g).L.Adm a b p :=
  ⟨track_inc, fun h => track_adm h⟩

theorem run_to_trackDyn {g : ℝ → ℝ} {a c x y : ℝ} (r : Run (track g) a c x y) : Run (trackDyn g) a c x y := by
  induction r with
  | seg hab hp => exact Run.seg hab (track_inc hp)
  | ev h => exact False.elim h
  | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂

theorem run_of_trackDyn {g : ℝ → ℝ} {a c x y : ℝ} (r : Run (trackDyn g) a c x y) : Run (track g) a c x y := by
  induction r with
  | seg hab hp => exact Run.seg hab (track_adm hp)
  | ev h => exact False.elim h
  | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂

/-- **Same runs.** -/
theorem run_iff_trackDyn {g : ℝ → ℝ} {a c x y : ℝ} : Run (track g) a c x y ↔ Run (trackDyn g) a c x y :=
  ⟨run_to_trackDyn, run_of_trackDyn⟩

/-- A run of `joint g₁ g₂` is a run of the inherited example's joint dynamics. -/
theorem joint_run_to_inherited {g₁ g₂ : ℝ → ℝ} {a c : ℝ} {x y : ℝ × ℝ} (r : Run (joint g₁ g₂) a c x y) :
    Run (pairDyn (trackDyn g₁) (trackDyn g₂) id id (fun a b => a = b)) a c x y := by
  induction r with
  | seg hab hp => exact Run.seg hab ⟨track_inc hp.1, track_inc hp.2.1, hp.2.2⟩
  | ev h => exact False.elim (joint_no_event h)
  | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂

/-- The inherited example's second law: increment `t ^ 2 - s ^ 2`. -/
def square : ℝ → ℝ := fun t => t ^ 2

/-- **The inherited theorem, read as a finding.**  `hidden_independent_not_joint` says: for the laws `t` and
`t ^ 2`, the start report `(0, 0)` is impossible for joint endpoint cases.  It fixes the start and leaves the stop
free.  It does not say that the joint family is vacant. -/
theorem inherited_as_finding : Impossible (jointEndModel lin square) (epStart.reports (0, 0)) :=
  Impossible.intro fun e he ho => by
    have r : Run (joint lin square) 0 1 e.1 e.2 := he
    have h0 : e.1 = (0, 0) := ho
    rw [h0] at r
    exact hidden_independent_not_joint.2.2.2.2 ⟨e.2, joint_run_to_inherited r⟩

theorem square_half : square (1 / 2) - square 0 = 1 / 4 := by norm_num [square]

/-- **What this file's route adds for the inherited laws**: their joint family over `[0, 1]` is vacant, from any
start (`joint_run_increments` at the instant `1/2`: increments `1/2` and `1/4`). -/
theorem inherited_laws_vacant : (jointEndModel lin square).Vacant := by
  intro e he
  have r : Run (joint lin square) 0 1 e.1 e.2 := he
  have k := joint_run_increments r half_mem.1 half_mem.2
  rw [lin_half, square_half] at k
  norm_num at k

end

end ASIInterp.Dynamics13.Interval
