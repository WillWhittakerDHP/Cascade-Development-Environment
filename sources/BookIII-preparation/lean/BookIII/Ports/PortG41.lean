import ASIDyn.Dynamics16.Math.Duration
import Cascade.Family
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cascade.Port.G41 — one statement, two durations: an abstract word, a realization, an exposed profile

Native Book III port (draft) of the limit result of ASI Generalization41
(`history/asi/returns/Generalization/41/work/ASIInterp/ResponseBoundary/MemberEdits/ThermalJointLimit.lean`,
`g34_duration_not_fixed`; with `ThermalJointDuration.lean`), in the source's numbers.  No `sorry`, no `axiom`.
Duration is the historical certificate `ASIMath.Duration.Dur` (already a module of this project).

## The source construction, and what is kept of it

The G34 thermal join: a node with hot conductance `1` driven by a hot reference `x` (the *drive*), response
`σ` (the node temperature), node law `G σ = x + W` with `(G, W)` the totals of the installed paths
(`tBal_iff`).  Three timed replace-edits: `r1 = rep nw (1/2,0) (3/2,4/3)` at clock `1`,
`eAlt = rep nw (3/2,4/3) (1/2,4)` at clock `2`, `r3 = rep sep (1/2,0) (3/2,8/3)` at clock `3`.  The totals are
`(6,0) → (7,2) → (6,2) → (7,6)` (`smA`-style computations `smD`, `smAlt`, `smEnd`; here `totals_from_labels`).
Segment law (`ECtx.segL`, `seg_mk`): balance at every instant, bearer constant, and the drive in the rate
corridor `[1/2, 2]`; an edit keeps the drive (`lev_mk`).  Query (`QJ`): response `≥ 5/2` while hot reference
`≤ 31/2`, over `[0, 4]`.

Kept: the labels, the clocks, the totals, the node laws, the corridor, the query, the prefix profile
`x = 12 + t` on `[0, 2]`, the end `(x, σ) = (16, 22/7)`, and the two witnesses: A's drive `12 + t` (`wordJ`,
joint time `3/2`) and the varied drive `14 → 29/2 → 16` with slopes `1/2`, `3/2` (`sufV`, joint time `5/3`).

Not kept: bearers as finite maps, the retained key/readout `ρc`, the enclosing ("outer") word and `relab`,
`LReal`/`LMatch`/`Hist`.  A realization here is its drive profile on `[0, 4]`: because the node law forces the
response and an edit keeps the drive, a lawful realization of this word IS a drive profile in the corridor
(`lawful_iff_segments` gives the per-segment form).  At an event instant the response is read on the
post-edit side; a duration does not see finitely many instants.

## The three things kept apart

* **The abstract schedule / word**: `schedule` (labels with clocks) and `totals` (the law each label
  installs).  It is not a set of times and has no duration.
* **Existence of a realization**: `family` is the set of lawful realizations with the data the G34 statement
  fixes (`G34Exposed`: the prefix profile and the end).  `J_mem`, `V_mem`: it has (at least) two members.
  An existential statement supports "some realization has joint time `3/2`" — and equally `5/3`.
* **An exposed profile**: `Field.Determined` after restricting by the suffix drive profile.

## Results

* `same_exposed`: `J` and `V` have the same prefix profile (drive and response on `[0, 2]`), the same junction
  reading at `2` and the same end reading at `4`.
* `J_dur`, `V_dur`: joint times `3/2` and `5/3`.
* `duration_underdetermined`: `Field.Underdetermined family jointTime`; `not_a_function_of_the_statement`.
* What IS fixed at the statement level (not in the source, which leaves it open): `atLeast_one` — every member
  of the family spends at least one unit in the condition; `field_eq` — the answer field is exactly
  `[1, 7/4]` (every value attained, `kink`).
* **The further exposed datum.**
  `jointTime_eq_of_suffix_profile`: two members with the same drive on the open window `(2, 4)` have the same
  joint time (the route of the source's `cut_join_prof`); `determined_by_profile_J`, `determined_by_profile_V`.
  A single number already suffices: `jointTime_of_crossing` — if the hot reference is `31/2` at instant `c`,
  the joint time is `c - 2`; `determined_by_crossing`.
-/

set_option autoImplicit false

namespace Cascade.Port.G41

open ASIMath.Duration Cascade.Answer Cascade.Family

noncomputable section

/-! ## The abstract word: labels, clocks, and the law each label installs -/

/-- The three edit labels of the G34 thermal join. -/
inductive Label
  | r1
  | eAlt
  | r3
  deriving DecidableEq

/-- **The schedule**: the timed, ordered labels. -/
def schedule : List (ℝ × Label) := [(1, Label.r1), (2, Label.eAlt), (3, Label.r3)]

/-- Each label replaces the datum (conductance, reference) of one cold path: old datum, new datum. -/
def Label.rep : Label → (ℝ × ℝ) × (ℝ × ℝ)
  | Label.r1 => ((1 / 2, 0), (3 / 2, 4 / 3))
  | Label.eAlt => ((3 / 2, 4 / 3), (1 / 2, 4))
  | Label.r3 => ((1 / 2, 0), (3 / 2, 8 / 3))

/-- The effect of a label on the node totals `(G, W)`: total conductance and total conductance-weighted
reference of the cold paths (`sm_app` with `tφ`). -/
def Label.app (e : Label) (s : ℝ × ℝ) : ℝ × ℝ :=
  (s.1 - e.rep.1.1 + e.rep.2.1, s.2 - e.rep.1.1 * e.rep.1.2 + e.rep.2.1 * e.rep.2.2)

/-- The node totals after the first `n` labels. -/
def totals : ℕ → ℝ × ℝ
  | 0 => (6, 0)
  | 1 => (7, 2)
  | 2 => (6, 2)
  | _ => (7, 6)

/-- The totals are the labels applied in order (the source's `smD`, `smAlt`, `smEnd`). -/
theorem totals_from_labels :
    totals 1 = Label.r1.app (totals 0) ∧ totals 2 = Label.eAlt.app (totals 1) ∧
      totals 3 = Label.r3.app (totals 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> norm_num [totals, Label.app, Label.rep]

/-- **The response forced by the node law** `G σ = x + W` in force at clock `t` (post-edit side at an event
instant). -/
def resp (t x : ℝ) : ℝ :=
  if t < 1 then x / 6 else if t < 2 then (x + 2) / 7 else if t < 3 then (x + 2) / 6 else (x + 6) / 7

theorem resp_01 {t : ℝ} (x : ℝ) (h : t < 1) : resp t x = x / 6 := by simp [resp, h]

theorem resp_12 {t : ℝ} (x : ℝ) (h1 : 1 ≤ t) (h2 : t < 2) : resp t x = (x + 2) / 7 := by
  simp [resp, not_lt.2 h1, h2]

theorem resp_23 {t : ℝ} (x : ℝ) (h2 : 2 ≤ t) (h3 : t < 3) : resp t x = (x + 2) / 6 := by
  simp [resp, not_lt.2 h2, h3, not_lt.2 (by linarith : (1 : ℝ) ≤ t)]

theorem resp_34 {t : ℝ} (x : ℝ) (h3 : 3 ≤ t) : resp t x = (x + 6) / 7 := by
  simp [resp, not_lt.2 h3, not_lt.2 (by linarith : (1 : ℝ) ≤ t), not_lt.2 (by linarith : (2 : ℝ) ≤ t)]

/-- The four node laws are the totals: `G σ = x + W` with `(G, W) = totals n` on the `n`-th segment. -/
theorem resp_is_node_law (x : ℝ) :
    (totals 0).1 * resp (1 / 2) x = x + (totals 0).2 ∧ (totals 1).1 * resp (3 / 2) x = x + (totals 1).2 ∧
      (totals 2).1 * resp (5 / 2) x = x + (totals 2).2 ∧ (totals 3).1 * resp (7 / 2) x = x + (totals 3).2 := by
  rw [resp_01 x (by norm_num), resp_12 x (by norm_num) (by norm_num), resp_23 x (by norm_num) (by norm_num),
    resp_34 x (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [totals] <;> ring

/-! ## Realizations of the word -/

/-- The drive corridor `[1/2, 2]` on `[a, b]` (`CorridorLaw` with `CT.lo = 1/2`, `CT.hi = 2`). -/
def Corridor (x : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t τ, a ≤ t → t ≤ τ → τ ≤ b → 1 / 2 * (τ - t) ≤ x τ - x t ∧ x τ - x t ≤ 2 * (τ - t)

theorem Corridor.restrict {x : ℝ → ℝ} {a b a' b' : ℝ} (h : Corridor x a b) (ha : a ≤ a') (hb : b' ≤ b) :
    Corridor x a' b' :=
  fun t τ h1 h2 h3 => h t τ (le_trans ha h1) h2 (le_trans h3 hb)

/-- Corridors glue at a common instant (the drive is carried across an event). -/
theorem Corridor.glue {x : ℝ → ℝ} {a m b : ℝ} (h₁ : Corridor x a m) (h₂ : Corridor x m b) : Corridor x a b := by
  intro t τ h1 h2 h3
  rcases le_total τ m with hτ | hτ
  · exact h₁ t τ h1 h2 hτ
  · rcases le_total m t with ht | ht
    · exact h₂ t τ ht h2 h3
    · have e₁ := h₁ t m h1 ht le_rfl
      have e₂ := h₂ m τ le_rfl hτ h3
      constructor <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2]

/-- A linear piece with slope in `[1/2, 2]` is in the corridor. -/
theorem corridor_of_linear {x : ℝ → ℝ} {a b k m : ℝ} (hm1 : 1 / 2 ≤ m) (hm2 : m ≤ 2)
    (h : ∀ t, a ≤ t → t ≤ b → x t = k + m * t) : Corridor x a b := by
  intro t τ h1 h2 h3
  rw [h τ (le_trans h1 h2) h3, h t h1 (le_trans h2 h3)]
  have d : 0 ≤ τ - t := sub_nonneg.2 h2
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hm1) d]
  · nlinarith [mul_nonneg (sub_nonneg.2 hm2) d]

/-- **A realization of the word**: its drive (hot reference) on `[0, 4]`.  The response is forced. -/
structure Realization where
  x : ℝ → ℝ

/-- The response of a realization. -/
def Realization.σ (r : Realization) (t : ℝ) : ℝ := resp t (r.x t)

/-- **Lawful**: the drive is in the corridor over `[0, 4]`. -/
def Lawful (r : Realization) : Prop := Corridor r.x 0 4

/-- The same law segment by segment, as the source states it (the edits at `1`, `2`, `3` keep the drive). -/
theorem lawful_iff_segments (r : Realization) :
    Lawful r ↔ Corridor r.x 0 1 ∧ Corridor r.x 1 2 ∧ Corridor r.x 2 3 ∧ Corridor r.x 3 4 :=
  ⟨fun h => ⟨h.restrict le_rfl (by norm_num), h.restrict (by norm_num) (by norm_num),
      h.restrict (by norm_num) (by norm_num), h.restrict (by norm_num) le_rfl⟩,
    fun ⟨h1, h2, h3, h4⟩ => ((h1.glue h2).glue h3).glue h4⟩

/-- **What the G34 statement fixes, beyond labels and clocks**: the prefix profile on `[0, 2]` (so the
junction `D` at the cut, drive `14`) and the end (drive `16`). -/
def G34Exposed (r : Realization) : Prop := (∀ t, 0 ≤ t → t ≤ 2 → r.x t = 12 + t) ∧ r.x 4 = 16

/-- **The family**: the lawful realizations of the word with the exposed data. -/
def family : Set Realization := {r | Lawful r ∧ G34Exposed r}

/-- **The query's time set**: response `≥ 5/2` while hot reference `≤ 31/2`. -/
def Q (r : Realization) : Set ℝ := {t | 5 / 2 ≤ r.σ t ∧ r.x t ≤ 31 / 2}

/-- **The joint time** over `[0, 4]`. -/
def jointTime (r : Realization) : ℝ := dur (Q r) 0 4

/-! ## What every member of the family satisfies -/

section Member
variable {r : Realization} (hr : r ∈ family)
include hr

theorem x_two : r.x 2 = 14 := by
  rw [hr.2.1 2 (by norm_num) le_rfl]; norm_num

/-- After the cut the drive is at least `14 + (t - 2)/2` and at most `16 - (4 - t)/2`. -/
theorem x_bounds {t : ℝ} (h2 : 2 ≤ t) (h4 : t ≤ 4) :
    14 + (t - 2) / 2 ≤ r.x t ∧ r.x t ≤ 16 - (4 - t) / 2 ∧ 16 - 2 * (4 - t) ≤ r.x t := by
  have e₁ := hr.1 2 t (by norm_num) h2 h4
  have e₂ := hr.1 t 4 (by linarith) h4 le_rfl
  rw [x_two hr] at e₁
  rw [hr.2.2] at e₂
  refine ⟨?_, ?_, ?_⟩ <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2]

/-- The drive is non-decreasing on `[0, 4]`, strictly. -/
theorem x_strictMono {s t : ℝ} (h0 : 0 ≤ s) (hst : s < t) (h4 : t ≤ 4) : r.x s < r.x t := by
  have := (hr.1 s t h0 hst.le h4).1
  linarith

/-- Before the cut the query fails. -/
theorem not_Q_before {t : ℝ} (h0 : 0 < t) (h2 : t < 2) : t ∉ Q r := by
  rintro ⟨hq, -⟩
  have hx : r.x t = 12 + t := hr.2.1 t h0.le h2.le
  unfold Realization.σ at hq
  rw [hx] at hq
  rcases lt_or_ge t 1 with h | h
  · rw [resp_01 _ h] at hq; linarith
  · rw [resp_12 _ h h2] at hq; linarith

/-- After the cut the response condition holds; the query is the drive condition. -/
theorem Q_after_iff {t : ℝ} (h2 : 2 ≤ t) (h4 : t ≤ 4) : t ∈ Q r ↔ r.x t ≤ 31 / 2 := by
  have hb := (x_bounds hr h2 h4).1
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  show 5 / 2 ≤ resp t (r.x t)
  rcases lt_or_ge t 3 with h3 | h3
  · rw [resp_23 _ h2 h3]; linarith
  · rw [resp_34 _ h3]; linarith

/-- **The certificate from a cut-off instant**: if the hot reference is at most `31/2` before `c` and above
it after, the joint time is `c - 2`. -/
theorem dur_of_cut {c : ℝ} (hc2 : 2 ≤ c) (hc4 : c ≤ 4) (hlo : ∀ t, 2 < t → t < c → r.x t ≤ 31 / 2)
    (hhi : ∀ t, c < t → t < 4 → 31 / 2 < r.x t) : Dur (Q r) 0 4 (c - 2) := by
  have p₁ : Dur (Q r) 0 2 0 := Dur.empty (by norm_num) fun t h1 h2 => not_Q_before hr h1 h2
  have p₂ : Dur (Q r) 2 c (c - 2) := Dur.full hc2 fun t h1 h2 =>
    (Q_after_iff hr h1.le (by linarith)).2 (hlo t h1 h2)
  have p₃ : Dur (Q r) c 4 0 := Dur.empty hc4 fun t h1 h2 ht =>
    absurd ((Q_after_iff hr (by linarith) h2.le).1 ht) (not_le.2 (hhi t h1 h2))
  exact (Dur.cat (Dur.cat p₁ p₂) p₃).of_eq (by ring)

/-- **One number suffices.**  If the hot reference is `31/2` at instant `c ∈ [2, 4]`, the joint time is
`c - 2`. -/
theorem dur_of_crossing {c : ℝ} (hc2 : 2 ≤ c) (hc4 : c ≤ 4) (hc : r.x c = 31 / 2) : Dur (Q r) 0 4 (c - 2) :=
  dur_of_cut hr hc2 hc4
    (fun t h1 h2 => by have := x_strictMono hr (by linarith) h2 hc4; linarith)
    (fun t h1 h2 => by have := x_strictMono hr (by linarith) h1 h2.le; linarith)

/-- **Every member has a cut-off instant, and it lies in `[3, 15/4]`.** -/
theorem exists_cut :
    ∃ c, 3 ≤ c ∧ c ≤ 15 / 4 ∧ (∀ t, 2 < t → t < c → r.x t ≤ 31 / 2) ∧ ∀ t, c < t → t < 4 → 31 / 2 < r.x t := by
  let A : Set ℝ := {t | 2 ≤ t ∧ t ≤ 4 ∧ r.x t ≤ 31 / 2}
  have h3 : (3 : ℝ) ∈ A := ⟨by norm_num, by norm_num, by
    have := (x_bounds hr (t := 3) (by norm_num) (by norm_num)).2.1; linarith⟩
  have hub : ∀ t ∈ A, t ≤ 15 / 4 := by
    rintro t ⟨h2, h4, hx⟩
    by_contra hlt
    push Not at hlt
    have := (x_bounds hr h2 h4).2.2
    linarith
  have hbdd : BddAbove A := ⟨15 / 4, hub⟩
  refine ⟨sSup A, le_csSup hbdd h3, csSup_le ⟨3, h3⟩ hub, fun t h1 h2 => ?_, fun t h1 h2 => ?_⟩
  · obtain ⟨a, ⟨-, ha4, hax⟩, hta⟩ := exists_lt_of_lt_csSup ⟨3, h3⟩ h2
    have := x_strictMono hr (by linarith) hta ha4
    linarith
  · by_contra hle
    push Not at hle
    have hmem : t ∈ A := ⟨by linarith [le_csSup hbdd h3], h2.le, hle⟩
    exact absurd (le_csSup hbdd hmem) (not_le.2 h1)

/-- **Every member has a certified joint time, between `1` and `7/4`.** -/
theorem jointTime_mem : jointTime r ∈ Set.Icc (1 : ℝ) (7 / 4) := by
  obtain ⟨c, h3, h4, hlo, hhi⟩ := exists_cut hr
  have := dur_eq (dur_of_cut hr (by linarith) (by linarith) hlo hhi)
  unfold jointTime
  rw [this]
  constructor <;> linarith

/-- **At least one unit, for every member** (the bound the source leaves open: "I did not prove that `≥ 1`
holds for every G34 witness"). -/
theorem atLeast_one : AtLeast (Q r) 0 4 1 := by
  refine AtLeast.of_sub (Dur.Icc (s := 0) (e := 4) (u := 2) (v := 3) (by norm_num) (by norm_num) (by norm_num))
    (fun t _ _ ht => ?_) (by norm_num)
  refine (Q_after_iff hr ht.1 (by linarith [ht.2])).2 ?_
  have := (x_bounds hr ht.1 (by linarith [ht.2])).2.1
  linarith [ht.2]

theorem jointTime_of_crossing {c : ℝ} (hc2 : 2 ≤ c) (hc4 : c ≤ 4) (hc : r.x c = 31 / 2) :
    jointTime r = c - 2 :=
  dur_eq (dur_of_crossing hr hc2 hc4 hc)

end Member

/-! ## The two witnesses of the source -/

/-- **`wordJ`**: A's drive `12 + t` throughout. -/
def J : Realization := ⟨fun t => 12 + t⟩

/-- The varied drive of `sufV` after the cut: slope `1/2` on `[2, 3]`, slope `3/2` on `[3, 4]`. -/
def xV (t : ℝ) : ℝ := if t ≤ 2 then 12 + t else if t ≤ 3 then 14 + (t - 2) / 2 else 29 / 2 + 3 * (t - 3) / 2

/-- **`wordV`**: the same prefix, the varied drive after the cut. -/
def V : Realization := ⟨xV⟩

theorem xV_02 {t : ℝ} (h : t ≤ 2) : xV t = 12 + t := by simp [xV, h]

theorem xV_23 {t : ℝ} (h2 : 2 ≤ t) (h3 : t ≤ 3) : xV t = 14 + (t - 2) / 2 := by
  rcases eq_or_lt_of_le h2 with rfl | h
  · norm_num [xV]
  · simp [xV, not_le.2 h, h3]

theorem xV_34 {t : ℝ} (h3 : 3 ≤ t) : xV t = 29 / 2 + 3 * (t - 3) / 2 := by
  rcases eq_or_lt_of_le h3 with rfl | h
  · norm_num [xV]
  · simp [xV, not_le.2 (by linarith : (2 : ℝ) < t), not_le.2 h]

theorem J_mem : J ∈ family :=
  ⟨corridor_of_linear (k := 12) (m := 1) (by norm_num) (by norm_num) fun t _ _ => by
      show 12 + t = 12 + 1 * t; ring,
    fun _ _ _ => rfl, by show (12 : ℝ) + 4 = 16; norm_num⟩

theorem V_mem : V ∈ family := by
  refine ⟨?_, fun t _ h2 => xV_02 h2, by show xV 4 = 16; rw [xV_34 (by norm_num)]; norm_num⟩
  have c₁ : Corridor xV 0 2 := corridor_of_linear (k := 12) (m := 1) (by norm_num) (by norm_num)
    fun t _ h2 => by rw [xV_02 h2]; ring
  have c₂ : Corridor xV 2 3 := corridor_of_linear (k := 13) (m := 1 / 2) (by norm_num) (by norm_num)
    fun t h2 h3 => by rw [xV_23 h2 h3]; ring
  have c₃ : Corridor xV 3 4 := corridor_of_linear (k := 10) (m := 3 / 2) (by norm_num) (by norm_num)
    fun t h3 _ => by rw [xV_34 h3]; ring
  exact (c₁.glue c₂).glue c₃

/-- **Joint time `3/2` on `wordJ`** (`joint_duration`): the hot reference reaches `31/2` at `7/2`. -/
theorem J_dur : Dur (Q J) 0 4 (3 / 2) :=
  (dur_of_crossing J_mem (c := 7 / 2) (by norm_num) (by norm_num) (by show (12 : ℝ) + 7 / 2 = 31 / 2; norm_num)).of_eq
    (by norm_num)

/-- **Joint time `5/3` on `wordV`** (`wTimesV_dur`): the hot reference reaches `31/2` at `11/3`. -/
theorem V_dur : Dur (Q V) 0 4 (5 / 3) :=
  (dur_of_crossing V_mem (c := 11 / 3) (by norm_num) (by norm_num)
    (by show xV (11 / 3) = 31 / 2; rw [xV_34 (by norm_num)]; norm_num)).of_eq (by norm_num)

theorem J_jointTime : jointTime J = 3 / 2 := dur_eq J_dur

theorem V_jointTime : jointTime V = 5 / 3 := dur_eq V_dur

/-- **The same prefix, junction and end**: on `[0, 2]` the two realizations have the same drive and response;
at the cut the drive is `14` with response `16/7` before the edit (read at `t < 2`, limit) and `8/3` after; at
the end the drive is `16` and the response `22/7`. -/
theorem same_exposed :
    (∀ t, 0 ≤ t → t ≤ 2 → V.x t = J.x t ∧ V.σ t = J.σ t) ∧
    (V.x 2 = 14 ∧ J.x 2 = 14 ∧ V.σ 2 = 8 / 3 ∧ J.σ 2 = 8 / 3) ∧
    (V.x 4 = 16 ∧ J.x 4 = 16 ∧ V.σ 4 = 22 / 7 ∧ J.σ 4 = 22 / 7) := by
  have hx : ∀ t, t ≤ 2 → V.x t = J.x t := fun t h => xV_02 h
  have hV2 : V.x 2 = 14 := x_two V_mem
  have hJ2 : J.x 2 = 14 := x_two J_mem
  have hV4 : V.x 4 = 16 := V_mem.2.2
  have hJ4 : J.x 4 = 16 := J_mem.2.2
  refine ⟨fun t _ h2 => ⟨hx t h2, ?_⟩, ⟨hV2, hJ2, ?_, ?_⟩, ⟨hV4, hJ4, ?_, ?_⟩⟩
  · show resp t (V.x t) = resp t (J.x t)
    rw [hx t h2]
  · show resp 2 (V.x 2) = 8 / 3
    rw [hV2, resp_23 _ le_rfl (by norm_num)]; norm_num
  · show resp 2 (J.x 2) = 8 / 3
    rw [hJ2, resp_23 _ le_rfl (by norm_num)]; norm_num
  · show resp 4 (V.x 4) = 22 / 7
    rw [hV4, resp_34 _ (by norm_num)]; norm_num
  · show resp 4 (J.x 4) = 22 / 7
    rw [hJ4, resp_34 _ (by norm_num)]; norm_num

/-! ## The statement does not fix the duration -/

/-- **Existence is all the statement gives**: some realization has joint time `3/2`, and some has `5/3`. -/
theorem exists_both : (∃ r ∈ family, jointTime r = 3 / 2) ∧ ∃ r ∈ family, jointTime r = 5 / 3 :=
  ⟨⟨J, J_mem, J_jointTime⟩, ⟨V, V_mem, V_jointTime⟩⟩

/-- **The joint time is underdetermined on the exposed data** (same prefix, labels, clocks, end). -/
theorem duration_underdetermined : Field.Underdetermined family jointTime :=
  ⟨J, J_mem, V, V_mem, by rw [J_jointTime, V_jointTime]; norm_num⟩

/-- It is not a function of the statement: no single value holds for every realization. -/
theorem not_a_function_of_the_statement : ¬ ∃ d, ∀ r ∈ family, jointTime r = d := by
  rintro ⟨d, h⟩
  have e₁ := h J J_mem
  have e₂ := h V V_mem
  rw [J_jointTime] at e₁
  rw [V_jointTime] at e₂
  linarith

/-- What IS determined at the statement level: "at least one unit" holds for every realization. -/
theorem atLeast_one_determined : Field.Determined family (fun r => AtLeast (Q r) 0 4 1) True :=
  ⟨⟨J, J_mem⟩, fun _ hr => eq_true (atLeast_one hr)⟩

/-! ## The exact answer field -/

/-- The drive that rises from `14` at `2` to `31/2` at `c`, then to `16` at `4`. -/
def xK (c t : ℝ) : ℝ :=
  if t ≤ 2 then 12 + t
  else if t ≤ c then 14 + 3 / 2 / (c - 2) * (t - 2) else 31 / 2 + 1 / 2 / (4 - c) * (t - c)

/-- The realization with cut-off instant `c`. -/
def kink (c : ℝ) : Realization := ⟨xK c⟩

theorem kink_mem {c : ℝ} (h3 : 3 ≤ c) (h4 : c ≤ 15 / 4) : kink c ∈ family ∧ (kink c).x c = 31 / 2 := by
  have hc2 : (0 : ℝ) < c - 2 := by linarith
  have hc4 : (0 : ℝ) < 4 - c := by linarith
  have e02 : ∀ t, t ≤ 2 → xK c t = 12 + t := fun t h => by simp [xK, h]
  have e2c : ∀ t, 2 ≤ t → t ≤ c → xK c t = 14 + 3 / 2 / (c - 2) * (t - 2) := by
    intro t h2 hc
    rcases eq_or_lt_of_le h2 with rfl | h
    · norm_num [xK]
    · simp [xK, not_le.2 h, hc]
  have ec4 : ∀ t, c ≤ t → xK c t = 31 / 2 + 1 / 2 / (4 - c) * (t - c) := by
    intro t hc
    rcases eq_or_lt_of_le hc with rfl | h
    · have : ¬ c ≤ 2 := by linarith
      simp only [xK, this, ite_false, le_refl, ite_true, sub_self, mul_zero, add_zero]
      field_simp
      ring
    · simp [xK, not_le.2 (by linarith : (2 : ℝ) < t), not_le.2 h]
  have m₁ : 1 / 2 ≤ 3 / 2 / (c - 2) ∧ 3 / 2 / (c - 2) ≤ 2 := by
    constructor
    · rw [le_div_iff₀ hc2]; linarith
    · rw [div_le_iff₀ hc2]; linarith
  have m₂ : 1 / 2 ≤ 1 / 2 / (4 - c) ∧ 1 / 2 / (4 - c) ≤ 2 := by
    constructor
    · rw [le_div_iff₀ hc4]; linarith
    · rw [div_le_iff₀ hc4]; linarith
  have c₁ : Corridor (xK c) 0 2 := corridor_of_linear (k := 12) (m := 1) (by norm_num) (by norm_num)
    fun t _ h2 => by rw [e02 t h2]; ring
  have c₂ : Corridor (xK c) 2 c :=
    corridor_of_linear (k := 14 - 3 / 2 / (c - 2) * 2) (m := 3 / 2 / (c - 2)) m₁.1 m₁.2
      fun t h2 hc => by rw [e2c t h2 hc]; ring
  have c₃ : Corridor (xK c) c 4 :=
    corridor_of_linear (k := 31 / 2 - 1 / 2 / (4 - c) * c) (m := 1 / 2 / (4 - c)) m₂.1 m₂.2
      fun t hc _ => by rw [ec4 t hc]; ring
  refine ⟨⟨(c₁.glue c₂).glue c₃, fun t _ h2 => e02 t h2, ?_⟩, ?_⟩
  · show xK c 4 = 16
    rw [ec4 4 (by linarith)]
    field_simp
    ring
  · show xK c c = 31 / 2
    rw [ec4 c le_rfl]
    ring

/-- **The answer field on the exposed data is exactly `[1, 7/4]`.** -/
theorem field_eq : Field family jointTime = Set.Icc 1 (7 / 4) := by
  ext d
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact jointTime_mem hr
  · rintro ⟨h1, h2⟩
    obtain ⟨hm, hc⟩ := kink_mem (c := d + 2) (by linarith) (by linarith)
    exact ⟨kink (d + 2), hm, by rw [jointTime_of_crossing hm (by linarith) (by linarith) hc]; ring⟩

/-! ## The further exposed datum -/

/-- The duration number reads only the open window. -/
theorem dur_congr {S S' : Set ℝ} {s e : ℝ} (h : ∀ t, s < t → t < e → (t ∈ S ↔ t ∈ S')) : dur S s e = dur S' s e := by
  by_cases hx : ∃ d, Dur S s e d
  · obtain ⟨d, hd⟩ := hx
    rw [dur_eq hd, dur_eq (hd.congr h)]
  · have hx' : ¬ ∃ d, Dur S' s e d := fun ⟨d, hd⟩ => hx ⟨d, hd.congr fun t h1 h2 => (h t h1 h2).symm⟩
    simp only [dur, hx, hx', dite_false]

/-- **The exposed suffix profile settles it.**  Two members of the family with the same drive on the open
window `(2, 4)` after the cut have the same joint time. -/
theorem jointTime_eq_of_suffix_profile {r₁ r₂ : Realization} (h₁ : r₁ ∈ family) (h₂ : r₂ ∈ family)
    (h : ∀ t, 2 < t → t < 4 → r₁.x t = r₂.x t) : jointTime r₁ = jointTime r₂ := by
  refine dur_congr fun t h0 h4 => ?_
  rcases lt_or_ge t 2 with ht | ht
  · exact ⟨fun hq => absurd hq (not_Q_before h₁ h0 ht), fun hq => absurd hq (not_Q_before h₂ h0 ht)⟩
  · rw [Q_after_iff h₁ ht h4.le, Q_after_iff h₂ ht h4.le]
    rcases eq_or_lt_of_le ht with rfl | ht'
    · rw [x_two h₁, x_two h₂]
    · rw [h t ht' h4]

/-- The exposed datum: the drive profile on the window after the cut. -/
def SuffixProfile (p : ℝ → ℝ) (r : Realization) : Prop := ∀ t, 2 < t → t < 4 → r.x t = p t

/-- **With A's suffix profile exposed the joint time is determined: `3/2`.** -/
theorem determined_by_profile_J :
    Field.Determined (restrict family (SuffixProfile fun t => 12 + t)) jointTime (3 / 2) :=
  ⟨⟨J, J_mem, fun _ _ _ => rfl⟩, fun _ hr =>
    (jointTime_eq_of_suffix_profile hr.1 J_mem fun t h2 h4 => hr.2 t h2 h4).trans J_jointTime⟩

/-- **With the varied suffix profile exposed the joint time is determined: `5/3`.** -/
theorem determined_by_profile_V : Field.Determined (restrict family (SuffixProfile xV)) jointTime (5 / 3) :=
  ⟨⟨V, V_mem, fun _ _ _ => rfl⟩, fun _ hr =>
    (jointTime_eq_of_suffix_profile hr.1 V_mem fun t h2 h4 => hr.2 t h2 h4).trans V_jointTime⟩

/-- **One exposed number determines it**: the instant `c` at which the hot reference is `31/2`. -/
theorem determined_by_crossing {c : ℝ} (h3 : 3 ≤ c) (h4 : c ≤ 15 / 4) :
    Field.Determined (restrict family fun r => r.x c = 31 / 2) jointTime (c - 2) :=
  ⟨⟨kink c, (kink_mem h3 h4).1, (kink_mem h3 h4).2⟩, fun _ hr =>
    jointTime_of_crossing hr.1 (by linarith) (by linarith) hr.2⟩

end

end Cascade.Port.G41
