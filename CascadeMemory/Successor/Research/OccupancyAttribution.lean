import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.SymmDiff
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Attribution of dated reports through occupancy, versus through the place (B022)

A small self-contained model of one role (position) with a single history.

* `occ : T → K` is the occupancy: which constituent fills the role at each time
  (`T` a linear order of times, `K` the constituents).
* A condition assignment `c : K → V` gives each constituent its condition
  (conditions are constituent-level and not time-indexed in this model).
* A report carries a date and a claimed condition.

Two attributions of a report to a bearer:

* **occupant anchoring** (`occBearer`): the report is about whoever occupied the role at the
  report's own date;
* **place anchoring**: the report is about the role, and is read at the query time `t` as a claim
  about whoever occupies the role then (this is the behaviour of the release's
  `Cascade.location_report_follows_place`: a place report forces the old furnace before the
  replacement and the replacement after it).

Place anchoring at query time `t` *is* occupant anchoring against the frozen history
`fun _ => occ t`, which puts `occ t` in the role at every date. There is therefore one admitted
family, `AdmittedOcc`, and the place reading is written `AdmittedOcc (fun _ => occ t)`; the two
readings are told apart by the history they are evaluated against (`occ` or its freezing at `t`),
and the theorems below (`frozen_not_stable`, `replacement_contrast`) state the difference.

The release examples (`Cascade.anchored_report_stays`, `Cascade.location_report_follows_place`)
are concrete instances in the release's `World`/`Admissible` semantics; this file does not derive
them, it states the general pattern in a separate minimal model.
-/

namespace B022.OccupancyAttribution

set_option linter.unusedSectionVars false

universe u v w

variable {T : Type u} {K : Type v} {V : Type w}

/-- A dated report: a date and a claimed condition. -/
structure Report (T : Type u) (V : Type w) where
  date : T
  claim : V

/-- Occupant anchoring: a report's bearer is the occupant at the report's date. -/
def occBearer (occ : T → K) (r : Report T V) : K := occ r.date

/-- The admitted family under occupant anchoring: condition assignments agreeing with every
report about its bearer. -/
def AdmittedOcc (occ : T → K) (rs : List (Report T V)) (c : K → V) : Prop :=
  ∀ r ∈ rs, c (occBearer occ r) = r.claim

/-- The role-level answer at time `t` ("what is the role's condition at `t`?"). -/
def roleState (occ : T → K) (c : K → V) (t : T) : V := c (occ t)

/-- A question `q` is settled by a family `Adm` when every member gives the same answer. -/
def Settled (Adm : (K → V) → Prop) (q : (K → V) → V) : Prop :=
  ∃ v, ∀ c, Adm c → q c = v

/-- "Is it `v`?" is open in the family: some member answers yes and some answers no. -/
def OpenAt (Adm : (K → V) → Prop) (q : (K → V) → V) (v : V) : Prop :=
  (∃ c, Adm c ∧ q c = v) ∧ (∃ c, Adm c ∧ q c ≠ v)

/-- The single-replacement history: `a` before `d`, `b` from `d` on. -/
def repl [LinearOrder T] (a b : K) (d : T) : T → K := fun t => if t < d then a else b

/-! ## The exact difference between the two anchorings -/

/-- **Place anchoring, unfolded.** Against the frozen history `fun _ => occ t` every report is a
claim about whoever occupies the role at the query time `t`. -/
theorem admittedOcc_frozen_iff (occ : T → K) (t : T) (rs : List (Report T V))
    (c : K → V) : AdmittedOcc (fun _ => occ t) rs c ↔ ∀ r ∈ rs, c (occ t) = r.claim :=
  Iff.rfl

/-- The admitted family of a history and that of its freezing at `t` coincide when every report's
date-occupant is the occupant at the query time (in particular when `occ` does not change). Only
this direction is proved here. -/
theorem admittedOcc_iff_frozen_of_same_occupant (occ : T → K) (t : T) (rs : List (Report T V))
    (h : ∀ r ∈ rs, occ r.date = occ t) (c : K → V) :
    AdmittedOcc occ rs c ↔ AdmittedOcc (fun _ => occ t) rs c := by
  constructor
  · intro hc r hr; rw [← h r hr]; exact hc r hr
  · intro hc r hr; show c (occ r.date) = r.claim; rw [h r hr]; exact hc r hr

/-! ## 1. Earlier attribution is stable -/

variable [LinearOrder T]

/-- The attribution of a report depends only on occupancy up to the report's date. -/
theorem occBearer_stable (occ occ' : T → K) (r : Report T V)
    (h : ∀ s, s ≤ r.date → occ' s = occ s) :
    occBearer occ' r = occBearer occ r :=
  h r.date le_rfl

/-- **Earlier attribution is stable.** A report dated before the replacement date `d` is
attributed to the earlier occupant `a` under *every* history agreeing with the replacement
history `repl a b d` on occupancy up to (and including) the report's date. -/
theorem early_report_stays (a b : K) (d : T) (r : Report T V) (hr : r.date < d)
    (occ' : T → K) (h : ∀ s, s ≤ r.date → occ' s = repl a b d s) :
    occBearer occ' r = a := by
  simp [occBearer, h r.date le_rfl, repl, hr]

/-- Family-level form: if every report is dated at or before `s₀`, the occupant-admitted family
is the same for every history agreeing with `occ` up to `s₀`. -/
theorem admittedOcc_stable (occ occ' : T → K) (rs : List (Report T V)) (s₀ : T)
    (hdate : ∀ r ∈ rs, r.date ≤ s₀) (h : ∀ s, s ≤ s₀ → occ' s = occ s) (c : K → V) :
    AdmittedOcc occ' rs c ↔ AdmittedOcc occ rs c := by
  unfold AdmittedOcc occBearer
  constructor
  · intro hc r hr; rw [← h r.date (hdate r hr)]; exact hc r hr
  · intro hc r hr; rw [h r.date (hdate r hr)]; exact hc r hr

/-- Contrast: the admitted family of the history frozen at the query time (the place reading) is
*not* stable under histories agreeing up to the reports' dates. One report dated `0` claiming `true`; the history `repl false true 1` and the
constant history `false` agree up to time `0`, yet at query time `1` the place reading attributes
the report to constituent `true` in the first and to `false` in the second, so the assignment
`c = id` is admitted for the first frozen history and not for the second (the constant history is
its own freezing). -/
theorem frozen_not_stable :
    let rs : List (Report ℕ Bool) := [⟨0, true⟩]
    (∀ s, s ≤ 0 → (fun _ => false : ℕ → Bool) s = repl false true 1 s) ∧
    AdmittedOcc (fun _ => repl false true 1 1) rs id ∧
    ¬ AdmittedOcc (fun _ => false) rs id := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs; have : s = 0 := Nat.le_zero.mp hs; subst this; rfl
  · intro r hr; simp at hr; subst hr; rfl
  · intro h; have := h ⟨0, true⟩ (by simp); simp [occBearer] at this

/-! ## 2. "Is it still so?" is open under occupant anchoring -/

/-- **Openness.** If the reports are consistent (some occupant-admitted assignment `c₀`), no
report is attributed to the occupant at `t`, and the condition space has a value `w ≠ v`, then
the role-level question "is the role's condition at `t` equal to `v`?" is open: the admitted
family contains a history answering yes and one answering no. -/
theorem roleQuestion_open (occ : T → K) (rs : List (Report T V)) (t : T) (c₀ : K → V)
    (hc₀ : AdmittedOcc occ rs c₀) (hnone : ∀ r ∈ rs, occ r.date ≠ occ t) (v w : V)
    (hvw : w ≠ v) :
    OpenAt (AdmittedOcc occ rs) (fun c => roleState occ c t) v := by
  classical
  have upd : ∀ x : V, AdmittedOcc occ rs (Function.update c₀ (occ t) x) := by
    intro x r hr
    simp only [occBearer]
    rw [Function.update_of_ne (hnone r hr)]
    exact hc₀ r hr
  exact ⟨⟨_, upd v, by simp [roleState]⟩, ⟨_, upd w, by simpa [roleState] using hvw⟩⟩

/-- **Exact characterization, occupant anchoring.** For consistent reports and a nontrivial
condition space, the role-level question at `t` is settled iff some report is attributed to the
occupant at `t`. -/
theorem settledOcc_iff [Nontrivial V] (occ : T → K) (rs : List (Report T V)) (t : T)
    (hcons : ∃ c₀, AdmittedOcc occ rs c₀) :
    Settled (AdmittedOcc occ rs) (fun c => roleState occ c t) ↔
      ∃ r ∈ rs, occ r.date = occ t := by
  constructor
  · rintro ⟨v, hv⟩
    by_contra hno
    simp only [not_exists, not_and] at hno
    obtain ⟨c₀, hc₀⟩ := hcons
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨_, c, hc, hcv⟩ := roleQuestion_open occ rs t c₀ hc₀ hno v w hw
    exact hcv (hv c hc)
  · rintro ⟨r, hr, heq⟩
    exact ⟨r.claim, fun c hc => by
      have := hc r hr; simp only [occBearer, heq] at this; exact this⟩

/-- **Exact characterization, place anchoring** (the history frozen at `t`). For reports consistent
under that reading and a nontrivial condition space, the role-level question at `t` is settled iff
there is any report at all. -/
theorem settledFrozen_iff [Nontrivial V] (occ : T → K) (rs : List (Report T V)) (t : T)
    (hcons : ∃ c₀, AdmittedOcc (fun _ => occ t) rs c₀) :
    Settled (AdmittedOcc (fun _ => occ t) rs) (fun c => roleState occ c t) ↔ rs ≠ [] := by
  constructor
  · rintro ⟨v, hv⟩ hnil
    subst hnil
    obtain ⟨w, hw⟩ := exists_ne v
    have : roleState occ (fun _ => w) t = v := hv _ (by intro r hr; simp at hr)
    exact hw this
  · intro hne
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil rs hne
    exact ⟨r.claim, fun c hc => hc r hr⟩

/-- **The replacement contrast.** In the history `repl a b d` with `a ≠ b`, take a nonempty,
consistent list of reports all dated before `d`, and a query time `t ≥ d`. Under occupant
anchoring the question "is the role's condition at `t` equal to `v`?" is open for every `v`;
under place anchoring (the same admitted family, against the history frozen at `t`) the same
reports settle it (to their common claim). -/
theorem replacement_contrast [Nontrivial V] (a b : K) (hab : a ≠ b) (d t : T) (hdt : d ≤ t)
    (rs : List (Report T V)) (hne : rs ≠ []) (hbefore : ∀ r ∈ rs, r.date < d)
    (hcons : ∃ c₀, AdmittedOcc (repl a b d) rs c₀) :
    (∀ v, OpenAt (AdmittedOcc (repl a b d) rs) (fun c => roleState (repl a b d) c t) v) ∧
    ¬ Settled (AdmittedOcc (repl a b d) rs) (fun c => roleState (repl a b d) c t) ∧
    Settled (AdmittedOcc (fun _ => repl a b d t) rs) (fun c => roleState (repl a b d) c t) := by
  obtain ⟨c₀, hc₀⟩ := hcons
  have ht : repl a b d t = b := by simp [repl, not_lt.mpr hdt]
  have hnone : ∀ r ∈ rs, repl a b d r.date ≠ repl a b d t := by
    intro r hr; rw [ht]; simp [repl, hbefore r hr, hab]
  refine ⟨fun v => ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := exists_ne v
    exact roleQuestion_open _ rs t c₀ hc₀ hnone v w hw
  · rw [settledOcc_iff _ rs t ⟨c₀, hc₀⟩]
    rintro ⟨r, hr, heq⟩; exact hnone r hr heq
  · rw [settledFrozen_iff _ rs t]
    · exact hne
    · refine ⟨fun _ => c₀ a, fun r hr => ?_⟩
      have := hc₀ r hr
      simpa [occBearer, repl, hbefore r hr] using this

/-- Nontriviality is needed: with a one-point condition space every question is settled, even
with no reports. -/
theorem settled_of_subsingleton [Subsingleton V] (Adm : (K → V) → Prop) (q : (K → V) → V)
    (v : V) : Settled Adm q ∧ ¬ OpenAt Adm q v :=
  ⟨⟨v, fun _ _ => Subsingleton.elim _ _⟩, fun ⟨_, ⟨_, _, h⟩⟩ => h (Subsingleton.elim _ _)⟩

/-- Consistency is needed: two clashing reports about the old occupant leave no admitted
assignment, so the later question is (vacuously) settled though no report concerns the new
occupant. -/
theorem settled_of_inconsistent :
    let rs : List (Report ℕ Bool) := [⟨0, true⟩, ⟨0, false⟩]
    (∀ r ∈ rs, repl false true 1 r.date ≠ repl false true 1 1) ∧
    Settled (AdmittedOcc (repl false true 1) rs) (fun c => roleState (repl false true 1) c 1) := by
  refine ⟨?_, true, fun c hc => ?_⟩
  · intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide
  · exfalso
    have h1 := hc ⟨0, true⟩ (by simp)
    have h2 := hc ⟨0, false⟩ (by simp)
    simp [occBearer] at h1 h2
    rw [h1] at h2; exact Bool.noConfusion h2

/-! ## 3. Correcting the replacement date -/

/-- Core order fact: `t < d` and `t < d'` disagree exactly when `t` lies in
`[min d d', max d d')`. -/
theorem lt_iff_lt_iff_not_mem_Ico (d d' t : T) :
    ((t < d) ↔ (t < d')) ↔ t ∉ Set.Ico (min d d') (max d d') := by
  rcases le_total d d' with h | h
  · rw [min_eq_left h, max_eq_right h, Set.mem_Ico]
    constructor
    · rintro hiff ⟨h1, h2⟩; exact absurd (hiff.mpr h2) (not_lt.mpr h1)
    · intro hn
      constructor
      · intro htd; exact lt_of_lt_of_le htd h
      · intro htd'; by_contra hc; exact hn ⟨not_lt.mp hc, htd'⟩
  · rw [min_eq_right h, max_eq_left h, Set.mem_Ico]
    constructor
    · rintro hiff ⟨h1, h2⟩; exact absurd (hiff.mp h2) (not_lt.mpr h1)
    · intro hn
      constructor
      · intro htd; by_contra hc; exact hn ⟨not_lt.mp hc, htd⟩
      · intro htd'; exact lt_of_lt_of_le htd' h

/-- **Which attributions change.** With distinct occupants `a ≠ b`, correcting the replacement
date from `d` to `d'` changes a report's bearer exactly when its date lies in
`[min d d', max d d')`. -/
theorem correction_changes_iff (a b : K) (hab : a ≠ b) (d d' : T) (r : Report T V) :
    occBearer (repl a b d') r ≠ occBearer (repl a b d) r ↔
      r.date ∈ Set.Ico (min d d') (max d d') := by
  rw [← not_iff_not, not_not, ← lt_iff_lt_iff_not_mem_Ico]
  simp only [occBearer, repl]
  by_cases h1 : r.date < d <;> by_cases h2 : r.date < d' <;> simp [h1, h2, hab, hab.symm]

/-- Distinct occupants are needed: if `a = b` no correction changes any attribution. -/
theorem correction_trivial_of_eq (a : K) (d d' : T) (r : Report T V) :
    occBearer (repl a a d') r = occBearer (repl a a d) r := by
  simp [occBearer, repl]

/-- The reports attributed to bearer `k` under history `occ`. -/
def attributed (occ : T → K) (rs : List (Report T V)) (k : K) : Set (Report T V) :=
  {r | r ∈ rs ∧ occBearer occ r = k}

/-- Set form: the reports attributed to `a` before and after the correction differ (symmetric
difference) by exactly the reports dated in `[min d d', max d d')`; likewise for `b`. -/
theorem correction_symmDiff (a b : K) (hab : a ≠ b) (d d' : T) (rs : List (Report T V)) :
    symmDiff (attributed (repl a b d) rs a) (attributed (repl a b d') rs a) =
      {r | r ∈ rs ∧ r.date ∈ Set.Ico (min d d') (max d d')} ∧
    symmDiff (attributed (repl a b d) rs b) (attributed (repl a b d') rs b) =
      {r | r ∈ rs ∧ r.date ∈ Set.Ico (min d d') (max d d')} := by
  have key := fun r => correction_changes_iff (V := V) a b hab d d' r
  constructor <;> ext r <;> simp only [Set.mem_symmDiff, attributed, Set.mem_ofPred_eq] <;>
    rw [← key r] <;> simp only [occBearer, repl] <;>
    by_cases h1 : r.date < d <;> by_cases h2 : r.date < d' <;> simp [h1, h2, hab, hab.symm]

/-- Directional form: moving the date later (`d ≤ d'`) moves exactly the reports dated in
`[d, d')` from `b` to `a`, and moves nothing from `a` to `b`. -/
theorem correction_later (a b : K) (hab : a ≠ b) (d d' : T) (hdd : d ≤ d')
    (rs : List (Report T V)) :
    attributed (repl a b d') rs a =
      attributed (repl a b d) rs a ∪ {r | r ∈ rs ∧ r.date ∈ Set.Ico d d'} ∧
    attributed (repl a b d') rs b =
      attributed (repl a b d) rs b \ {r | r.date ∈ Set.Ico d d'} := by
  constructor <;> ext r <;>
    simp only [attributed, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Ico,
      occBearer, repl] <;>
    by_cases h1 : r.date < d <;> by_cases h2 : r.date < d' <;>
    simp [h1, h2, hab, hab.symm] <;>
    first
      | exact absurd (lt_of_lt_of_le h1 hdd) h2
      | exact fun _ => not_lt.mp h1

/-- A single-replacement history: old and new occupants, the replacement date, the reports. -/
structure ReplHistory (T : Type u) (K : Type v) (V : Type w) where
  old : K
  new : K
  date : T
  reports : List (Report T V)

/-- The occupancy of a replacement history. -/
def ReplHistory.occ (h : ReplHistory T K V) : T → K := repl h.old h.new h.date

/-- Correcting the replacement date. -/
def ReplHistory.correct (h : ReplHistory T K V) (d' : T) : ReplHistory T K V :=
  { h with date := d' }

/-- **Correction rewrites no report.** The corrected history carries literally the same reports
(each with its date and claim) and the same occupants; only the replacement date changes.
(By construction: the correction is defined on the occupancy alone.) -/
theorem correct_preserves (h : ReplHistory T K V) (d' : T) :
    (h.correct d').reports = h.reports ∧ (h.correct d').old = h.old ∧
      (h.correct d').new = h.new ∧ (h.correct d').date = d' :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Correction, history form.** For a history with distinct occupants, a report of the history
changes bearer under the correction to `d'` exactly when its (unchanged) date lies between the
old and corrected replacement dates, `[min d d', max d d')`. -/
theorem ReplHistory.correct_changes_iff (h : ReplHistory T K V) (hab : h.old ≠ h.new) (d' : T)
    (r : Report T V) :
    occBearer (h.correct d').occ r ≠ occBearer h.occ r ↔
      r.date ∈ Set.Ico (min h.date d') (max h.date d') :=
  correction_changes_iff h.old h.new hab h.date d' r

/-! ## Small examples -/

/-- Worked example (`T = ℕ`, `K = V = Bool`): old occupant `false`, new occupant `true`,
replacement at `5`. A report dated `3` goes to `false`; correcting the date to `2` moves it to
`true`; correcting to `4` leaves it with `false`. -/
example : occBearer (repl false true 5) (⟨3, true⟩ : Report ℕ Bool) = false ∧
    occBearer (repl false true 2) (⟨3, true⟩ : Report ℕ Bool) = true ∧
    occBearer (repl false true 4) (⟨3, true⟩ : Report ℕ Bool) = false := by
  decide

/-- Boundary: a report dated exactly at the replacement date goes to the new occupant (the
interval is closed on the left), and correcting `d = 3` to `d' = 4` moves it. -/
example : occBearer (repl false true 3) (⟨3, true⟩ : Report ℕ Bool) = true ∧
    occBearer (repl false true 4) (⟨3, true⟩ : Report ℕ Bool) = false := by
  decide

end B022.OccupancyAttribution
