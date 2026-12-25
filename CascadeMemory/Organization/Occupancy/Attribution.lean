import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.SymmDiff
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Attribution of dated reports through occupancy, versus through the place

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
  about whoever occupies the role then (this is the behaviour of
  `Cascade.location_report_follows_place`: a place report forces the old furnace before the
  replacement and the replacement after it).

Place anchoring at query time `t` is occupant anchoring against the frozen history
`fun _ => occ t`, which puts `occ t` in the role at every date, and is written
`AdmittedOcc (fun _ => occ t)`.

* Under occupant anchoring the admitted family depends only on the occupants at the report dates
  (`admittedOcc_congr`); under place anchoring it does not (`frozen_not_stable`).
* For consistent reports and a nontrivial condition space, the role's condition at `t` is settled
  under occupant anchoring iff some report is attributed to the occupant at `t` (`settledOcc_iff`),
  and under place anchoring iff there is a report (`settledFrozen_iff`). After a replacement by a
  different occupant, reports all dated before it leave the condition open under the first and settle
  it under the second (`replacement_contrast`). Without a nontrivial condition space, or without
  consistency, the condition can be settled though no report concerns the occupant at `t`
  (`settled_of_subsingleton`, `settled_of_inconsistent`).

The examples (`Cascade.anchored_report_stays`, `Cascade.location_report_follows_place`)
are concrete instances in the `World`/`Admissible` semantics. The correspondence with this
model is proved in `CascadeMemory.Organization.Occupancy.PlaceAndAnchoredReports`
(`place_report_iff`, `anchored_report_iff`, `ref_occupant`).

Correcting the date of a replacement changes the occupancy alone: the reports keep their dates and
claims, and the two occupants stay the same.  What changes is the bearer to which a report is
attributed: with distinct occupants, exactly for the reports dated between the two dates, the earlier
date included (`correction_changes_iff`); with equal occupants, for no report (`correction_trivial_of_eq`).
-/

namespace Cascade.Organization.Occupancy.Attribution

set_option linter.unusedSectionVars false

universe u v w

variable {T : Type u} {K : Type v} {V : Type w}

/-- A dated report: a date and a claimed condition. -/
structure Report (T : Type u) (V : Type w) where
  date : T
  claim : V

/-- Occupant anchoring: a report's bearer is the occupant at the report's date. -/
def occBearer (occ : T → K) (r : Attribution.Report T V) : K := occ r.date

/-- The admitted family under occupant anchoring: condition assignments agreeing with every
report about its bearer. -/
def AdmittedOcc (occ : T → K) (rs : List (Attribution.Report T V)) (c : K → V) : Prop :=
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

/-! ## 1. Stability of attribution -/

theorem admittedOcc_congr {occ occ' : T → K} {rs : List (Attribution.Report T V)}
    (h : ∀ r ∈ rs, occ r.date = occ' r.date) (c : K → V) : AdmittedOcc occ rs c ↔ AdmittedOcc occ' rs c :=
  forall₂_congr fun r hr => by rw [occBearer, occBearer, h r hr]

variable [LinearOrder T]

theorem frozen_not_stable :
    let rs : List (Attribution.Report ℕ Bool) := [⟨0, true⟩]
    (∀ s, s ≤ 0 → (fun _ => false : ℕ → Bool) s = repl false true 1 s) ∧
    AdmittedOcc (fun _ => repl false true 1 1) rs id ∧
    ¬ AdmittedOcc (fun _ => false) rs id := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs; have : s = 0 := Nat.le_zero.mp hs; subst this; rfl
  · intro r hr; simp at hr; subst hr; rfl
  · intro h; have := h ⟨0, true⟩ (by simp); simp [occBearer] at this

/-! ## 2. When the role's condition is settled -/

theorem roleQuestion_open (occ : T → K) (rs : List (Attribution.Report T V)) (t : T) (c₀ : K → V)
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

theorem settledOcc_iff [Nontrivial V] (occ : T → K) (rs : List (Attribution.Report T V)) (t : T)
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

theorem settledFrozen_iff [Nontrivial V] (occ : T → K) (rs : List (Attribution.Report T V)) (t : T)
    (hcons : ∃ c₀, AdmittedOcc (fun _ => occ t) rs c₀) :
    Settled (AdmittedOcc (fun _ => occ t) rs) (fun c => roleState occ c t) ↔ rs ≠ [] :=
  (settledOcc_iff (fun _ => occ t) rs t hcons).trans (by simp [List.eq_nil_iff_forall_not_mem])

theorem replacement_contrast [Nontrivial V] (a b : K) (hab : a ≠ b) (d t : T) (hdt : d ≤ t)
    (rs : List (Attribution.Report T V)) (hne : rs ≠ []) (hbefore : ∀ r ∈ rs, r.date < d)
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

theorem settled_of_subsingleton [Subsingleton V] (Adm : (K → V) → Prop) (q : (K → V) → V)
    (v : V) : Settled Adm q ∧ ¬ OpenAt Adm q v :=
  ⟨⟨v, fun _ _ => Subsingleton.elim _ _⟩, fun ⟨_, ⟨_, _, h⟩⟩ => h (Subsingleton.elim _ _)⟩

theorem settled_of_inconsistent :
    let rs : List (Attribution.Report ℕ Bool) := [⟨0, true⟩, ⟨0, false⟩]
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

theorem correction_changes_iff (a b : K) (hab : a ≠ b) (d d' : T) (r : Attribution.Report T V) :
    occBearer (repl a b d') r ≠ occBearer (repl a b d) r ↔
      r.date ∈ Set.Ico (min d d') (max d d') := by
  rw [← not_iff_not, not_not, ← lt_iff_lt_iff_not_mem_Ico]
  simp only [occBearer, repl]
  by_cases h1 : r.date < d <;> by_cases h2 : r.date < d' <;> simp [h1, h2, hab, hab.symm]

theorem correction_trivial_of_eq (a : K) (d d' : T) (r : Attribution.Report T V) :
    occBearer (repl a a d') r = occBearer (repl a a d) r := by
  simp [occBearer, repl]

/-- The reports attributed to bearer `k` under history `occ`. -/
def attributed (occ : T → K) (rs : List (Attribution.Report T V)) (k : K) : Set (Attribution.Report T V) :=
  {r | r ∈ rs ∧ occBearer occ r = k}

theorem correction_symmDiff (a b : K) (hab : a ≠ b) (d d' : T) (rs : List (Attribution.Report T V)) :
    symmDiff (attributed (repl a b d) rs a) (attributed (repl a b d') rs a) =
      {r | r ∈ rs ∧ r.date ∈ Set.Ico (min d d') (max d d')} ∧
    symmDiff (attributed (repl a b d) rs b) (attributed (repl a b d') rs b) =
      {r | r ∈ rs ∧ r.date ∈ Set.Ico (min d d') (max d d')} := by
  have key := fun r => correction_changes_iff (V := V) a b hab d d' r
  constructor <;> ext r <;> simp only [Set.mem_symmDiff, attributed, Set.mem_ofPred_eq] <;>
    rw [← key r] <;> simp only [occBearer, repl] <;>
    by_cases h1 : r.date < d <;> by_cases h2 : r.date < d' <;> simp [h1, h2, hab, hab.symm]

theorem correction_later (a b : K) (hab : a ≠ b) (d d' : T) (hdd : d ≤ d')
    (rs : List (Attribution.Report T V)) :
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

/-! ## Small examples -/

/-- Worked example (`T = ℕ`, `K = V = Bool`): old occupant `false`, new occupant `true`,
replacement at `5`. A report dated `3` goes to `false`; correcting the date to `2` moves it to
`true`; correcting to `4` leaves it with `false`. -/
example : occBearer (repl false true 5) (⟨3, true⟩ : Attribution.Report ℕ Bool) = false ∧
    occBearer (repl false true 2) (⟨3, true⟩ : Attribution.Report ℕ Bool) = true ∧
    occBearer (repl false true 4) (⟨3, true⟩ : Attribution.Report ℕ Bool) = false := by
  decide

/-- Boundary: a report dated exactly at the replacement date goes to the new occupant (the
interval is closed on the left), and correcting `d = 3` to `d' = 4` moves it. -/
example : occBearer (repl false true 3) (⟨3, true⟩ : Attribution.Report ℕ Bool) = true ∧
    occBearer (repl false true 4) (⟨3, true⟩ : Attribution.Report ℕ Bool) = false := by
  decide

end Cascade.Organization.Occupancy.Attribution
