import Cascade.Support
import Mathlib.Order.Monotone.Basic

/-!
# When a condition held, was observed and was admitted

A report has three dates: when what it says held, when that was observed, and when the report was admitted.  `account`
applies a cut to one of them.  For a report observed after the condition held, and a cut between observation and
admission, `warranted_at_cuts` gives the answers about the date of holding by either date, and after admission those
about the date of holding and, with and without a law of persistence, about the date of observation.  Two reports that
differ only in the date of observation have the same accounts by admission and can differ in what had been observed
(`observation_not_determined`).

Under the law that `true` persists except through a date in `I`, readings fit one history exactly when between each
`true` and each `false` read at the same date or later there is a date in `I`, which may be the date of the `false`
(`exists_persists_iff`).  So, given that the reports fit, `true` is open at `t` exactly when a date in `I` separates `t`
from each `false` read at `t` or later (`true_mem_field_iff`), and `false` exactly when one separates each `true` read
at `t` or earlier from `t` (`false_mem_field_iff`).  A single `false`, read at `s`, settles a date `t ≤ s` exactly
when no `i` in `I` satisfies `t < i ≤ s`, and leaves every date after `s` open.

`true` was read at `s`, and `t` is not earlier.  Under persistence the answer about `t` is settled; it is open once
the reading is redated to a date after `t`, with an admitted history in which nothing changes; and it is settled if
the reading stands and an intervention after `t` set `false` (`redated_or_intervention`).

Under a law kept by every monotone change of dates, such as `persists ∅`, the answer about a date at a cut depends
only on how the cut stands to the dates it is applied to and how the date asked about stands to the dates of holding
(`field_congr_dates`).  A bound on the rate of change is not such a law (`rate_bound_not_kept`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.ReportDates

open Cascade.Answer

variable {T V : Type} [LinearOrder T]

/-- The condition had the value `val` at `held`; this was observed at `observed` and admitted at `admitted`. -/
structure DatedReport (T V : Type) where
  held : T
  observed : T
  admitted : T
  val : V

/-- The histories of `B` that agree with the reports of `L` whose date `time` is at most `c`.  With `time := admitted`
these are the reports the inquiry had by `c`, with `time := observed` those of what had been observed by then. -/
def account (B : Set (T → V)) (time : DatedReport T V → T) (L : Set (DatedReport T V)) (c : T) : Set (T → V) :=
  Support.fam B (fun e h => h e.held = e.val) {e | e ∈ L ∧ time e ≤ c}

/-- Correct the date of a reading that was taken when the condition held.  The date of admission is unchanged. -/
def DatedReport.redate (e : DatedReport T V) (t : T) : DatedReport T V := { e with held := t, observed := t }

/-- The law that `true` persists except through a date in `I`. -/
def persists (I : Set T) : Set (T → Bool) :=
  {h | ∀ a b, a ≤ b → (∀ i ∈ I, ¬ (a < i ∧ i ≤ b)) → h a = true → h b = true}

theorem mem_account_singleton {B : Set (T → V)} {time : DatedReport T V → T} {e : DatedReport T V} {c : T}
    {h : T → V} : h ∈ account B time {e} c ↔ h ∈ B ∧ (time e ≤ c → h e.held = e.val) := by
  simp [account, Support.fam]

theorem exists_persists_iff {I : Set T} {R : Set (T × Bool)} : (∃ h ∈ persists I, ∀ r ∈ R, h r.1 = r.2) ↔
    ∀ a b, (a, true) ∈ R → (b, false) ∈ R → a ≤ b → ∃ i ∈ I, a < i ∧ i ≤ b := by
  classical
  constructor
  · rintro ⟨h, hp, hR⟩ a b ha hb hab
    by_contra! hn
    have hb' : h b = false := hR _ hb
    simp [hp a b hab (fun i hi hab => (hn i hi hab.1).not_ge hab.2) (hR _ ha)] at hb'
  · intro H
    refine ⟨fun x => decide (∃ a, (a, true) ∈ R ∧ a ≤ x ∧ ∀ i ∈ I, ¬ (a < i ∧ i ≤ x)), fun x y hxy hn hx => ?_, ?_⟩
    · obtain ⟨a, ha, hax, hI⟩ := of_decide_eq_true hx
      refine decide_eq_true ⟨a, ha, hax.trans hxy, fun i hi h => ?_⟩
      exact (le_or_gt i x).elim (fun hix => hI i hi ⟨h.1, hix⟩) fun hxi => hn i hi ⟨hxi, h.2⟩
    · rintro ⟨x, _ | _⟩ hr
      · refine decide_eq_false ?_
        rintro ⟨a, ha, hax, hI⟩
        obtain ⟨i, hi, h⟩ := H a x ha hr hax
        exact hI i hi h
      · exact decide_eq_true ⟨x, hr, le_rfl, fun i _ h => (h.1.trans_le h.2).false⟩

private theorem mem_field_persists {I : Set T} {time : DatedReport T Bool → T} {L : Set (DatedReport T Bool)}
    {c t : T} {b : Bool} : b ∈ Field (account (persists I) time L c) (· t) ↔
      ∃ h ∈ persists I, ∀ r ∈ insert (t, b) {r | ∃ e ∈ L, time e ≤ c ∧ (e.held, e.val) = r}, h r.1 = r.2 := by
  refine exists_congr fun h => ⟨fun ⟨⟨hp, hL⟩, hb⟩ => ⟨hp, ?_⟩, fun ⟨hp, hR⟩ =>
    ⟨⟨hp, fun e he => hR _ (.inr ⟨e, he.1, he.2, rfl⟩)⟩, hR _ (.inl rfl)⟩⟩
  rintro _ (rfl | ⟨e, he, hc, rfl⟩)
  exacts [hb, hL e ⟨he, hc⟩]

theorem true_mem_field_iff {I : Set T} {time : DatedReport T Bool → T} {L : Set (DatedReport T Bool)} {c t : T} :
    true ∈ Field (account (persists I) time L c) (· t) ↔ (account (persists I) time L c).Nonempty ∧
      ∀ e ∈ L, time e ≤ c → e.val = false → t ≤ e.held → ∃ i ∈ I, t < i ∧ i ≤ e.held := by
  refine ⟨fun h => ⟨h.imp fun _ h => h.1, ?_⟩, fun ⟨⟨h, hh⟩, H⟩ => ?_⟩
  · intro e he hc hv
    exact exists_persists_iff.1 (mem_field_persists.1 h) t e.held (.inl rfl) (.inr ⟨e, he, hc, by rw [hv]⟩)
  · refine mem_field_persists.2 (exists_persists_iff.2 ?_)
    have hR := exists_persists_iff.1 ((mem_field_persists (t := t)).1 ⟨h, hh, rfl⟩)
    rintro a b (ha | ha) (hb | ⟨e, he, hc, hb⟩) hab
    · cases hb
    · obtain ⟨rfl, -⟩ := Prod.mk.inj ha
      obtain ⟨rfl, hv⟩ := Prod.mk.inj hb
      exact H e he hc hv hab
    · cases hb
    · exact hR a b (.inr ha) (.inr ⟨e, he, hc, hb⟩) hab

theorem false_mem_field_iff {I : Set T} {time : DatedReport T Bool → T} {L : Set (DatedReport T Bool)} {c t : T} :
    false ∈ Field (account (persists I) time L c) (· t) ↔ (account (persists I) time L c).Nonempty ∧
      ∀ e ∈ L, time e ≤ c → e.val = true → e.held ≤ t → ∃ i ∈ I, e.held < i ∧ i ≤ t := by
  refine ⟨fun h => ⟨h.imp fun _ h => h.1, ?_⟩, fun ⟨⟨h, hh⟩, H⟩ => ?_⟩
  · intro e he hc hv
    exact exists_persists_iff.1 (mem_field_persists.1 h) e.held t (.inr ⟨e, he, hc, by rw [hv]⟩) (.inl rfl)
  · refine mem_field_persists.2 (exists_persists_iff.2 ?_)
    have hR := exists_persists_iff.1 ((mem_field_persists (t := t)).1 ⟨h, hh, rfl⟩)
    rintro a b (ha | ⟨e, he, hc, ha⟩) (hb | hb) hab
    · cases ha
    · cases ha
    · obtain ⟨rfl, -⟩ := Prod.mk.inj hb
      obtain ⟨rfl, hv⟩ := Prod.mk.inj ha
      exact H e he hc hv hab
    · exact hR a b (.inr ⟨e, he, hc, ha⟩) (.inr hb) hab

theorem warranted_at_cuts (e : DatedReport T Bool) (h₁ : e.held < e.observed) {c c' : T} (hc : e.observed ≤ c)
    (hc' : c < e.admitted) (h : e.admitted ≤ c') :
    Field (account Set.univ (·.admitted) {e} c) (· e.held) = Set.univ ∧
      Field (account Set.univ (·.observed) {e} c) (· e.held) = {e.val} ∧
      Field (account Set.univ (·.admitted) {e} c') (· e.held) = {e.val} ∧
      Field (account Set.univ (·.admitted) {e} c') (· e.observed) = Set.univ ∧
      (e.val = true → Field (account (persists ∅) (·.admitted) {e} c') (· e.observed) = {true}) := by
  refine ⟨?_, ?_, ?_, ?_, fun hv => ?_⟩ <;> ext b <;>
    simp only [Field.mem_iff, mem_account_singleton, Set.mem_univ, true_and, iff_true, Set.mem_singleton_iff]
  · exact ⟨fun _ => b, fun h => absurd h hc'.not_ge, rfl⟩
  · exact ⟨fun ⟨_, h, e⟩ => e ▸ h hc, fun hb => ⟨fun _ => b, fun _ => hb, rfl⟩⟩
  · exact ⟨fun ⟨_, h', e⟩ => e ▸ h' h, fun hb => ⟨fun _ => b, fun _ => hb, rfl⟩⟩
  · exact ⟨fun t => if t = e.held then e.val else b, by simp, by simp [h₁.ne']⟩
  · exact ⟨fun ⟨g, ⟨hp, h'⟩, e'⟩ => e' ▸ hp _ _ h₁.le (by simp) ((h' h).trans hv),
      fun hb => ⟨fun _ => b, ⟨fun _ _ _ _ h => h, fun _ => hb.trans hv.symm⟩, rfl⟩⟩

theorem observation_not_determined {t c a : T} (ht : t ≤ c) (hc : c < a) :
    let e : DatedReport T Bool := ⟨t, t, a, true⟩
    let e' : DatedReport T Bool := ⟨t, a, a, true⟩
    (∀ B k, account B (·.admitted) {e} k = account B (·.admitted) {e'} k) ∧
      Field (account Set.univ (·.observed) {e} c) (· t) = {true} ∧
      Field (account Set.univ (·.observed) {e'} c) (· t) = Set.univ := by
  refine ⟨fun B k => by ext; simp [mem_account_singleton], ?_, ?_⟩ <;> ext b <;>
    simp only [Field.mem_iff, mem_account_singleton, Set.mem_univ, true_and, iff_true, Set.mem_singleton_iff]
  · exact ⟨fun ⟨_, h, e⟩ => e ▸ h ht, fun hb => ⟨fun _ => b, fun _ => hb, rfl⟩⟩
  · exact ⟨fun _ => b, fun h => absurd h hc.not_ge, rfl⟩

theorem redated_or_intervention {s t s' a c : T} (hs : s ≤ t) (ht : t < s') (hc : a ≤ c) :
    let e : DatedReport T Bool := ⟨s, s, a, true⟩
    let redated := account (persists ∅) (·.admitted) {e.redate s'} c
    let intervened := account (persists {s'} ∩ {h | h s' = false}) (·.admitted) {e} c
    Field (account (persists ∅) (·.admitted) {e} c) (· t) = {true} ∧
      Field redated (· t) = Set.univ ∧ (fun _ => true) ∈ redated ∧
      Field intervened (· t) = {true} ∧ ∀ h ∈ intervened, h s = true ∧ h s' = false := by
  intro e redated intervened
  have hconst (I : Set T) : (fun _ => true) ∈ persists I := fun _ _ _ _ _ => rfl
  have hr : (fun _ => true) ∈ redated := mem_account_singleton.2 ⟨hconst _, fun _ => rfl⟩
  refine ⟨?_, Set.eq_univ_of_forall fun b => ?_, hr, ?_, fun h hh => ?_⟩
  · ext b
    simp only [Field.mem_iff, mem_account_singleton, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, ⟨hp, h'⟩, e'⟩ => e' ▸ hp _ _ hs (by simp) (h' hc),
      fun hb => ⟨_, ⟨hconst _, fun _ => rfl⟩, hb.symm⟩⟩
  · cases b
    · refine ⟨fun x => decide (s' ≤ x), mem_account_singleton.2 ⟨fun x y hxy _ hx => ?_, fun _ => ?_⟩, by simp [ht]⟩
      · simp only [decide_eq_true_eq] at hx ⊢; exact hx.trans hxy
      · simp [e, DatedReport.redate]
    · exact ⟨_, hr, rfl⟩
  · ext b
    simp only [Field.mem_iff, intervened, mem_account_singleton, Set.mem_singleton_iff]
    refine ⟨fun ⟨h, ⟨hp, h'⟩, e'⟩ => e' ▸ hp.1 _ _ hs (by simp [ht]) (h' hc), fun hb =>
      ⟨fun x => decide (x < s'), ⟨⟨fun x y hxy hn hx => ?_, by simp⟩, fun _ => ?_⟩, by simp [ht, hb]⟩⟩
    · simp only [decide_eq_true_eq, Set.mem_singleton_iff, forall_eq] at hx hn ⊢
      exact not_le.1 fun h => hn ⟨hx, h⟩
    · simp [e, hs.trans_lt ht]
  · obtain ⟨hp, h'⟩ := mem_account_singleton.1 hh
    exact ⟨h' hc, hp.2⟩

theorem field_congr_dates {B : Set (T → V)} (hB : ∀ h ∈ B, ∀ r : T → T, Monotone r → h ∘ r ∈ B)
    (time : DatedReport T V → T) (L : Set (DatedReport T V)) {c c' t t' : T}
    (hc : ∀ e ∈ L, time e ≤ c ↔ time e ≤ c')
    (ht : ∀ e ∈ L, (t < e.held ↔ t' < e.held) ∧ (e.held < t ↔ e.held < t')) :
    Field (account B time L c) (· t) = Field (account B time L c') (· t') := by
  have key : ∀ {c c' t t' : T}, (∀ e ∈ L, time e ≤ c ↔ time e ≤ c') →
      (∀ e ∈ L, (t < e.held ↔ t' < e.held) ∧ (e.held < t ↔ e.held < t')) →
      Field (account B time L c) (· t) ⊆ Field (account B time L c') (· t') := by
    rintro c c' t t' hc ht _ ⟨h, ⟨hb, hh⟩, rfl⟩
    let r : T → T := fun x => if min t t' ≤ x ∧ x ≤ max t t' then t else x
    refine ⟨h ∘ r, ⟨hB h hb r fun x y hxy => ?_, fun e he => ?_⟩, by simp [r]⟩
    · simp only [r]
      split_ifs <;> grind
    · have := ht e he.1
      have hr : r e.held = e.held := by
        simp only [r]
        split_ifs <;> grind
      simpa [hr] using hh e ⟨he.1, (hc e he.1).2 he.2⟩
  exact (key hc ht).antisymm (key (fun e he => (hc e he).symm) fun e he => ⟨(ht e he).1.symm, (ht e he).2.symm⟩)

theorem rate_bound_not_kept :
    ¬ ∀ h ∈ {h : ℤ → ℤ | ∀ a b, a ≤ b → h b - h a ≤ b - a}, ∀ r : ℤ → ℤ, Monotone r →
      h ∘ r ∈ {h : ℤ → ℤ | ∀ a b, a ≤ b → h b - h a ≤ b - a} := fun H =>
  absurd (H id (fun _ _ _ => le_rfl) (2 * ·) (fun _ _ h => by dsimp only; omega) 0 1 (by decide)) (by decide)

end Cascade.Inquiry.Revision.ReportDates
