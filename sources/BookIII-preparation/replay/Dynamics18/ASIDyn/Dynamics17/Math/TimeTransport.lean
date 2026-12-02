import ASIDyn.Dynamics16.Math.HistDuration
import ASIDyn.Dynamics15.Math.Regroup
import ASIDyn.Dynamics15.Math.Schedule

/-!
# ASIDyn.Dynamics17.Math.TimeTransport — durations carried along a map of actual histories

STATUS: Private candidate of the isolated ASI extension (Dynamics17; not accepted, not promoted; Cascade unchanged).
Real time.  Generic over the two carriers, the operation type and the two dynamics.  No physics.

## What is joined

Dynamics15 (`Math/Transport`) rebuilds an actual history along a `HistMap F` and proves that the presents the image
visits at a time are exactly the images of the presents the original visits then (`HistMap.visits_hist`).
Dynamics16 (`Math/HistDuration`) measures time in a condition through the any-side time set
`h.timesAny P = {t | ∃ v, h.Visits t v ∧ P v}` and its certificate `Dur`.  The join is one equation of sets:

* `HistMap.timesAny_hist`: `(F.hist h).timesAny P = h.timesAny (P ∘ F.f)` — **the time set of a destination
  condition on the mapped history is the time set of its pullback on the source history.**  No premise beyond the
  three map laws; `F.f` need not be injective.
* `HistMap.timesAll_hist`: the same for the all-side set.  This one is also exact as a set, because the image's
  visits are exactly the images of the original's at every time; "nothing visited" is carried too.

## Consequences

| claim | premises | declaration |
|---|---|---|
| exact duration equivalence on every window | none | `HistMap.timeIn_hist_iff` |
| exact equivalence from agreement only at actual visits in the open window | `P (F.f v) ↔ Q v` there | `HistMap.timeIn_hist_of_agree` (via `Dur.congr`) |
| `AtLeast` transported on every history, with or without a certificate | none | `HistMap.atLeast_hist_iff` |
| an exact amount on the image from a certificate on THAT source history | the certificate | `HistMap.atLeast_hist_of_timeIn` |
| all-side duration on the image from the source's any-side duration | window inside the span (coverage) | `HistMap.timeIn_all_hist_iff` |
| the numeric `dur` agrees (read it only with a certificate) | none | `HistMap.dur_hist` |
| the image of a concatenation is the concatenation of the images | none | `HistMap.hist_append` |
| the cut law and the shared-present append law after transport | the part certificates | `HistMap.timeIn_hist_append`, `HistMap.timeIn_hist_append_split` |
| zero-span control: a zero-span tail (for instance a block of equal-time operations at the stop) adds nothing, whatever it visits; a control, since a duration never reads the window endpoint | none | `Hist.timeIn_append_point_iff`, `HistMap.timeIn_hist_append_point_iff` |

**Certificates are per history.**  Every theorem here moves one certificate on one history; none asks for a
certificate on every history of a model.  The set equation itself holds on every history, so `AtLeast` (defined
for every set) is carried unconditionally; an exact amount is carried exactly when the source history has one.

## Regrouping (`ASIMath.Dynamics.Flat3`)

Through the Dynamics15 regroup maps `toFlatMap` (`assoc3`) and `toNestedMap` (`unassoc3`), and their round trip
`toNested_toFlat`:

* `Flat3.toFlat_timeIn`: the flat image spends in `P` exactly what the nested history spends in `P ∘ assoc3`;
* `Flat3.toNested_timeIn`: the converse map, with `P ∘ unassoc3`;
* `Flat3.nested_timeIn_recover`: a nested history's time in `Q` is the flat image's time in `Q ∘ unassoc3`
  (recovery, through the round trip as data, not through a second reconstruction).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Inquiry

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.Readings ASIMath.Duration

universe v v' z

section TimeTransport
variable {V : Type v} {W : Type v'} {O : Type z}
variable {D : Dyn ℝ V} {Ev : O → V → V → Prop} {D' : Dyn ℝ W} {Ev' : O → W → W → Prop}

namespace HistMap

variable (F : HistMap D Ev D' Ev')

/-! ### The set equations -/

/-- **The any-side time set of a destination condition on the mapped history is the any-side time set of its
pullback on the source history.** -/
theorem timesAny_hist {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : W → Prop) :
    (F.hist h).timesAny P = h.timesAny (fun v => P (F.f v)) := by
  ext t
  constructor
  · rintro ⟨w, hw, hp⟩
    obtain ⟨v, hv, rfl⟩ := (F.visits_hist h t w).1 hw
    exact ⟨v, hv, hp⟩
  · rintro ⟨v, hv, hp⟩
    exact ⟨F.f v, (F.visits_hist h t (F.f v)).2 ⟨v, hv, rfl⟩, hp⟩

/-- **The all-side time set is carried exactly as well** (the image visits nothing at `t` iff the source visits
nothing at `t`). -/
theorem timesAll_hist {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : W → Prop) :
    (F.hist h).timesAll P = h.timesAll (fun v => P (F.f v)) := by
  ext t
  constructor
  · intro hall v hv
    exact hall (F.f v) ((F.visits_hist h t (F.f v)).2 ⟨v, hv, rfl⟩)
  · intro hall w hw
    obtain ⟨v, hv, rfl⟩ := (F.visits_hist h t w).1 hw
    exact hall v hv

/-! ### Durations -/

/-- **Exact duration equivalence on every window.** -/
theorem timeIn_hist_iff {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : W → Prop) {s e d : ℝ} :
    (F.hist h).TimeIn P s e d ↔ h.TimeIn (fun v => P (F.f v)) s e d := by
  unfold Hist.TimeIn
  rw [F.timesAny_hist h P]

/-- **The weaker premise**: agreement of the destination condition with a source condition `Q` only at the presents
the source actually visits in the open window. -/
theorem timeIn_hist_of_agree {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : W → Prop) (Q : V → Prop) {s e d : ℝ}
    (hag : ∀ t v, s < t → t < e → h.Visits t v → (P (F.f v) ↔ Q v)) :
    (F.hist h).TimeIn P s e d ↔ h.TimeIn Q s e d := by
  rw [F.timeIn_hist_iff h P]
  have hc : ∀ t, s < t → t < e → (t ∈ h.timesAny (fun v => P (F.f v)) ↔ t ∈ h.timesAny Q) := fun t h1 h2 =>
    ⟨fun ⟨v, hv, hp⟩ => ⟨v, hv, (hag t v h1 h2 hv).1 hp⟩, fun ⟨v, hv, hq⟩ => ⟨v, hv, (hag t v h1 h2 hv).2 hq⟩⟩
  exact ⟨fun hd => hd.congr hc, fun hd => hd.congr fun t h1 h2 => (hc t h1 h2).symm⟩

/-- **`AtLeast` is carried on every history**, certified or not. -/
theorem atLeast_hist_iff {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : W → Prop) {s e τ : ℝ} :
    AtLeast ((F.hist h).timesAny P) s e τ ↔ AtLeast (h.timesAny (fun v => P (F.f v))) s e τ := by
  rw [F.timesAny_hist h P]

/-- **The certified reading at its actual scope**: a certificate on this source history makes "at least `τ`" on the
image the inequality `τ ≤ d`. -/
theorem atLeast_hist_of_timeIn {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : W → Prop) {s e d τ : ℝ}
    (hd : h.TimeIn (fun v => P (F.f v)) s e d) : AtLeast ((F.hist h).timesAny P) s e τ ↔ τ ≤ d :=
  ((F.timeIn_hist_iff h P).2 hd).atLeast_iff

/-- The numeric duration agrees on image and source.  Read it only with a certificate (`dur_eq`). -/
theorem dur_hist {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : W → Prop) (s e : ℝ) :
    dur ((F.hist h).timesAny P) s e = dur (h.timesAny (fun v => P (F.f v))) s e := by
  rw [F.timesAny_hist h P]

/-- **All-side on the image.**  On a window inside the span (coverage), the all-side duration of `P` on the image is
the any-side duration of the pullback on the source (Dynamics16 `timeIn_all_iff`, applied to the image, whose span
is the source's). -/
theorem timeIn_all_hist_iff {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : W → Prop) {s e d : ℝ} (hs : a ≤ s)
    (he : e ≤ c) : Dur ((F.hist h).timesAll P) s e d ↔ h.TimeIn (fun v => P (F.f v)) s e d :=
  (Hist.timeIn_all_iff (F.hist h) P hs he).trans (F.timeIn_hist_iff h P)

/-- **Coverage is used**: past the stop the image's all-side set fills the window, whatever `P` is, while the
pullback's any-side time is `0`.  (Read with `Hist.timesAll_dur_after`, `Hist.timesAny_dur_after`.) -/
theorem all_after_stop {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : W → Prop) {s e : ℝ} (hcs : c ≤ s)
    (hse : s ≤ e) : Dur ((F.hist h).timesAll P) s e (e - s) ∧ h.TimeIn (fun v => P (F.f v)) s e 0 :=
  ⟨Hist.timesAll_dur_after (F.hist h) P hcs hse, Hist.timesAny_dur_after h _ hcs hse⟩

/-! ### Concatenation, cut and a zero-span control -/

/-- **The image of a concatenation is the concatenation of the images**, as data. -/
theorem hist_append : ∀ {a b c : ℝ} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z),
    F.hist (h₁.append h₂) = (F.hist h₁).append (F.hist h₂)
  | _, _, _, _, _, _, Hist.done _ _ _, _ => rfl
  | _, _, _, _, _, _, Hist.seg _ _ _ _ rest, h₂ => by
    have ih := hist_append rest h₂
    simp only [Hist.append, HistMap.hist] at ih ⊢
    rw [ih]
  | _, _, _, _, _, _, Hist.evt _ _ rest, h₂ => by
    have ih := hist_append rest h₂
    simp only [Hist.append, HistMap.hist] at ih ⊢
    rw [ih]

/-- **The shared-present append law after transport**: certificates for the two source parts give the image of the
concatenation its total. -/
theorem timeIn_hist_append {a b c : ℝ} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z) (P : W → Prop)
    {d₁ d₂ : ℝ} (hd₁ : h₁.TimeIn (fun v => P (F.f v)) a b d₁) (hd₂ : h₂.TimeIn (fun v => P (F.f v)) b c d₂) :
    (F.hist (h₁.append h₂)).TimeIn P a c (d₁ + d₂) := by
  rw [F.hist_append]
  exact Hist.timeIn_append _ _ ((F.timeIn_hist_iff h₁ P).2 hd₁) ((F.timeIn_hist_iff h₂ P).2 hd₂)

/-- **The cut at the junction after transport**: every certificate for the image of a concatenation splits at the
shared present into source certificates. -/
theorem timeIn_hist_append_split {a b c : ℝ} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z)
    (P : W → Prop) {d : ℝ} (hd : (F.hist (h₁.append h₂)).TimeIn P a c d) :
    ∃ d₁ d₂, h₁.TimeIn (fun v => P (F.f v)) a b d₁ ∧ h₂.TimeIn (fun v => P (F.f v)) b c d₂ ∧ d = d₁ + d₂ := by
  rw [F.hist_append] at hd
  obtain ⟨d₁, d₂, h1, h2, e⟩ := Hist.timeIn_append_split _ _ hd
  exact ⟨d₁, d₂, (F.timeIn_hist_iff h₁ P).1 h1, (F.timeIn_hist_iff h₂ P).1 h2, e⟩

end HistMap

namespace Hist

/-- **Zero-span control**: appending a history of zero span (for instance a block of equal-time operations) at the
stop `b` changes no duration on `[a, b]`, whatever it visits at that instant.  A control, not a deep law: the block
sits at the window endpoint, which a duration never reads. -/
theorem timeIn_append_point_iff {a b : ℝ} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b b y z)
    {P : V → Prop} {d : ℝ} : (h₁.append h₂).TimeIn P a b d ↔ h₁.TimeIn P a b d := by
  constructor
  · intro hd
    obtain ⟨d₁, d₂, h1, h2, e⟩ := timeIn_append_split h₁ h₂ hd
    rw [e, Dur.eq_zero_of_point h2, add_zero]
    exact h1
  · intro hd
    exact (timeIn_append h₁ h₂ hd (Dur.point _ b)).of_eq (add_zero d)

end Hist

/-- The zero-span control after transport. -/
theorem HistMap.timeIn_hist_append_point_iff (F : HistMap D Ev D' Ev') {a b : ℝ} {x y z : V}
    (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b b y z) (P : W → Prop) {d : ℝ} :
    (F.hist (h₁.append h₂)).TimeIn P a b d ↔ h₁.TimeIn (fun v => P (F.f v)) a b d := by
  rw [F.hist_append, Hist.timeIn_append_point_iff, F.timeIn_hist_iff]

end TimeTransport

end ASIMath.Inquiry

namespace ASIMath.Dynamics.Flat3

open ASIMath ASIMath.Inquiry ASIMath.Duration ASIMath.TimedInput

variable {V₁ V₂ V₃ K₁ K₂ K₃ O : Type} (T : Flat3 V₁ V₂ V₃ K₁ K₂ K₃ O)

/-- **Regroup, nested to flat**: the flat image spends in `P` exactly what the nested history spends in the
reassociated condition `P ∘ assoc3`. -/
theorem toFlat_timeIn {a c : ℝ} {x y : (V₁ × V₂) × V₃} (h : Hist T.nested.dyn T.nested.SEv a c x y)
    (P : V₁ × V₂ × V₃ → Prop) {s e d : ℝ} :
    (T.toFlatMap.hist h).TimeIn P s e d ↔ h.TimeIn (fun v => P (assoc3 v)) s e d :=
  T.toFlatMap.timeIn_hist_iff h P

/-- **Regroup, flat to nested**, with `P ∘ unassoc3`. -/
theorem toNested_timeIn {a c : ℝ} {x y : V₁ × V₂ × V₃} (h : Hist T.dyn T.SEv a c x y)
    (P : (V₁ × V₂) × V₃ → Prop) {s e d : ℝ} :
    (T.toNestedMap.hist h).TimeIn P s e d ↔ h.TimeIn (fun v => P (unassoc3 v)) s e d :=
  T.toNestedMap.timeIn_hist_iff h P

/-- **Recovery through the round trip**: a nested history's time in `Q` is the flat image's time in
`Q ∘ unassoc3`.  The round trip is equality of histories as data (Dynamics15 `toNested_toFlat`). -/
theorem nested_timeIn_recover {a c : ℝ} {x y : (V₁ × V₂) × V₃} (h : Hist T.nested.dyn T.nested.SEv a c x y)
    (Q : (V₁ × V₂) × V₃ → Prop) {s e d : ℝ} :
    h.TimeIn Q s e d ↔ (T.toFlatMap.hist h).TimeIn (fun v => Q (unassoc3 v)) s e d := by
  have e1 := T.toNested_timeIn (T.toFlatMap.hist h) Q (s := s) (e := e) (d := d)
  rw [T.toNested_toFlat h] at e1
  exact e1

/-- The flat side likewise. -/
theorem flat_timeIn_recover {a c : ℝ} {x y : V₁ × V₂ × V₃} (h : Hist T.dyn T.SEv a c x y)
    (P : V₁ × V₂ × V₃ → Prop) {s e d : ℝ} :
    h.TimeIn P s e d ↔ (T.toNestedMap.hist h).TimeIn (fun v => P (assoc3 v)) s e d := by
  have e1 := T.toFlat_timeIn (T.toNestedMap.hist h) P (s := s) (e := e) (d := d)
  rw [T.toFlat_toNested h] at e1
  exact e1

/-- **Regroup and the shared-present append law**: the flat image of a nested concatenation spends the sum of the
reassociated amounts. -/
theorem toFlat_timeIn_append {a b c : ℝ} {x y z : (V₁ × V₂) × V₃} (h₁ : Hist T.nested.dyn T.nested.SEv a b x y)
    (h₂ : Hist T.nested.dyn T.nested.SEv b c y z) (P : V₁ × V₂ × V₃ → Prop) {d₁ d₂ : ℝ}
    (hd₁ : h₁.TimeIn (fun v => P (assoc3 v)) a b d₁) (hd₂ : h₂.TimeIn (fun v => P (assoc3 v)) b c d₂) :
    (T.toFlatMap.hist (h₁.append h₂)).TimeIn P a c (d₁ + d₂) :=
  T.toFlatMap.timeIn_hist_append h₁ h₂ P hd₁ hd₂

end ASIMath.Dynamics.Flat3
