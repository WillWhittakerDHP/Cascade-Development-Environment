import ASIDyn.Dynamics16.Math.Duration
import ASIDyn.Dynamics14.Math.Observe

/-!
# ASIDyn.Dynamics16.Math.HistDuration — time spent in a condition along an actual history

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics16 construction.  Real time.  Generic over the presents `V`, the operations `O` and the dynamics `D`.

## Four different things

For an actual history `h : Hist D Ev a c x y` (Dynamics13) and a condition `P` on presents:

| notion | object | declaration |
|---|---|---|
| elapsed span | `c − a` | `Hist.le` (inherited) |
| occurrence at an instant | some present visited at `t` satisfies `P` | `t ∈ h.timesAny P` |
| holding throughout a window | every present visited in `[s, e]` satisfies `P` | `Hist.Throughout` |
| total time in the condition | `Dur (h.timesAny P) s e d` | `Hist.TimeIn` |

`h.timesAny P` is the set of times at which **some** visited present satisfies `P` (the any-side reading);
`h.timesAll P` the set of times at which **every** visited present does (the all-side reading).  At an operation
stamp several presents are visited (Dynamics14 `visits_side_of_step`), so the two readings can differ there.

## What is proved

* **Any-side against all-side** (`Hist.timeIn_all_iff`).  On a window inside the span the two time sets differ
  only at operation stamps, finitely many, so they have the same duration.  Coverage is used: outside the span
  nothing is visited, so the all-side set contains every instant there vacuously (`Hist.mem_timesAll_outside`)
  and on a window past the stop it occupies the whole window (`Hist.timesAll_dur_after`) while the any-side set
  occupies nothing (`Hist.timesAny_dur_after`).
* **Empty history and zero span** (`Hist.timeIn_done`, `Hist.timeIn_eq_zero_of_point`).  The standalone `done`
  and every nonempty history of zero span spend time `0` in every condition.
* **Concatenation through the actual intermediate present** (`Hist.timeIn_append`, `Hist.timeIn_append_split`,
  `Hist.timeIn_append_eq`).  Durations add; and every certificate for the whole cuts at the junction.
* **Internal cut** (`Hist.timeIn_split`, from `Dur.split`), and **refinement through a shared witness**
  (`Hist.refine`, `Hist.timeIn_refine_iff`): cutting one segment into two at an instant of its own profile, joined
  by the present it visits there, does not change any duration.  More generally durations read only `Visits`
  (`Hist.timeIn_congr_visits`).
* **Throughout and nowhere** (`Hist.timeIn_eq_span_of_throughout`, `Hist.timeIn_eq_zero_of_never`), **only at
  operation stamps** (`Hist.timeIn_eq_zero_of_stamps`: a condition that holds only at events occupies `0`), and
  **positive time needs an interior occurrence** (`Hist.exists_visit_of_timeIn_pos`).
* **Exact accumulation for a channel constant on each segment** (`Hist.timeIn_scan`): the sum of the lengths of
  the segments on which the condition holds; event pieces contribute `0`.
* **Exact accumulation from an exact typed log** (`Hist.timeIn_logScan`, `Hist.timeIn_of_log`): for a two-valued
  channel constant on each closed segment and a step law `g` (the channel after an operation is a function of the
  operation and the channel before), the total is computed from the start value, the start and stop times and
  the exact log alone.  Several entries with one stamp add no time between them, but the step law composes in
  log order, so **their order at one stamp still decides the total** (`Interp/Furnace.lean`, `order_mixed`).  **A reduced monitor** (`logScan_filter`): entries of
  operations that never change the channel may be dropped; coverage of every other operation, in order, is the
  premise.
* **Recovery from the retained readings** (`Hist.timeIn_iff_seen`, `Hist.timeIn_all_iff_seenAll`).  When the
  condition factors through the retained key, the any-side time set is the set of times at which the retained
  record shows, through the Dynamics14 `Window.at` window, a value satisfying the condition.  This uses the
  at-time readings on the open window only.  What it does not use is equally exact: the first and last values and
  the typed log are not enough (`Interp/Basin.lean`, `same_log_same_ends_unequal`).

## What is not claimed

* No duration exists for an arbitrary condition along an arbitrary admissible history.  `TimeIn` asks for a
  certificate; `timeIn_scan`, `timeIn_logScan` and the applications produce one from stated premises.
* A duration is not a longest run, and is not the occurrence or all-read truth at any one instant.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Inquiry

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.Readings ASIMath.Duration

universe v w z

section TimeIn
variable {V : Type v} {K : Type w} {O : Type z} {D : Dyn ℝ V} {Ev : O → V → V → Prop}

namespace Hist

/-- **Any-side time set**: the times at which some visited present satisfies `P`. -/
def timesAny {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : V → Prop) : Set ℝ :=
  {t | ∃ v, h.Visits t v ∧ P v}

/-- **All-side time set**: the times at which every visited present satisfies `P`.  Vacuous where nothing is
visited, in particular outside the span. -/
def timesAll {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : V → Prop) : Set ℝ :=
  {t | ∀ v, h.Visits t v → P v}

/-- **Time spent in a condition**: the any-side time set of `P` occupies `d` of the window `[s, e]`. -/
abbrev TimeIn {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : V → Prop) (s e d : ℝ) : Prop :=
  Dur (h.timesAny P) s e d

/-- **Holding throughout a window**: every present visited in `[s, e]` satisfies `P`. -/
def Throughout {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : V → Prop) (s e : ℝ) : Prop :=
  ∀ t v, s ≤ t → t ≤ e → h.Visits t v → P v

/-- The operation stamps of a history, with repetitions. -/
def stamps {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) : List ℝ := h.ops.map Prod.fst

theorem mem_stamps_iff {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (t : ℝ) : t ∈ h.stamps ↔ h.StepAt t := by
  rw [stepAt_iff_ops]
  constructor
  · intro ht
    obtain ⟨e, he, e'⟩ := List.mem_map.1 ht
    exact ⟨e.2, by rw [← e']; exact he⟩
  · rintro ⟨o, ho⟩
    exact List.mem_map.2 ⟨(t, o), ho, rfl⟩

/-! ### Any-side against all-side -/

/-- **Outside the span** the all-side set holds vacuously and the any-side set fails. -/
theorem mem_timesAll_outside {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : V → Prop) {t : ℝ}
    (ht : t < a ∨ c < t) : t ∈ h.timesAll P ∧ t ∉ h.timesAny P := by
  have hn : ∀ v, ¬ h.Visits t v := fun v hv => by
    have := visits_time h hv
    rcases ht with ht | ht <;> linarith [this.1, this.2]
  exact ⟨fun v hv => absurd hv (hn v), fun ⟨v, hv, _⟩ => hn v hv⟩

/-- **Inside the span, away from operation stamps, the two readings agree.** -/
theorem mem_any_iff_all {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : V → Prop) {t : ℝ} (h1 : a ≤ t)
    (h2 : t ≤ c) (hn : ¬ h.StepAt t) : t ∈ h.timesAny P ↔ t ∈ h.timesAll P := by
  constructor
  · rintro ⟨v, hv, hp⟩ w hw
    rw [← visits_unique_of_no_step h hn hv hw]
    exact hp
  · intro hall
    obtain ⟨v, hv⟩ := visits_exists h h1 h2
    exact ⟨v, hv, hall v hv⟩

/-- **The any-side and all-side durations are equal on a window inside the span.**  The two time sets differ only
at the finitely many operation stamps. -/
theorem timeIn_all_iff {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : V → Prop) {s e d : ℝ} (hs : a ≤ s)
    (he : e ≤ c) : Dur (h.timesAll P) s e d ↔ h.TimeIn P s e d := by
  have hc : ∀ t, s < t → t < e → t ∉ h.stamps → (t ∈ h.timesAll P ↔ t ∈ h.timesAny P) := fun t a' b hl =>
    (mem_any_iff_all h P (by linarith) (by linarith) fun hst => hl ((mem_stamps_iff h t).2 hst)).symm
  exact ⟨fun hd => hd.modify_list _ hc, fun hd => hd.modify_list _ fun t a' b hl => (hc t a' b hl).symm⟩

/-- **Past the stop the all-side set occupies the whole window** (coverage fails there). -/
theorem timesAll_dur_after {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : V → Prop) {s e : ℝ} (hcs : c ≤ s)
    (hse : s ≤ e) : Dur (h.timesAll P) s e (e - s) :=
  Dur.full hse fun _ a' _ => (mem_timesAll_outside h P (Or.inr (lt_of_le_of_lt hcs a'))).1

/-- **Past the stop the any-side set occupies nothing.** -/
theorem timesAny_dur_after {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (P : V → Prop) {s e : ℝ} (hcs : c ≤ s)
    (hse : s ≤ e) : h.TimeIn P s e 0 :=
  Dur.empty hse fun _ a' _ => (mem_timesAll_outside h P (Or.inr (lt_of_le_of_lt hcs a'))).2

/-! ### Empty history, zero span -/

/-- **The empty history spends time `0` in every condition**, and it has a certificate. -/
theorem timeIn_done (a : ℝ) (x : V) (hx : D.Φ x) (P : V → Prop) :
    (done (Ev := Ev) a x hx).TimeIn P a a 0 :=
  Dur.point _ a

/-- **Every history of zero span spends time `0`**, however many pieces it has. -/
theorem timeIn_eq_zero_of_point {a : ℝ} {x y : V} (h : Hist D Ev a a x y) {P : V → Prop} {d : ℝ}
    (hd : h.TimeIn P a a d) : d = 0 :=
  Dur.eq_zero_of_point hd

/-! ### Concatenation, cut, refinement -/

theorem visits_append_iff : ∀ {a b c : ℝ} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z) (t : ℝ)
    (v : V), (h₁.append h₂).Visits t v ↔ h₁.Visits t v ∨ h₂.Visits t v
  | _, _, _, _, _, _, done _ _ _, h₂, t, v => by
    constructor
    · intro hv; exact Or.inr hv
    · rintro (⟨rfl, rfl⟩ | hv)
      · exact visits_start h₂
      · exact hv
  | _, _, _, _, _, _, seg p hab hp hx rest, h₂, t, v => by
    show (_ ∨ (rest.append h₂).Visits t v) ↔ (_ ∨ rest.Visits t v) ∨ _
    rw [visits_append_iff rest h₂ t v]
    exact or_assoc.symm
  | _, _, _, _, _, _, evt o hE rest, h₂, t, v => by
    show (_ ∨ (rest.append h₂).Visits t v) ↔ (_ ∨ rest.Visits t v) ∨ _
    rw [visits_append_iff rest h₂ t v]
    exact or_assoc.symm

/-- Durations read only the visited presents. -/
theorem timeIn_congr_visits {a c a' c' : ℝ} {x y x' y' : V} (h : Hist D Ev a c x y) (h' : Hist D Ev a' c' x' y')
    (hv : ∀ t v, h.Visits t v ↔ h'.Visits t v) {P : V → Prop} {s e d : ℝ} :
    h.TimeIn P s e d ↔ h'.TimeIn P s e d :=
  ⟨fun hd => hd.congr fun t _ _ => ⟨fun ⟨v, h1, h2⟩ => ⟨v, (hv t v).1 h1, h2⟩, fun ⟨v, h1, h2⟩ => ⟨v, (hv t v).2 h1, h2⟩⟩,
    fun hd => hd.congr fun t _ _ => ⟨fun ⟨v, h1, h2⟩ => ⟨v, (hv t v).2 h1, h2⟩, fun ⟨v, h1, h2⟩ => ⟨v, (hv t v).1 h1, h2⟩⟩⟩

/-- **Additivity on concatenation through the actual intermediate present.** -/
theorem timeIn_append {a b c : ℝ} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z) {P : V → Prop}
    {d₁ d₂ : ℝ} (hd₁ : h₁.TimeIn P a b d₁) (hd₂ : h₂.TimeIn P b c d₂) : (h₁.append h₂).TimeIn P a c (d₁ + d₂) := by
  refine Dur.cat (hd₁.congr fun t _ htb => ?_) (hd₂.congr fun t hbt _ => ?_)
  · constructor
    · rintro ⟨v, hv, hp⟩; exact ⟨v, (visits_append_iff h₁ h₂ t v).2 (Or.inl hv), hp⟩
    · rintro ⟨v, hv, hp⟩
      rcases (visits_append_iff h₁ h₂ t v).1 hv with hv | hv
      · exact ⟨v, hv, hp⟩
      · exact absurd (visits_time h₂ hv).1 (not_le.2 htb)
  · constructor
    · rintro ⟨v, hv, hp⟩; exact ⟨v, (visits_append_iff h₁ h₂ t v).2 (Or.inr hv), hp⟩
    · rintro ⟨v, hv, hp⟩
      rcases (visits_append_iff h₁ h₂ t v).1 hv with hv | hv
      · exact absurd (visits_time h₁ hv).2 (not_le.2 hbt)
      · exact ⟨v, hv, hp⟩

/-- **Every certificate for a concatenation cuts at the junction** into certificates for the two parts. -/
theorem timeIn_append_split {a b c : ℝ} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z)
    {P : V → Prop} {d : ℝ} (hd : (h₁.append h₂).TimeIn P a c d) :
    ∃ d₁ d₂, h₁.TimeIn P a b d₁ ∧ h₂.TimeIn P b c d₂ ∧ d = d₁ + d₂ := by
  obtain ⟨d₁, d₂, hd₁, hd₂, e⟩ := hd.split b h₁.le h₂.le
  refine ⟨d₁, d₂, hd₁.congr fun t _ htb => ?_, hd₂.congr fun t hbt _ => ?_, e⟩
  · constructor
    · rintro ⟨v, hv, hp⟩
      rcases (visits_append_iff h₁ h₂ t v).1 hv with hv | hv
      · exact ⟨v, hv, hp⟩
      · exact absurd (visits_time h₂ hv).1 (not_le.2 htb)
    · rintro ⟨v, hv, hp⟩; exact ⟨v, (visits_append_iff h₁ h₂ t v).2 (Or.inl hv), hp⟩
  · constructor
    · rintro ⟨v, hv, hp⟩
      rcases (visits_append_iff h₁ h₂ t v).1 hv with hv | hv
      · exact absurd (visits_time h₁ hv).2 (not_le.2 hbt)
      · exact ⟨v, hv, hp⟩
    · rintro ⟨v, hv, hp⟩; exact ⟨v, (visits_append_iff h₁ h₂ t v).2 (Or.inr hv), hp⟩

/-- With uniqueness: the time a concatenation spends is the sum of the times of its parts. -/
theorem timeIn_append_eq {a b c : ℝ} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z) {P : V → Prop}
    {d d₁ d₂ : ℝ} (hd : (h₁.append h₂).TimeIn P a c d) (hd₁ : h₁.TimeIn P a b d₁) (hd₂ : h₂.TimeIn P b c d₂) :
    d = d₁ + d₂ :=
  Dur.unique hd (timeIn_append h₁ h₂ hd₁ hd₂)

/-- **Internal cut of a history's window.** -/
theorem timeIn_split {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) {P : V → Prop} {s e d : ℝ} (hd : h.TimeIn P s e d)
    {m : ℝ} (h1 : s ≤ m) (h2 : m ≤ e) : ∃ d₁ d₂, h.TimeIn P s m d₁ ∧ h.TimeIn P m e d₂ ∧ d = d₁ + d₂ :=
  hd.split m h1 h2

/-- **Refinement through a shared witness**: one segment on `[a, b]` cut at `m` into two segments of the same
profile, joined by the present `p m` that both visit. -/
def refine {a b c m : ℝ} {x y : V} (p : ℝ → V) (ham : a ≤ m) (hmb : m ≤ b) (hp : D.L.Adm a b p) (hx : p a = x)
    (rest : Hist D Ev b c (p b) y) : Hist D Ev a c x y :=
  seg p ham (D.L.mono (le_refl a) ham hmb hp) hx (seg p hmb (D.L.mono ham hmb (le_refl b) hp) rfl rest)

theorem refine_visits_iff {a b c m : ℝ} {x y : V} (p : ℝ → V) (ham : a ≤ m) (hmb : m ≤ b) (hp : D.L.Adm a b p)
    (hx : p a = x) (rest : Hist D Ev b c (p b) y) (t : ℝ) (v : V) :
    (refine p ham hmb hp hx rest).Visits t v ↔ (seg p (le_trans ham hmb) hp hx rest).Visits t v := by
  show ((a ≤ t ∧ t ≤ m ∧ v = p t) ∨ (m ≤ t ∧ t ≤ b ∧ v = p t) ∨ rest.Visits t v) ↔
    ((a ≤ t ∧ t ≤ b ∧ v = p t) ∨ rest.Visits t v)
  constructor
  · rintro (⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | hv)
    · exact Or.inl ⟨h1, le_trans h2 hmb, e⟩
    · exact Or.inl ⟨le_trans ham h1, h2, e⟩
    · exact Or.inr hv
  · rintro (⟨h1, h2, e⟩ | hv)
    · rcases le_total t m with htm | hmt
      · exact Or.inl ⟨h1, htm, e⟩
      · exact Or.inr (Or.inl ⟨hmt, h2, e⟩)
    · exact Or.inr (Or.inr hv)

/-- **Refinement does not change any duration.** -/
theorem timeIn_refine_iff {a b c m : ℝ} {x y : V} (p : ℝ → V) (ham : a ≤ m) (hmb : m ≤ b) (hp : D.L.Adm a b p)
    (hx : p a = x) (rest : Hist D Ev b c (p b) y) {P : V → Prop} {s e d : ℝ} :
    (refine p ham hmb hp hx rest).TimeIn P s e d ↔ (seg p (le_trans ham hmb) hp hx rest).TimeIn P s e d :=
  timeIn_congr_visits _ _ (refine_visits_iff p ham hmb hp hx rest)

/-! ### Throughout, nowhere, only at events, occurrence -/

/-- **Holding throughout a window inside the span gives the whole window.** -/
theorem timeIn_eq_span_of_throughout {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) {P : V → Prop} {s e d : ℝ}
    (hs : a ≤ s) (he : e ≤ c) (hth : h.Throughout P s e) (hd : h.TimeIn P s e d) : d = e - s :=
  hd.eq_span_of_full fun t h1 h2 => by
    obtain ⟨v, hv⟩ := visits_exists h (by linarith) (by linarith)
    exact ⟨v, hv, hth t v (le_of_lt h1) (le_of_lt h2) hv⟩

/-- **Never visited in the open window gives `0`.** -/
theorem timeIn_eq_zero_of_never {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) {P : V → Prop} {s e d : ℝ}
    (hn : ∀ t v, s < t → t < e → h.Visits t v → ¬ P v) (hd : h.TimeIn P s e d) : d = 0 :=
  hd.eq_zero_of_empty fun t h1 h2 ⟨v, hv, hp⟩ => hn t v h1 h2 hv hp

/-- **A condition that holds only at operation stamps occupies `0`.**  An occurrence at an event instant is not
time spent. -/
theorem timeIn_eq_zero_of_stamps {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) {P : V → Prop} {s e d : ℝ}
    (hst : ∀ t v, s < t → t < e → h.Visits t v → P v → h.StepAt t) (hd : h.TimeIn P s e d) : d = 0 :=
  hd.eq_zero_of_finite h.stamps fun t h1 h2 ⟨v, hv, hp⟩ => (mem_stamps_iff h t).2 (hst t v h1 h2 hv hp)

/-- **Positive time needs an interior visit satisfying the condition.**  The converse fails: an occurrence at an
instant gives no time (`timeIn_eq_zero_of_stamps`). -/
theorem exists_visit_of_timeIn_pos {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) {P : V → Prop} {s e d : ℝ}
    (hd : h.TimeIn P s e d) (hpos : 0 < d) : ∃ t v, s < t ∧ t < e ∧ h.Visits t v ∧ P v := by
  obtain ⟨t, h1, h2, v, hv, hp⟩ := hd.exists_mem_of_pos hpos
  exact ⟨t, v, h1, h2, hv, hp⟩

/-! ### Exact accumulation for a condition constant on each segment -/

/-- The condition is constant on the open interior of every segment of the history. -/
def SegConst (P : V → Prop) : {a c : ℝ} → {x y : V} → Hist D Ev a c x y → Prop
  | _, _, _, _, done _ _ _ => True
  | a, _, _, _, seg (b := b) p _ _ _ rest => (∀ t, a < t → t < b → (P (p t) ↔ P (p a))) ∧ SegConst P rest
  | _, _, _, _, evt _ _ rest => SegConst P rest

/-- **The segment scan**: the sum of the lengths of the segments on which the condition holds (read at the
segment's start).  Events contribute `0`. -/
noncomputable def scan (P : V → Prop) [DecidablePred P] : {a c : ℝ} → {x y : V} → Hist D Ev a c x y → ℝ
  | _, _, _, _, done _ _ _ => 0
  | a, _, _, _, seg (b := b) p _ _ _ rest => (if P (p a) then b - a else 0) + scan P rest
  | _, _, _, _, evt _ _ rest => scan P rest

/-- On the open interior of the first segment only that segment is visited. -/
theorem mem_timesAny_seg_head {a b c : ℝ} {x y : V} {p : ℝ → V} {hab : a ≤ b} {hp : D.L.Adm a b p} {hx : p a = x}
    {rest : Hist D Ev b c (p b) y} {P : V → Prop} {t : ℝ} (h1 : a < t) (h2 : t < b) :
    t ∈ (seg p hab hp hx rest).timesAny P ↔ P (p t) := by
  constructor
  · rintro ⟨v, ⟨_, _, rfl⟩ | hv, hpv⟩
    · exact hpv
    · exact absurd (visits_time rest hv).1 (not_le.2 h2)
  · intro hpt
    exact ⟨p t, Or.inl ⟨le_of_lt h1, le_of_lt h2, rfl⟩, hpt⟩

/-- After the first segment only the rest is visited. -/
theorem mem_timesAny_seg_tail {a b c : ℝ} {x y : V} {p : ℝ → V} {hab : a ≤ b} {hp : D.L.Adm a b p}
    {hx : p a = x} {rest : Hist D Ev b c (p b) y} {P : V → Prop} {t : ℝ} (h1 : b < t) :
    t ∈ (seg p hab hp hx rest).timesAny P ↔ t ∈ rest.timesAny P := by
  constructor
  · rintro ⟨v, ⟨_, h2, _⟩ | hv, hpv⟩
    · exact absurd h2 (not_le.2 h1)
    · exact ⟨v, hv, hpv⟩
  · rintro ⟨v, hv, hpv⟩
    exact ⟨v, Or.inr hv, hpv⟩

/-- Away from the event instant only the rest is visited. -/
theorem mem_timesAny_evt {a c : ℝ} {x z y : V} {o : O} {hE : Ev o x z} {rest : Hist D Ev a c z y} {P : V → Prop}
    {t : ℝ} (ht : t ≠ a) : t ∈ (evt o hE rest).timesAny P ↔ t ∈ rest.timesAny P := by
  constructor
  · rintro ⟨v, ⟨e, _⟩ | hv, hpv⟩
    · exact absurd e ht
    · exact ⟨v, hv, hpv⟩
  · rintro ⟨v, hv, hpv⟩
    exact ⟨v, Or.inr hv, hpv⟩

/-- **Exact accumulation for a condition constant on each segment.** -/
theorem timeIn_scan (P : V → Prop) [DecidablePred P] :
    ∀ {a c : ℝ} {x y : V} (h : Hist D Ev a c x y), h.SegConst P → h.TimeIn P a c (h.scan P)
  | _, _, _, _, done a _ _, _ => Dur.point _ a
  | a, _, _, _, seg (b := b) p hab hp hx rest, hc => by
    have ih := timeIn_scan P rest hc.2
    have head : Dur ((seg p hab hp hx rest).timesAny P) a b (if P (p a) then b - a else 0) := by
      by_cases hpa : P (p a)
      · rw [ite_eq_left hpa]
        exact Dur.full hab fun t h1 h2 => (mem_timesAny_seg_head h1 h2).2 ((hc.1 t h1 h2).2 hpa)
      · rw [ite_eq_right hpa]
        exact Dur.empty hab fun t h1 h2 ht => hpa ((hc.1 t h1 h2).1 ((mem_timesAny_seg_head h1 h2).1 ht))
    exact Dur.cat head (ih.congr fun t h1 _ => (mem_timesAny_seg_tail h1).symm)
  | a, _, _, _, evt o hE rest, hc => by
    have ih := timeIn_scan P rest hc
    exact ih.congr fun t h1 _ => (mem_timesAny_evt (ne_of_gt h1)).symm

/-! ### Exact accumulation from an exact typed log -/

/-- A two-valued channel is constant on every closed segment. -/
def SegConstB (q : V → Bool) : {a c : ℝ} → {x y : V} → Hist D Ev a c x y → Prop
  | _, _, _, _, done _ _ _ => True
  | a, _, _, _, seg (b := b) p _ _ _ rest => (∀ t, a ≤ t → t ≤ b → q (p t) = q (p a)) ∧ SegConstB q rest
  | _, _, _, _, evt _ _ rest => SegConstB q rest

/-- **The log scan.**  From the channel value `β` at time `t`, the stop time `c` and the remaining timed log:
each gap during which the channel is `true` adds its length; each entry updates the channel by the step law `g`.
Repeated entries at one stamp add `0`. -/
def logScan (g : O → Bool → Bool) : Bool → ℝ → ℝ → List (ℝ × O) → ℝ
  | β, t, c, [] => if β = true then c - t else 0
  | β, t, c, (s, o) :: l => (if β = true then s - t else 0) + logScan g (g o β) s c l

/-- Moving the clock forward to `b` within the current gap. -/
theorem logScan_shift (g : O → Bool → Bool) (β : Bool) (a b c : ℝ) (l : List (ℝ × O)) :
    logScan g β a c l = (if β = true then b - a else 0) + logScan g β b c l := by
  cases l with
  | nil => simp only [logScan]; split_ifs <;> ring
  | cons e l => obtain ⟨s, o⟩ := e; simp only [logScan]; split_ifs <;> ring

/-- **Exact accumulation from the exact typed log.**  For a two-valued channel `q` constant on each closed segment
and a step law `g` (`q` after a step of `o` is `g o` of `q` before), the time with `q = true` over the span is the
log scan from the start value. -/
theorem timeIn_logScan (q : V → Bool) (g : O → Bool → Bool) (hg : ∀ o u w, Ev o u w → q w = g o (q u)) :
    ∀ {a c : ℝ} {x y : V} (h : Hist D Ev a c x y), h.SegConstB q →
      h.TimeIn (fun v => q v = true) a c (logScan g (q x) a c h.ops)
  | _, _, _, _, done a x _, _ => by
    show Dur _ a a (logScan g (q x) a a [])
    simp only [logScan, sub_self, ite_self]
    exact Dur.point _ a
  | a, _, x, _, seg (b := b) p hab hp hx rest, hc => by
    have ih := timeIn_logScan q g hg rest hc.2
    have hb : q (p b) = q x := (hc.1 b hab (le_refl b)).trans (congrArg q hx)
    rw [hb] at ih
    show Dur _ a _ (logScan g (q x) a _ rest.ops)
    rw [logScan_shift g (q x) a b]
    have head : Dur ((seg p hab hp hx rest).timesAny fun v => q v = true) a b (if q x = true then b - a else 0) := by
      by_cases hqa : q x = true
      · rw [ite_eq_left hqa]
        exact Dur.full hab fun t h1 h2 => (mem_timesAny_seg_head h1 h2).2
          (((hc.1 t (le_of_lt h1) (le_of_lt h2)).trans (congrArg q hx)).trans hqa)
      · rw [ite_eq_right hqa]
        exact Dur.empty hab fun t h1 h2 ht => hqa
          ((((hc.1 t (le_of_lt h1) (le_of_lt h2)).trans (congrArg q hx)).symm.trans
            ((mem_timesAny_seg_head h1 h2).1 ht)))
    exact Dur.cat head (ih.congr fun t h1 _ => (mem_timesAny_seg_tail h1).symm)
  | a, _, x, _, evt (z := z) o hE rest, hc => by
    have ih := timeIn_logScan q g hg rest hc
    show Dur _ a _ (logScan g (q x) a _ ((a, o) :: rest.ops))
    simp only [logScan, sub_self, ite_self, zero_add]
    rw [← hg o x z hE]
    exact ih.congr fun t h1 _ => (mem_timesAny_evt (ne_of_gt h1)).symm

/-- **From a record**: the specified start value and an exact timed log determine the total. -/
theorem timeIn_of_log (q : V → Bool) (g : O → Bool → Bool) (hg : ∀ o u w, Ev o u w → q w = g o (q u))
    {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (hc : h.SegConstB q) {β : Bool} (hβ : q x = β)
    {l : List (ℝ × O)} (hl : h.ops = l) : h.TimeIn (fun v => q v = true) a c (logScan g β a c l) := by
  rw [← hβ, ← hl]
  exact timeIn_logScan q g hg h hc

end Hist

/-- **A reduced monitor.**  Entries of operations that never change the channel can be dropped: if `keep o = false`
implies `g o = id`, the scan of the filtered log equals the scan of the full log.  The premise is coverage of every
other operation, in order, which the filter states exactly. -/
theorem logScan_filter {O : Type z} (g : O → Bool → Bool) (keep : O → Bool)
    (hk : ∀ o, keep o = false → ∀ β, g o β = β) :
    ∀ (β : Bool) (t c : ℝ) (l : List (ℝ × O)),
      Hist.logScan g β t c (l.filter fun e => keep e.2) = Hist.logScan g β t c l
  | β, t, c, [] => rfl
  | β, t, c, (s, o) :: l => by
    by_cases ho : keep o = true
    · rw [List.filter_cons_of_pos (by simpa using ho)]
      simp only [Hist.logScan]
      rw [logScan_filter g keep hk (g o β) s c l]
    · have hf : keep o = false := by simpa using ho
      rw [List.filter_cons_of_neg (by simpa using ho)]
      rw [logScan_filter g keep hk β t c l]
      simp only [Hist.logScan]
      rw [hk o hf β, Hist.logScan_shift g β t s c l]

namespace Hist

/-! ### Recovery from the retained readings -/

/-- The times at which a retained record shows, through the `at` window, a value satisfying `Q`. -/
def _root_.ASIMath.Inquiry.Retained.timesSeen {K : Type w} {O : Type z} (ρ : Retained ℝ K O) (Q : K → Prop) :
    Set ℝ := {t | ∃ k, ρ.Sees (Window.at t) k ∧ Q k}

/-- The times at which every value a retained record shows through the `at` window satisfies `Q`. -/
def _root_.ASIMath.Inquiry.Retained.timesSeenAll {K : Type w} {O : Type z} (ρ : Retained ℝ K O) (Q : K → Prop) :
    Set ℝ := {t | ∀ k, ρ.Sees (Window.at t) k → Q k}

/-- **The any-side time set is read off the retained at-time readings** when the condition factors through the
key. -/
theorem timesAny_eq_seen (π : V → K) {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) {P : V → Prop} {Q : K → Prop}
    (hPQ : ∀ v, P v ↔ Q (π v)) : h.timesAny P = (h.retained π).timesSeen Q := by
  ext t
  constructor
  · rintro ⟨v, hv, hp⟩
    exact ⟨π v, (sees_retained_iff π h (Window.at t) (π v)).2 ⟨v, hv, rfl⟩, (hPQ v).1 hp⟩
  · rintro ⟨k, hk, hq⟩
    obtain ⟨v, hv, e⟩ := (sees_retained_iff π h (Window.at t) k).1 hk
    exact ⟨v, hv, (hPQ v).2 (e ▸ hq)⟩

/-- The all-side time set likewise. -/
theorem timesAll_eq_seenAll (π : V → K) {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) {P : V → Prop} {Q : K → Prop}
    (hPQ : ∀ v, P v ↔ Q (π v)) : h.timesAll P = (h.retained π).timesSeenAll Q := by
  ext t
  constructor
  · intro hall k hk
    obtain ⟨v, hv, e⟩ := (sees_retained_iff π h (Window.at t) k).1 hk
    exact e ▸ (hPQ v).1 (hall v hv)
  · intro hall v hv
    exact (hPQ v).2 (hall (π v) ((sees_retained_iff π h (Window.at t) (π v)).2 ⟨v, hv, rfl⟩))

/-- **Duration from the retained readings.**  Same window, no further premise. -/
theorem timeIn_iff_seen (π : V → K) {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) {P : V → Prop} {Q : K → Prop}
    (hPQ : ∀ v, P v ↔ Q (π v)) {s e d : ℝ} : h.TimeIn P s e d ↔ Dur ((h.retained π).timesSeen Q) s e d := by
  unfold TimeIn
  rw [timesAny_eq_seen π h hPQ]

/-- **Duration from the all-side retained readings**, on a window inside the span. -/
theorem timeIn_all_iff_seenAll (π : V → K) {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) {P : V → Prop}
    {Q : K → Prop} (hPQ : ∀ v, P v ↔ Q (π v)) {s e d : ℝ} (hs : a ≤ s) (he : e ≤ c) :
    h.TimeIn P s e d ↔ Dur ((h.retained π).timesSeenAll Q) s e d := by
  rw [← timesAll_eq_seenAll π h hPQ]
  exact (timeIn_all_iff h P hs he).symm

end Hist

end TimeIn

end ASIMath.Inquiry
