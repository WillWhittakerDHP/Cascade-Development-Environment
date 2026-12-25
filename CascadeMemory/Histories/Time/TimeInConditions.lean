import CascadeMemory.Histories.Time.SegmentedHistories
import CascadeMemory.Histories.Time.WindowDurations

/-!
# Time spent in a condition along a history

A condition holds at an instant if it holds at some value visited then (`Hist.timesAny`) or at every one
(`Hist.timesAll`).  Within the span the two readings differ at the dates of steps alone, so they occupy the same time
(`Hist.timeIn_all_iff`).  The time spent in a condition is determined by the visits (`Hist.timeIn_congr_visits`), and
adds up over two histories that join (`Hist.timeIn_append`).  A condition that is constant inside each segment has a
duration, the sum of the lengths of the segments on which it holds (`Hist.timeIn_scan`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.Hist

variable {V O : Type*} {D : SegmentLaw ℝ V} {Ev : O → V → V → Prop} {a b c s e d t : ℝ} {x y z : V} {P : V → Prop}

/-- The times at which some visited value satisfies `P`. -/
def timesAny (h : Hist D Ev a c x y) (P : V → Prop) : Set ℝ := {t | ∃ v, h.Visits t v ∧ P v}

/-- The times at which every visited value satisfies `P`; every time outside the span is one. -/
def timesAll (h : Hist D Ev a c x y) (P : V → Prop) : Set ℝ := {t | ∀ v, h.Visits t v → P v}

/-- The condition `P` occupies the time `d` of the window `[s, e]`. -/
abbrev TimeIn (h : Hist D Ev a c x y) (P : V → Prop) (s e d : ℝ) : Prop := Dur (h.timesAny P) s e d

/-- Every value visited in the window `[s, e]` satisfies `P`. -/
def Throughout (h : Hist D Ev a c x y) (P : V → Prop) (s e : ℝ) : Prop := ∀ t v, s ≤ t → t ≤ e → h.Visits t v → P v

/-- The times of the steps, in order and with repetitions. -/
def stamps (h : Hist D Ev a c x y) : List ℝ := h.ops.map Prod.fst

theorem mem_stamps_iff (h : Hist D Ev a c x y) (t : ℝ) : t ∈ h.stamps ↔ h.StepAt t := by
  rw [stepAt_iff_ops, stamps, List.mem_map]

theorem mem_any_iff_all (h : Hist D Ev a c x y) (h1 : a ≤ t) (h2 : t ≤ c) (hn : ¬ h.StepAt t) :
    t ∈ h.timesAny P ↔ t ∈ h.timesAll P :=
  ⟨fun ⟨_, hv, hp⟩ _ hw => h.visits_unique_of_no_step hn hv hw ▸ hp, fun H =>
    (h.visits_exists h1 h2).imp fun v hv => ⟨hv, H v hv⟩⟩

theorem timeIn_all_iff (h : Hist D Ev a c x y) (hs : a ≤ s) (he : e ≤ c) :
    Dur (h.timesAll P) s e d ↔ h.TimeIn P s e d := by
  have hc t (h1 : s < t) (h2 : t < e) (hl : t ∉ h.stamps) : t ∈ h.timesAny P ↔ t ∈ h.timesAll P :=
    h.mem_any_iff_all (hs.trans h1.le) (h2.le.trans he) fun H => hl ((h.mem_stamps_iff t).2 H)
  exact ⟨fun H => H.modify_list _ fun t h1 h2 hl => (hc t h1 h2 hl).symm, fun H => H.modify_list _ hc⟩

theorem timeIn_after_stop (h : Hist D Ev a c x y) (hcs : c ≤ s) (hse : s ≤ e) : h.TimeIn P s e 0 :=
  .empty hse fun _ h1 _ ⟨_, hv, _⟩ => (hcs.trans_lt h1).not_ge (h.visits_time hv).2

theorem timeIn_congr_visits {a' c' : ℝ} {x' y' : V} (h : Hist D Ev a c x y) (h' : Hist D Ev a' c' x' y')
    (hv : ∀ t v, h.Visits t v ↔ h'.Visits t v) : h.TimeIn P s e d ↔ h'.TimeIn P s e d := by
  rw [TimeIn, TimeIn, show h.timesAny P = h'.timesAny P from
    Set.ext fun t => exists_congr fun v => and_congr_left fun _ => hv t v]

theorem timeIn_append {d₁ d₂ : ℝ} (h : Hist D Ev a b x y) (r : Hist D Ev b c y z) (h₁ : h.TimeIn P a b d₁)
    (h₂ : r.TimeIn P b c d₂) : (h.append r).TimeIn P a c (d₁ + d₂) := by
  refine (h₁.congr fun t _ ht => ?_).cat (h₂.congr fun t ht _ => ?_) <;>
    refine exists_congr fun v => and_congr_left fun _ => ?_ <;> rw [visits_append_iff]
  · exact (or_iff_left fun hv => ht.not_ge (r.visits_time hv).1).symm
  · exact (or_iff_right fun hv => ht.not_ge (h.visits_time hv).2).symm

theorem timeIn_eq_span_of_throughout (h : Hist D Ev a c x y) (hs : a ≤ s) (he : e ≤ c) (hP : h.Throughout P s e)
    (hd : h.TimeIn P s e d) : d = e - s :=
  hd.eq_span_of_full fun t h1 h2 => (h.visits_exists (hs.trans h1.le) (h2.le.trans he)).imp fun v hv =>
    ⟨hv, hP t v h1.le h2.le hv⟩

theorem timeIn_eq_zero_of_stamps (h : Hist D Ev a c x y)
    (hP : ∀ t v, s < t → t < e → h.Visits t v → P v → h.StepAt t) (hd : h.TimeIn P s e d) : d = 0 :=
  hd.unique (.of_finite h.stamps hd.le fun t h1 h2 ⟨v, hv, hp⟩ => (h.mem_stamps_iff t).2 (hP t v h1 h2 hv hp))

theorem mem_timesAny_seg_head {p : ℝ → V} {hab : a ≤ b} {hp : D.L.Adm a b p} {hx : p a = x}
    {rest : Hist D Ev b c (p b) y} (h1 : a < t) (h2 : t < b) : t ∈ (seg p hab hp hx rest).timesAny P ↔ P (p t) := by
  refine ⟨?_, fun h => ⟨p t, .inl ⟨h1.le, h2.le, rfl⟩, h⟩⟩
  rintro ⟨v, ⟨-, -, rfl⟩ | hv, h⟩
  exacts [h, absurd (rest.visits_time hv).1 h2.not_ge]

theorem mem_timesAny_seg_tail {p : ℝ → V} {hab : a ≤ b} {hp : D.L.Adm a b p} {hx : p a = x}
    {rest : Hist D Ev b c (p b) y} (h1 : b < t) : t ∈ (seg p hab hp hx rest).timesAny P ↔ t ∈ rest.timesAny P :=
  exists_congr fun _ => and_congr_left fun _ => or_iff_right fun h => h1.not_ge h.2.1

theorem mem_timesAny_evt {o : O} {hE : Ev o x z} {rest : Hist D Ev a c z y} (ht : t ≠ a) :
    t ∈ (evt o hE rest).timesAny P ↔ t ∈ rest.timesAny P :=
  exists_congr fun _ => and_congr_left fun _ => or_iff_right fun h => ht h.1

/-- `P` holds throughout the open interior of each segment or nowhere in it. -/
def SegConst (P : V → Prop) : {a c : ℝ} → {x y : V} → Hist D Ev a c x y → Prop
  | _, _, _, _, done _ _ _ => True
  | a, _, _, _, seg (b := b) p _ _ _ rest =>
    ((∀ t, a < t → t < b → P (p t)) ∨ ∀ t, a < t → t < b → ¬ P (p t)) ∧ SegConst P rest
  | _, _, _, _, evt _ _ rest => SegConst P rest

open Classical in
/-- The sum of the lengths of the segments that satisfy `P` at their middle. -/
noncomputable def scan (P : V → Prop) : {a c : ℝ} → {x y : V} → Hist D Ev a c x y → ℝ
  | _, _, _, _, done _ _ _ => 0
  | a, _, _, _, seg (b := b) p _ _ _ rest => (if P (p ((a + b) / 2)) then b - a else 0) + scan P rest
  | _, _, _, _, evt _ _ rest => scan P rest

theorem timeIn_scan (h : Hist D Ev a c x y) (hc : h.SegConst P) : h.TimeIn P a c (h.scan P) := by
  induction h with
  | done => exact .point _ _
  | @seg a b _ _ _ p hab _ _ rest ih =>
    refine .cat ?_ ((ih hc.2).congr fun t h1 _ => (mem_timesAny_seg_tail h1).symm)
    rcases hab.eq_or_lt with rfl | hlt
    · simpa using Dur.point _ _
    have hm : a < (a + b) / 2 ∧ (a + b) / 2 < b := by constructor <;> linarith
    rcases hc.1 with h | h
    · rw [if_pos (h _ hm.1 hm.2)]
      exact .full hab fun t h1 h2 => (mem_timesAny_seg_head h1 h2).2 (h t h1 h2)
    · rw [if_neg (h _ hm.1 hm.2)]
      exact .empty hab fun t h1 h2 ht => h t h1 h2 ((mem_timesAny_seg_head h1 h2).1 ht)
  | evt _ _ _ ih => exact (ih hc).congr fun t h1 _ => (mem_timesAny_evt h1.ne').symm

end Cascade.Histories.Time.Hist
