import CascadeMemory.Dynamics.Runs.Returns
import CascadeMemory.Histories.Time.TimeInConditions

/-!
# What the log of a history settles about a value and its durations

`q` is a quantity of the value of a history, kept on each segment (`KeptOnSegments`), and a step of the operation `o`
takes it by `g o`.  At an instant that is no date of a step it is what the operations logged up to then make of its
start (`value_of_visit`).

* The log and the start give the time spent in every condition on `q`, by a scan over the gaps of the log
  (`timeIn_logScan`); operations that never change `q` may be left out (`logScan_filter`).
* Two histories over one span spend the same time in every condition on `q` exactly when their logs give `q` the same
  value at every instant inside the span that is a date of neither (`timeIn_iff_of_after_eq`,
  `after_eq_of_timeIn_iff`).  So the order of the steps of one date matters only through the value that they reach.  It
  does not matter if their maps commute (`timeIn_iff_of_perm_commute`), nor always otherwise
  (`after_eq_without_commuting`).
* If the segments do not move the value, the operations of the log in order are a run from the start to the end
  (`run_ops`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

section Order
variable {T V A O : Type*}

/-- A segment keeps the value that it starts with. -/
def SegmentsConstant [LE T] (D : SegmentLaw T V) : Prop :=
  ∀ {a b : T} {p : T → V}, D.L.Adm a b p → ∀ t, a ≤ t → t ≤ b → p t = p a

/-- On each segment the quantity `q` keeps the value that it has at the start of the segment. -/
def KeptOnSegments [LE T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} (q : V → A) :
    {a c : T} → {x y : V} → Hist D Ev a c x y → Prop
  | _, _, _, _, .done _ _ _ => True
  | a, _, _, _, .seg (b := b) p _ _ _ rest => (∀ t, a ≤ t → t ≤ b → q (p t) = q (p a)) ∧ KeptOnSegments q rest
  | _, _, _, _, .evt _ _ rest => KeptOnSegments q rest

theorem keptOnSegments_of_constant [LE T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} (hD : SegmentsConstant D)
    (q : V → A) {a c : T} {x y : V} (h : Hist D Ev a c x y) : KeptOnSegments q h := by
  induction h with
  | done => trivial
  | seg _ _ hp _ _ ih => exact ⟨fun t h1 h2 => congrArg q (hD hp t h1 h2), ih⟩
  | evt _ _ _ ih => exact ih

theorem run_ops {T V O : Type} [Preorder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} (hD : SegmentsConstant D)
    {a c : T} {x y : V} (h : Hist D Ev a c x y) : Dynamics.Runs.Run ⟨Ev⟩ x (h.ops.map Prod.snd) y := by
  induction h with
  | done => exact .nil _
  | seg _ hab hp hx _ ih =>
    exact Eq.subst (motive := fun w => Dynamics.Runs.Run _ w _ _) ((hD hp _ hab le_rfl).trans hx) ih
  | evt _ h _ ih => exact .cons h ih

variable [LinearOrder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop}

/-- What the entries of the log `l` dated `t` or before make of the value `β`, the operation `o` taking it by `g o`. -/
def after (g : O → A → A) (β : A) (l : List (T × O)) (t : T) : A :=
  (l.filter (·.1 ≤ t)).foldl (fun x e => g e.2 x) β

theorem after_congr_times (g : O → A → A) (β : A) {l : List (T × O)} {t t' : T}
    (h : ∀ e ∈ l, (e.1 ≤ t ↔ e.1 ≤ t')) : after g β l t = after g β l t' := by
  rw [after, after, List.filter_congr fun e he => decide_eq_decide.2 (h e he)]

theorem value_of_visit {q : V → A} {g : O → A → A} (hg : ∀ o u w, Ev o u w → q w = g o (q u)) {a c t : T} {x y v : V}
    (h : Hist D Ev a c x y) (hc : KeptOnSegments q h) (hn : ¬ h.StepAt t) (hv : h.Visits t v) :
    q v = after g (q x) h.ops t := by
  induction h with
  | done => exact congrArg q hv.2
  | seg p hab hp hx rest ih =>
    rcases hv with ⟨h1, h2, rfl⟩ | hv
    · rw [after, List.filter_eq_nil_iff.2 fun e he => ?_]
      · exact (hc.1 t h1 h2).trans (congrArg q hx)
      · refine fun hle => hn ((rest.stepAt_iff_ops t).2 ⟨e, he, ?_⟩)
        exact (of_decide_eq_true hle).antisymm (h2.trans (rest.ops_time he).1)
    · exact (ih hc.2 hn hv).trans (by rw [hc.1 _ hab le_rfl, hx]; rfl)
  | evt o hE rest ih =>
    rcases hv with ⟨e, -⟩ | hv
    · exact absurd ⟨_, List.mem_cons_self, e.symm⟩ hn
    · rw [ih hc (fun ⟨s, hs, ht⟩ => hn ⟨s, List.mem_cons_of_mem _ hs, ht⟩) hv, hg o _ _ hE]
      simp [after, Hist.ops, (rest.visits_time hv).1]

end Order

section Durations
variable {V A O : Type*} {D : SegmentLaw ℝ V} {Ev : O → V → V → Prop} {q : V → A} {g : O → A → A}
  {a c : ℝ} {x y x' y' : V}

theorem timeIn_iff_of_after_eq (hg : ∀ o u w, Ev o u w → q w = g o (q u)) (h : Hist D Ev a c x y)
    (h' : Hist D Ev a c x' y') (hc : KeptOnSegments q h) (hc' : KeptOnSegments q h')
    (H : ∀ t, a < t → t < c → ¬ h.StepAt t → ¬ h'.StepAt t → after g (q x) h.ops t = after g (q x') h'.ops t)
    (Q : A → Prop) {s e d : ℝ} : h.TimeIn (fun v => Q (q v)) s e d ↔ h'.TimeIn (fun v => Q (q v)) s e d := by
  have key t (hl : t ∉ a :: c :: (h.stamps ++ h'.stamps)) :
      t ∈ h.timesAny (fun v => Q (q v)) ↔ t ∈ h'.timesAny (fun v => Q (q v)) := by
    simp only [List.mem_cons, List.mem_append, not_or, Hist.mem_stamps_iff] at hl
    obtain ⟨hta, htc, hn, hn'⟩ := hl
    have eq {v v'} (hv : h.Visits t v) (hv' : h'.Visits t v') : q v = q v' := by
      obtain ⟨h1, h2⟩ := h.visits_time hv
      rw [value_of_visit hg h hc hn hv, value_of_visit hg h' hc' hn' hv',
        H t (h1.lt_of_ne' hta) (h2.lt_of_ne htc) hn hn']
    constructor
    · rintro ⟨v, hv, hQ⟩
      obtain ⟨v', hv'⟩ := h'.visits_exists (h.visits_time hv).1 (h.visits_time hv).2
      exact ⟨v', hv', (congrArg Q (eq hv hv')).mp hQ⟩
    · rintro ⟨v', hv', hQ⟩
      obtain ⟨v, hv⟩ := h.visits_exists (h'.visits_time hv').1 (h'.visits_time hv').2
      exact ⟨v, hv, (congrArg Q (eq hv hv')).mpr hQ⟩
  exact ⟨fun hd => hd.modify_list _ fun t _ _ => key t, fun hd => hd.modify_list _ fun t _ _ hl => (key t hl).symm⟩

theorem timeIn_iff_of_perm_commute (hg : ∀ o u w, Ev o u w → q w = g o (q u)) (h : Hist D Ev a c x y)
    (h' : Hist D Ev a c x' y') (hc : KeptOnSegments q h) (hc' : KeptOnSegments q h') (hx : q x = q x')
    (hp : h.ops.Perm h'.ops) (hcomm : ∀ e ∈ h.ops, ∀ e' ∈ h.ops, ∀ β, g e'.2 (g e.2 β) = g e.2 (g e'.2 β))
    (Q : A → Prop) {s e d : ℝ} : h.TimeIn (fun v => Q (q v)) s e d ↔ h'.TimeIn (fun v => Q (q v)) s e d := by
  refine timeIn_iff_of_after_eq hg h h' hc hc' (fun t _ _ _ _ => ?_) Q
  rw [after, after, ← hx]
  exact (hp.filter _).foldl_eq' (fun e he e' he' β => hcomm e (List.mem_of_mem_filter he) e'
    (List.mem_of_mem_filter he') β) _

theorem after_eq_of_timeIn_iff (hg : ∀ o u w, Ev o u w → q w = g o (q u)) (h : Hist D Ev a c x y)
    (h' : Hist D Ev a c x' y') (hc : KeptOnSegments q h) (hc' : KeptOnSegments q h')
    (H : ∀ (Q : A → Prop) (s e d : ℝ), h.TimeIn (fun v => Q (q v)) s e d ↔ h'.TimeIn (fun v => Q (q v)) s e d)
    (t : ℝ) (hat : a < t) (htc : t < c) (hn : ¬ h.StepAt t) (hn' : ¬ h'.StepAt t) :
    after g (q x) h.ops t = after g (q x') h'.ops t := by
  have hF : (Ioo a c ∩ {u | u ∈ h.stamps ++ h'.stamps}ᶜ) ∈ nhds t := by
    refine Filter.inter_mem (Ioo_mem_nhds hat htc) ((List.finite_toSet _).isClosed.isOpen_compl.mem_nhds ?_)
    simp [Hist.mem_stamps_iff, hn, hn']
  obtain ⟨s, e, ⟨hs, he⟩, hse⟩ := mem_nhds_iff_exists_Ioo_subset.1 hF
  have gap {z w : V} (k : Hist D Ev a c z w) (hk : KeptOnSegments q k)
      (hsub : ∀ u ∈ k.stamps, u ∈ h.stamps ++ h'.stamps) {u : ℝ} (h1 : s < u) (h2 : u < e) {v : V}
      (hv : k.Visits u v) : q v = after g (q z) k.ops t := by
    rw [value_of_visit hg k hk (fun hu => (hse ⟨h1, h2⟩).2 (hsub u ((k.mem_stamps_iff u).2 hu))) hv]
    refine after_congr_times g _ fun f hf => ?_
    have hf' : f.1 ∉ Ioo s e := fun h => (hse h).2 (hsub _ (List.mem_map_of_mem hf))
    constructor <;> intro hle <;> by_contra! hlt <;> exact hf' ⟨by linarith, by linarith⟩
  have in_span {u : ℝ} (h1 : s < u) (h2 : u < e) : a ≤ u ∧ u ≤ c :=
    ⟨(hse ⟨h1, h2⟩).1.1.le, (hse ⟨h1, h2⟩).1.2.le⟩
  have full := (H (· = after g (q x) h.ops t) s e (e - s)).1 (.full (hs.trans he).le fun u h1 h2 =>
    (h.visits_exists (in_span h1 h2).1 (in_span h1 h2).2).imp fun v hv =>
      ⟨hv, gap h hc (fun _ => List.mem_append_left _) h1 h2 hv⟩)
  obtain ⟨u, h1, h2, v, hv, e⟩ := full.exists_mem_of_pos (sub_pos.2 (hs.trans he))
  exact e.symm.trans (gap h' hc' (fun _ => List.mem_append_right _) h1 h2 hv)

open Classical in
/-- The time from `t` to `c` for which `Q` holds of a value that is `β` at `t`, changes at the entries of the log by `g`
and is constant between them. -/
noncomputable def logScan (g : O → A → A) (Q : A → Prop) : A → ℝ → ℝ → List (ℝ × O) → ℝ
  | β, t, c, [] => if Q β then c - t else 0
  | β, t, c, (s, o) :: l => (if Q β then s - t else 0) + logScan g Q (g o β) s c l

open Classical in
theorem logScan_shift (g : O → A → A) (Q : A → Prop) (β : A) (a b c : ℝ) (l : List (ℝ × O)) :
    logScan g Q β a c l = (if Q β then b - a else 0) + logScan g Q β b c l := by
  cases l <;> simp only [logScan] <;> split_ifs <;> ring

theorem logScan_filter (g : O → A → A) (Q : A → Prop) (keep : O → Bool) (hk : ∀ o, keep o = false → ∀ β, g o β = β)
    (β : A) (t c : ℝ) (l : List (ℝ × O)) :
    logScan g Q β t c (l.filter fun e => keep e.2) = logScan g Q β t c l := by
  induction l generalizing β t with
  | nil => rfl
  | cons e l ih =>
    cases h : keep e.2
    · rw [List.filter_cons_of_neg (by simp [h]), ih, logScan, hk _ h]
      exact logScan_shift ..
    · rw [List.filter_cons_of_pos (by simp [h]), logScan, logScan, ih]

theorem timeIn_logScan (hg : ∀ o u w, Ev o u w → q w = g o (q u)) (Q : A → Prop) (h : Hist D Ev a c x y)
    (hc : KeptOnSegments q h) : h.TimeIn (fun v => Q (q v)) a c (logScan g Q (q x) a c h.ops) := by
  induction h with
  | done => exact (Dur.point _ _).of_eq (by simp [Hist.ops, logScan])
  | @seg a b c _ _ p hab hp hx rest ih =>
    have hb : q (p b) = q _ := (hc.1 b hab le_rfl).trans (congrArg q hx)
    rw [Hist.ops, logScan_shift g Q _ a b c, ← hb]
    refine .cat ?_ ((ih hc.2).congr fun t h1 _ => (Hist.mem_timesAny_seg_tail h1).symm)
    have e t (h1 : a < t) (h2 : t < b) : q (p t) = q (p b) := (hc.1 t h1.le h2.le).trans (hc.1 b hab le_rfl).symm
    split_ifs with hQ
    · exact .full hab fun t h1 h2 => (Hist.mem_timesAny_seg_head h1 h2).2 (e t h1 h2 ▸ hQ)
    · exact .empty hab fun t h1 h2 ht => hQ (e t h1 h2 ▸ (Hist.mem_timesAny_seg_head h1 h2).1 ht)
  | evt o hE _ ih =>
    refine ((ih hc).congr fun t h1 _ => (Hist.mem_timesAny_evt h1.ne').symm).of_eq ?_
    simp [Hist.ops, logScan, hg o _ _ hE]

end Durations

theorem after_eq_without_commuting : ∃ g : Bool → Fin 3 → Fin 3, (∃ β, g true (g false β) ≠ g false (g true β)) ∧
    ∀ t : ℕ, after g 0 [(4, false), (4, true)] t = after g 0 [(4, true), (4, false)] t := by
  refine ⟨fun o β => if β = 2 then (if o then 1 else 0) else β, ⟨2, by decide⟩, fun t => ?_⟩
  by_cases h : 4 ≤ t <;> simp [after, h]

end Cascade.Histories.Time
