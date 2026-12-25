import CascadeMemory.Histories.Time.IntervalLaws

/-!
# Histories made of timed segments and dated steps

A history follows admissible behaviours over closed intervals (segments) and takes labelled steps at instants between
them, each piece starting at the value where the one before it ends (`Hist`).  It visits every instant of a segment and
both values of a step, so at the instant of a step it may visit more than one value.

* It visits some value at every instant of its span (`Hist.visits_exists`), one alone where no step is dated
  (`Hist.visits_unique_of_no_step`), and at the date of a step exactly the values before and after the steps of that
  date (`Hist.visits_iff_side`).
* Histories join at a shared value (`Hist.append`), and every history is cut at each instant of its span into two that
  have together its steps and its visits (`Hist.exists_cut`).
* A condition that the segments and the steps carry holds at every visit; if only the steps with an operation outside
  `P` carry it, it holds at every visit or an operation in `P` occurs (`Hist.visits_inv_or_occurs`).  If the steps that
  need not carry it are given with their times and values, it holds at a visit or one of them comes at or before that
  visit (`Hist.inv_or_step_of_visits`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

universe u v w

/-- The laws of the segments of a history: the interval law `L`, and the formed values `Φ`.  An admissible behaviour is
formed at every instant, and a formed value alone is admissible at one instant. -/
structure SegmentLaw (T : Type u) (V : Type v) [LE T] where
  L : IntervalLaw T V
  Φ : V → Prop
  formed : ∀ {a b : T} {p : T → V}, L.Adm a b p → ∀ t, a ≤ t → t ≤ b → Φ (p t)
  unit : ∀ (a : T) (x : V), Φ x → L.Adm a a fun _ => x

/-- Behaviours that are formed throughout and satisfy the law `L`. -/
def SegmentLaw.ofFormed {T : Type u} {V : Type v} [LinearOrder T] (Φ : V → Prop) (L : IntervalLaw T V)
    (h : ∀ (a : T) (x : V), Φ x → L.Adm a a fun _ => x) : SegmentLaw T V where
  L := (IntervalLaw.always Φ).inf L
  Φ := Φ
  formed h := h.1
  unit a x hx := ⟨fun _ _ _ => hx, h a x hx⟩

/-- One occurrence: its time, its operation, and the values before and after it. -/
structure Step (T : Type u) (O : Type w) (V : Type v) where
  time : T
  op : O
  pre : V
  post : V

/-- The entry of the occurrence in a log, which keeps its time and its operation. -/
def Step.stamp {T : Type u} {O : Type w} {V : Type v} (s : Step T O V) : T × O := (s.time, s.op)

/-- The histories from the value `x` at `a` to the value `y` at `c`.  `Ev o x z` says that the operation `o` may take
`x` to `z`.  Any number of steps may share an instant; the history gives their order. -/
inductive Hist {T : Type u} {V : Type v} {O : Type w} [LE T] (D : SegmentLaw T V) (Ev : O → V → V → Prop) :
    T → T → V → V → Type (max u v w)
  | done (a : T) (x : V) (hx : D.Φ x) : Hist D Ev a a x x
  | seg {a b c : T} {x y : V} (p : T → V) (hab : a ≤ b) (hp : D.L.Adm a b p) (hx : p a = x)
      (rest : Hist D Ev b c (p b) y) : Hist D Ev a c x y
  | evt {a c : T} {x z y : V} (o : O) (h : Ev o x z) (rest : Hist D Ev a c z y) : Hist D Ev a c x y

namespace Hist
variable {T : Type u} {V : Type v} {O : Type w}

section Data
variable [LE T] {D : SegmentLaw T V} {Ev : O → V → V → Prop}

/-- The log: the operations with their times, in order. -/
def ops : {a c : T} → {x y : V} → Hist D Ev a c x y → List (T × O)
  | _, _, _, _, done _ _ _ => []
  | _, _, _, _, seg _ _ _ _ rest => ops rest
  | a, _, _, _, evt o _ rest => (a, o) :: ops rest

/-- The occurrences, in order. -/
def stepList : {a c : T} → {x y : V} → Hist D Ev a c x y → List (Step T O V)
  | _, _, _, _, done _ _ _ => []
  | _, _, _, _, seg _ _ _ _ rest => stepList rest
  | a, _, x, _, evt (z := z) o _ rest => ⟨a, o, x, z⟩ :: stepList rest

/-- The history has the value `v` at the time `t`, on some side of the steps at `t`. -/
def Visits : {a c : T} → {x y : V} → Hist D Ev a c x y → T → V → Prop
  | _, _, _, _, done a x _, t, v => t = a ∧ v = x
  | a, _, _, _, seg (b := b) p _ _ _ rest, t, v => (a ≤ t ∧ t ≤ b ∧ v = p t) ∨ Visits rest t v
  | a, _, x, _, evt _ _ rest, t, v => (t = a ∧ v = x) ∨ Visits rest t v

/-- Some step is dated `t`. -/
def StepAt {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T) : Prop := ∃ s, s ∈ h.stepList ∧ s.time = t

/-- The two histories, one after the other. -/
def append : {a b c : T} → {x y z : V} → Hist D Ev a b x y → Hist D Ev b c y z → Hist D Ev a c x z
  | _, _, _, _, _, _, done _ _ _, h₂ => h₂
  | _, _, _, _, _, _, seg p hab hp hx rest, h₂ => seg p hab hp hx (append rest h₂)
  | _, _, _, _, _, _, evt o h rest, h₂ => evt o h (append rest h₂)

theorem stepList_stamp {a c : T} {x y : V} (h : Hist D Ev a c x y) : h.stepList.map Step.stamp = h.ops := by
  induction h with
  | done => rfl
  | seg _ _ _ _ _ ih => exact ih
  | evt _ _ _ ih => exact congrArg (List.cons _) ih

theorem stepList_append {a b c : T} {x y z : V} (h : Hist D Ev a b x y) (r : Hist D Ev b c y z) :
    (h.append r).stepList = h.stepList ++ r.stepList := by
  induction h with
  | done => rfl
  | seg _ _ _ _ _ ih => exact ih r
  | evt _ _ _ ih => exact congrArg (List.cons _) (ih r)

theorem ops_append {a b c : T} {x y z : V} (h : Hist D Ev a b x y) (r : Hist D Ev b c y z) :
    (h.append r).ops = h.ops ++ r.ops := by
  simp only [← stepList_stamp, stepList_append, List.map_append]

theorem stepAt_iff_ops {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T) : h.StepAt t ↔ ∃ e ∈ h.ops, e.1 = t := by
  simp [StepAt, ← stepList_stamp, Step.stamp]

theorem stepList_ev {a c : T} {x y : V} (h : Hist D Ev a c x y) {s : Step T O V} (hs : s ∈ h.stepList) :
    Ev s.op s.pre s.post := by
  induction h with
  | done => cases hs
  | seg _ _ _ _ _ ih => exact ih hs
  | evt _ h _ ih =>
    rcases List.mem_cons.1 hs with rfl | hs
    exacts [h, ih hs]

end Data

section Preorder
variable [Preorder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {a b c t : T} {x y z v : V}

theorem le (h : Hist D Ev a c x y) : a ≤ c := by
  induction h with
  | done => exact le_rfl
  | seg _ hab _ _ _ ih => exact hab.trans ih
  | evt _ _ _ ih => exact ih

theorem visits_start : (h : Hist D Ev a c x y) → h.Visits a x
  | done _ _ _ => ⟨rfl, rfl⟩
  | seg _ hab _ hx _ => .inl ⟨le_rfl, hab, hx.symm⟩
  | evt _ _ _ => .inl ⟨rfl, rfl⟩

theorem visits_stop (h : Hist D Ev a c x y) : h.Visits c y := by
  induction h with
  | done => exact ⟨rfl, rfl⟩
  | seg _ _ _ _ _ ih => exact .inr ih
  | evt _ _ _ ih => exact .inr ih

theorem visits_time (h : Hist D Ev a c x y) (hv : h.Visits t v) : a ≤ t ∧ t ≤ c := by
  induction h with
  | done => exact hv.1 ▸ ⟨le_rfl, le_rfl⟩
  | seg _ hab _ _ rest ih => exact hv.elim (fun h => ⟨h.1, h.2.1.trans rest.le⟩) fun h => ⟨hab.trans (ih h).1, (ih h).2⟩
  | evt _ _ rest ih => exact hv.elim (fun h => ⟨h.1.ge, h.1.trans_le rest.le⟩) ih

theorem visits_formed (hΦ : ∀ o x z, Ev o x z → D.Φ x) (h : Hist D Ev a c x y) (hv : h.Visits t v) : D.Φ v := by
  induction h with
  | done _ _ hx => exact hv.2 ▸ hx
  | seg _ _ hp _ _ ih => exact hv.elim (fun h => h.2.2 ▸ D.formed hp _ h.1 h.2.1) ih
  | evt o h _ ih => exact hv.elim (fun e => e.2 ▸ hΦ o _ _ h) ih

theorem start_formed (hΦ : ∀ o x y, Ev o x y → D.Φ x) (h : Hist D Ev a c x y) : D.Φ x :=
  h.visits_formed hΦ h.visits_start

theorem stepList_visits (h : Hist D Ev a c x y) {s : Step T O V} (hs : s ∈ h.stepList) :
    h.Visits s.time s.pre ∧ h.Visits s.time s.post := by
  induction h with
  | done => cases hs
  | seg _ _ _ _ _ ih => exact ⟨.inr (ih hs).1, .inr (ih hs).2⟩
  | evt _ _ rest ih =>
    rcases List.mem_cons.1 hs with rfl | hs
    exacts [⟨.inl ⟨rfl, rfl⟩, .inr rest.visits_start⟩, ⟨.inr (ih hs).1, .inr (ih hs).2⟩]

theorem stepList_time (h : Hist D Ev a c x y) {s : Step T O V} (hs : s ∈ h.stepList) : a ≤ s.time ∧ s.time ≤ c :=
  h.visits_time (h.stepList_visits hs).1

theorem ops_time (h : Hist D Ev a c x y) {e : T × O} (he : e ∈ h.ops) : a ≤ e.1 ∧ e.1 ≤ c := by
  rw [← h.stepList_stamp] at he
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
  exact h.stepList_time hs

theorem ops_sorted (h : Hist D Ev a c x y) : h.ops.Pairwise (·.1 ≤ ·.1) := by
  induction h with
  | done => exact .nil
  | seg _ _ _ _ _ ih => exact ih
  | evt _ _ rest ih => exact .cons (fun _ he => (rest.ops_time he).1) ih

theorem visits_append_iff (h : Hist D Ev a b x y) (r : Hist D Ev b c y z) (t : T) (v : V) :
    (h.append r).Visits t v ↔ h.Visits t v ∨ r.Visits t v := by
  induction h with
  | done =>
    refine ⟨.inr, ?_⟩
    rintro (⟨rfl, rfl⟩ | h)
    exacts [r.visits_start, h]
  | seg _ _ _ _ _ ih => exact (or_congr_right (ih r)).trans or_assoc.symm
  | evt _ _ _ ih => exact (or_congr_right (ih r)).trans or_assoc.symm

theorem visits_inv_or_occurs {I : T → V → Prop} {P : O → Prop}
    (hseg : ∀ {a b : T} {p : T → V}, a ≤ b → D.L.Adm a b p → I a (p a) → ∀ t, a ≤ t → t ≤ b → I t (p t))
    (hev : ∀ {t : T} {o : O} {x z : V}, Ev o x z → ¬ P o → I t x → I t z) (h : Hist D Ev a c x y) (h0 : I a x) :
    (∀ t v, h.Visits t v → I t v) ∨ ∃ e ∈ h.ops, P e.2 := by
  induction h with
  | done => exact .inl fun t v hv => hv.1 ▸ hv.2 ▸ h0
  | seg p hab hp hx _ ih =>
    have hall := hseg hab hp (hx ▸ h0)
    exact (ih (hall _ hab le_rfl)).imp_left fun ih t v hv => hv.elim (fun h => h.2.2 ▸ hall t h.1 h.2.1) (ih t v)
  | evt o h _ ih =>
    by_cases hP : P o
    · exact .inr ⟨_, List.mem_cons_self, hP⟩
    · exact (ih (hev h hP h0)).imp (fun ih t v hv => hv.elim (fun h => h.1 ▸ h.2 ▸ h0) (ih t v))
        fun ⟨e, he, hPe⟩ => ⟨e, List.mem_cons_of_mem _ he, hPe⟩

theorem inv_or_step_of_visits {I : T → V → Prop} {Bad : Step T O V → Prop}
    (hseg : ∀ {a b : T} {p : T → V}, a ≤ b → D.L.Adm a b p → I a (p a) → ∀ t, a ≤ t → t ≤ b → I t (p t))
    (hev : ∀ {t : T} {o : O} {x z : V}, Ev o x z → ¬ Bad ⟨t, o, x, z⟩ → I t x → I t z)
    (h : Hist D Ev a c x y) (h0 : I a x) (hv : h.Visits t v) :
    I t v ∨ ∃ s ∈ h.stepList, s.time ≤ t ∧ Bad s := by
  induction h with
  | done => exact .inl (hv.1 ▸ hv.2 ▸ h0)
  | seg p hab hp hx rest ih =>
    have hall := hseg hab hp (hx ▸ h0)
    rcases hv with ⟨h1, h2, rfl⟩ | hv
    · exact .inl (hall t h1 h2)
    · exact ih (hall _ hab le_rfl) hv
  | @evt a _ x z _ o hE rest ih =>
    rcases hv with ⟨rfl, rfl⟩ | hv
    · exact .inl h0
    by_cases hB : Bad ⟨a, o, x, z⟩
    · exact .inr ⟨_, List.mem_cons_self, (rest.visits_time hv).1, hB⟩
    · exact (ih (hev hE hB h0) hv).imp_right fun ⟨s, hs, k⟩ => ⟨s, List.mem_cons_of_mem _ hs, k⟩

end Preorder

section PartialOrder
variable [PartialOrder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {a b c t : T} {x y v v' : V}

theorem visits_start_unique (h : Hist D Ev a c x y) (hn : ¬ h.StepAt a) (v : V) (hv : h.Visits a v) : v = x := by
  induction h with
  | done => exact hv.2
  | @seg a b _ _ _ p hab _ hx rest ih =>
    rcases hv with ⟨-, -, e⟩ | hv
    · exact e.trans hx
    · obtain rfl := (rest.visits_time hv).1.antisymm hab
      exact (ih hn hv).trans hx
  | evt => exact absurd ⟨_, List.mem_cons_self, rfl⟩ hn

theorem visits_unique_of_no_step (h : Hist D Ev a c x y) (hn : ¬ h.StepAt t) (hv : h.Visits t v)
    (hv' : h.Visits t v') : v = v' := by
  induction h with
  | done => exact hv.2.trans hv'.2.symm
  | @seg _ b _ _ _ p _ _ _ rest ih =>
    have at_b {w} (h2 : t ≤ b) (hw : rest.Visits t w) : w = p t := by
      obtain rfl := h2.antisymm (rest.visits_time hw).1
      exact rest.visits_start_unique hn w hw
    rcases hv with ⟨-, h2, e⟩ | hv <;> rcases hv' with ⟨-, h2', e'⟩ | hv'
    exacts [e.trans e'.symm, e.trans (at_b h2 hv').symm, (at_b h2' hv).trans e'.symm, ih hn hv hv']
  | evt _ _ _ ih =>
    have off {w} : ¬ (t = _ ∧ v = w) := fun e => hn ⟨_, List.mem_cons_self, e.1.symm⟩
    have off' {w} : ¬ (t = _ ∧ v' = w) := fun e => hn ⟨_, List.mem_cons_self, e.1.symm⟩
    exact ih (fun ⟨s, hs, ht⟩ => hn ⟨s, List.mem_cons_of_mem _ hs, ht⟩) (hv.resolve_left off) (hv'.resolve_left off')

theorem start_is_pre (h : Hist D Ev a c x y) (hs : h.StepAt a) : ∃ s, s ∈ h.stepList ∧ s.time = a ∧ s.pre = x := by
  induction h with
  | done => exact absurd hs.choose_spec.1 List.not_mem_nil
  | seg p hab _ hx rest ih =>
    obtain ⟨s, hs, ht⟩ := hs
    obtain rfl := (ht ▸ (rest.stepList_time hs).1).antisymm hab
    exact hx ▸ ih ⟨s, hs, ht⟩
  | evt => exact ⟨_, List.mem_cons_self, rfl, rfl⟩

theorem visits_iff_side (h : Hist D Ev a c x y) (hs : h.StepAt t) (v : V) :
    h.Visits t v ↔ ∃ s, s ∈ h.stepList ∧ s.time = t ∧ (v = s.pre ∨ v = s.post) := by
  constructor
  · intro hv
    induction h with
    | done => exact absurd hs.choose_spec.1 List.not_mem_nil
    | seg p _ _ _ rest ih =>
      rcases hv with ⟨-, h2, e⟩ | hv
      · obtain ⟨s, hs, ht⟩ := hs
        obtain rfl := h2.antisymm (ht ▸ (rest.stepList_time hs).1)
        obtain ⟨s', hs', ht', hp⟩ := rest.start_is_pre ⟨s, hs, ht⟩
        exact ⟨s', hs', ht', .inl (e.trans hp.symm)⟩
      · exact ih hs hv
    | evt _ _ rest ih =>
      rcases hv with ⟨e, ev⟩ | hv
      · exact ⟨_, List.mem_cons_self, e.symm, .inl ev⟩
      by_cases hr : rest.StepAt t
      · obtain ⟨s, hs, h⟩ := ih hr hv
        exact ⟨s, List.mem_cons_of_mem _ hs, h⟩
      · obtain ⟨s, hs, ht⟩ := hs
        rcases List.mem_cons.1 hs with rfl | hs
        · subst ht
          exact ⟨_, List.mem_cons_self, rfl, .inr (rest.visits_start_unique hr v hv)⟩
        · exact absurd ⟨s, hs, ht⟩ hr
  · rintro ⟨s, hm, rfl, rfl | rfl⟩
    exacts [(h.stepList_visits hm).1, (h.stepList_visits hm).2]

theorem stop_is_post (h : Hist D Ev a c x y) (hs : h.StepAt c) : ∃ s, s ∈ h.stepList ∧ s.time = c ∧ s.post = y := by
  induction h with
  | done => exact absurd hs.choose_spec.1 List.not_mem_nil
  | seg _ _ _ _ _ ih => exact ih hs
  | @evt a c _ _ _ _ _ rest ih =>
    by_cases hr : rest.StepAt c
    · obtain ⟨s, hs, h⟩ := ih hr
      exact ⟨s, List.mem_cons_of_mem _ hs, h⟩
    · obtain ⟨s, hs, ht⟩ := hs
      rcases List.mem_cons.1 hs with rfl | hs
      · obtain rfl : a = c := ht
        exact ⟨_, List.mem_cons_self, rfl, (rest.visits_start_unique hr _ rest.visits_stop).symm⟩
      · exact absurd ⟨s, hs, ht⟩ hr

end PartialOrder

section LinearOrder
variable [LinearOrder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {a c t : T} {x y : V}

theorem visits_exists (h : Hist D Ev a c x y) (h1 : a ≤ t) (h2 : t ≤ c) : ∃ v, h.Visits t v := by
  induction h with
  | done => exact ⟨_, h2.antisymm h1, rfl⟩
  | @seg a b _ _ _ p _ _ _ _ ih =>
    rcases le_total t b with h | h
    · exact ⟨p t, .inl ⟨h1, h, rfl⟩⟩
    · exact (ih h h2).imp fun _ => .inr
  | evt _ _ _ ih => exact (ih h1 h2).imp fun _ => .inr

theorem exists_cut (h : Hist D Ev a c x y) (h1 : a ≤ t) (h2 : t ≤ c) :
    ∃ (w : V) (p : Hist D Ev a t x w) (r : Hist D Ev t c w y), h.stepList = (p.append r).stepList ∧
      ∀ s v, h.Visits s v ↔ (p.append r).Visits s v := by
  induction h with
  | done a x hx =>
    obtain rfl := h2.antisymm h1
    exact ⟨x, .done t x hx, .done t x hx, rfl, fun _ _ => Iff.rfl⟩
  | @seg a b c _ y p hab hp hx rest ih =>
    rcases le_total t b with h | h
    · refine ⟨p t, .seg p h1 (D.L.mono le_rfl h1 h hp) hx (.done t (p t) (D.formed hp t h1 h)),
        .seg p h (D.L.mono h1 h le_rfl hp) rfl rest, rfl, fun s v => ?_⟩
      simp only [append, Visits, ← or_assoc]
      refine or_congr_left ⟨fun ⟨h3, h4, e⟩ => ?_, ?_⟩
      · exact (le_total s t).imp (fun h => ⟨h3, h, e⟩) fun h => ⟨h, h4, e⟩
      · rintro (⟨h3, h4, e⟩ | ⟨h3, h4, e⟩)
        exacts [⟨h3, h4.trans h, e⟩, ⟨h1.trans h3, h4, e⟩]
    · obtain ⟨w, q, r, e, hv⟩ := ih h h2
      exact ⟨w, .seg p hab hp hx q, r, e, fun s v => or_congr_right (hv s v)⟩
  | evt o hE _ ih =>
    obtain ⟨w, q, r, e, hv⟩ := ih h1 h2
    exact ⟨w, .evt o hE q, r, congrArg (List.cons _) e, fun s v => or_congr_right (hv s v)⟩

end LinearOrder

end Hist

end Cascade.Histories.Time
