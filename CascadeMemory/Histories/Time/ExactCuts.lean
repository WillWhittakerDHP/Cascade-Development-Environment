import CascadeMemory.Histories.Time.OccurrencesAndVisits
import Mathlib.Data.List.Chain

/-!
# Where a history can be cut, and what names a cut

* A history is itself the join of two histories that meet at `t` exactly when `t` lies in its span and not strictly
  inside one of its segments (`Hist.exact_cut_iff`).  Such a cut is named by the number of segments and steps before
  it, with no reference to its instant or its value (`Hist.cut_unique`).
* If only the steps and the visits have to be those of the history, a cut at `t` after `n` steps has the value `w` in
  the middle exactly when the history has the value `w` at `t` after its first `n` steps
  (`Hist.visitsAfter_iff_exists_cut`), and there is one such value at most (`Hist.visitsAfter_unique`).  So the first
  value that a history has at `t` is the middle of the cuts at `t` that have no step dated `t` before them
  (`Hist.existsUnique_cut_before`).  These statements suppose that operations start at formed values.
* Each step dated `t` starts at the value where the step of that date before it ends (`Hist.steps_at_isChain`), and the
  values at `t` are the one before the first of these steps and those after each (`Hist.visits_iff_of_steps_at`).
* Cutting needs a law that passes to subintervals: a condition on intervals can depend on the interval alone and glue at
  a shared instant, and admit `[0, 2]` and not `[0, 1]` (`Examples.glue_without_subintervals`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

universe u v w

variable {T : Type u} {V : Type v} {O : Type w}

namespace Hist

/-! ## Cuts that split no segment -/

section Exact
variable [LE T] {D : SegmentLaw T V} {Ev : O → V → V → Prop}

/-- The number of segments and steps. -/
def pieces : {a c : T} → {x y : V} → Hist D Ev a c x y → ℕ
  | _, _, _, _, done _ _ _ => 0
  | _, _, _, _, seg _ _ _ _ rest => pieces rest + 1
  | _, _, _, _, evt _ _ rest => pieces rest + 1

theorem cut_unique {a t t' c : T} {x w w' y : V} (p : Hist D Ev a t x w) (p' : Hist D Ev a t' x w')
    (r : Hist D Ev t c w y) (r' : Hist D Ev t' c w' y) (hn : p.pieces = p'.pieces) (e : p.append r = p'.append r') :
    t = t' ∧ w = w' ∧ p ≍ p' ∧ r ≍ r' := by
  induction p with
  | done =>
    cases p' with
    | done => exact ⟨rfl, rfl, .rfl, heq_of_eq e⟩
    | seg => simp [pieces] at hn
    | evt => simp [pieces] at hn
  | seg f hab hf hx q ih =>
    cases p' with
    | done => simp [pieces] at hn
    | seg f' hab' hf' hx' q' =>
      simp only [append] at e
      injection e with _ hb _ _ _ hf hq
      subst hb
      subst hf
      obtain ⟨rfl, rfl, hq, hr⟩ := ih q' r (Nat.succ.inj hn) (eq_of_heq hq)
      cases hq
      exact ⟨rfl, rfl, .rfl, hr⟩
    | evt => simp [append] at e
  | evt o h q ih =>
    cases p' with
    | done => simp [pieces] at hn
    | seg => simp [append] at e
    | evt o' h' q' =>
      simp only [append] at e
      injection e with _ _ _ hz _ ho hq
      subst hz
      subst ho
      obtain ⟨rfl, rfl, hq, hr⟩ := ih q' r (Nat.succ.inj hn) (eq_of_heq hq)
      cases hq
      exact ⟨rfl, rfl, .rfl, hr⟩

/-- `t` lies strictly inside one of the segments. -/
def InsideSegment [LT T] : {a c : T} → {x y : V} → Hist D Ev a c x y → T → Prop
  | _, _, _, _, done _ _ _, _ => False
  | a, _, _, _, seg (b := b) _ _ _ _ rest, t => (a < t ∧ t < b) ∨ InsideSegment rest t
  | _, _, _, _, evt _ _ rest, t => InsideSegment rest t

end Exact

theorem InsideSegment.start_lt [Preorder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {a c t : T} {x y : V}
    {h : Hist D Ev a c x y} (ht : h.InsideSegment t) : a < t := by
  induction h with
  | done => exact ht.elim
  | seg _ hab _ _ _ ih => exact ht.elim And.left fun ht => hab.trans_lt (ih ht)
  | evt _ _ _ ih => exact ih ht

theorem exact_cut_iff [LinearOrder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {a c t : T} {x y : V}
    (h : Hist D Ev a c x y) :
    (∃ (w : V) (p : Hist D Ev a t x w) (r : Hist D Ev t c w y), p.append r = h) ↔
      a ≤ t ∧ t ≤ c ∧ ¬ h.InsideSegment t := by
  constructor
  · rintro ⟨w, p, r, rfl⟩
    refine ⟨p.le, r.le, ?_⟩
    induction p with
    | done => exact fun ht => ht.start_lt.false
    | seg _ _ _ _ q ih => exact fun ht => ht.elim (fun ht => ht.2.not_ge q.le) (ih r)
    | evt _ _ _ ih => exact ih r
  · rintro ⟨h1, h2, h3⟩
    induction h with
    | done a x hx =>
      obtain rfl := h1.antisymm h2
      exact ⟨x, .done a x hx, .done a x hx, rfl⟩
    | @seg a b c x y f hab hf hx q ih =>
      rcases h1.eq_or_lt with rfl | h1
      · exact ⟨x, .done a x (hx ▸ D.formed hf a le_rfl hab), .seg f hab hf hx q, rfl⟩
      · obtain ⟨w, p, r, e⟩ := ih (not_lt.1 fun h => h3 (.inl ⟨h1, h⟩)) h2 fun h => h3 (.inr h)
        exact ⟨w, .seg f hab hf hx p, r, congrArg (seg f hab hf hx) e⟩
    | evt o ho q ih =>
      obtain ⟨w, p, r, e⟩ := ih h1 h2 h3
      exact ⟨w, .evt o ho p, r, congrArg (evt o ho) e⟩

/-! ## Cuts that keep the steps and the visits -/

section After

theorem visitsAfter_start [Preorder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {a c : T} {x y : V} :
    (h : Hist D Ev a c x y) → h.VisitsAfter 0 a x
  | done _ _ _ => ⟨rfl, rfl, rfl⟩
  | seg _ hab _ hx _ => .inl ⟨rfl, ⟨le_rfl, hab⟩, hx.symm⟩
  | evt _ _ _ => ⟨rfl, rfl⟩

theorem visitsAfter_append [LE T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {a b c t : T} {x y z v : V} {n : ℕ}
    (p : Hist D Ev a b x y) (r : Hist D Ev b c y z) (h : r.VisitsAfter n t v) :
    (p.append r).VisitsAfter (p.stepList.length + n) t v := by
  induction p with
  | done => simpa [append, stepList] using h
  | seg _ _ _ _ _ ih => exact .inr (ih r h)
  | evt _ _ _ ih =>
    rw [stepList, List.length_cons, Nat.succ_add]
    exact ih r h

variable [LinearOrder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {a c t : T} {x y w w' : V}

theorem visitsAfter_unique (hΦ : ∀ o x z, Ev o x z → D.Φ x) (h : Hist D Ev a c x y) {n : ℕ}
    (hw : h.VisitsAfter n t w) (hw' : h.VisitsAfter n t w') : w = w' := by
  obtain ⟨p, -, -, -, -, H⟩ := h.exists_follows hΦ
  exact ((H n t w).1 hw).2.trans ((H n t w').1 hw').2.symm

theorem visitsAfter_iff_exists_cut (hΦ : ∀ o x z, Ev o x z → D.Φ x) (h : Hist D Ev a c x y) {n : ℕ} :
    h.VisitsAfter n t w ↔ ∃ (p : Hist D Ev a t x w) (r : Hist D Ev t c w y), p.stepList.length = n ∧
      h.stepList = (p.append r).stepList ∧ ∀ s v, h.Visits s v ↔ (p.append r).Visits s v := by
  constructor
  · intro hw
    induction h generalizing n with
    | done a x hx =>
      obtain ⟨rfl, rfl, rfl⟩ := hw
      exact ⟨.done t w hx, .done t w hx, rfl, rfl, fun _ _ => Iff.rfl⟩
    | @seg a b c x y f hab hf hx q ih =>
      rcases hw with ⟨rfl, ⟨h1, h2⟩, rfl⟩ | hw
      · refine ⟨.seg f h1 (D.L.mono le_rfl h1 h2 hf) hx (.done t _ (D.formed hf t h1 h2)),
          .seg f h2 (D.L.mono h1 h2 le_rfl hf) rfl q, rfl, rfl, fun s v => ?_⟩
        simp only [append, Visits, ← or_assoc]
        refine or_congr_left ⟨fun ⟨h3, h4, e⟩ => ?_, ?_⟩
        · exact (le_total s t).imp (fun h => ⟨h3, h, e⟩) fun h => ⟨h, h4, e⟩
        · rintro (⟨h3, h4, e⟩ | ⟨h3, h4, e⟩)
          exacts [⟨h3, h4.trans h2, e⟩, ⟨h1.trans h3, h4, e⟩]
      · obtain ⟨p, r, hn, hs, hv⟩ := ih hw
        exact ⟨.seg f hab hf hx p, r, hn, hs, fun s v => or_congr_right (hv s v)⟩
    | evt o ho q ih =>
      cases n with
      | zero =>
        obtain ⟨rfl, rfl⟩ := hw
        exact ⟨.done t w (hΦ _ _ _ ho), .evt o ho q, rfl, rfl, fun _ _ => Iff.rfl⟩
      | succ n =>
        obtain ⟨p, r, hn, hs, hv⟩ := ih hw
        exact ⟨.evt o ho p, r, congrArg Nat.succ hn, congrArg (List.cons _) hs, fun s v => or_congr_right (hv s v)⟩
  · rintro ⟨p, r, rfl, hs, hv⟩
    have H := ((readouts_after_iff hΦ hΦ id id h (p.append r)).2 ⟨rfl, congrArg _ hs, fun s k => by
      simpa using hv s k⟩).2 p.stepList.length t w
    simp only [id, exists_eq_right] at H
    exact H.2 (visitsAfter_append p r r.visitsAfter_start)

theorem existsUnique_cut_before (hΦ : ∀ o x z, Ev o x z → D.Φ x) (h : Hist D Ev a c x y) (h1 : a ≤ t) (h2 : t ≤ c) :
    ∃! w, ∃ (p : Hist D Ev a t x w) (r : Hist D Ev t c w y), (∀ s ∈ p.stepList, s.time ≠ t) ∧
      h.stepList = (p.append r).stepList ∧ ∀ s v, h.Visits s v ↔ (p.append r).Visits s v := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · induction h with
    | done a x hx =>
      obtain rfl := h1.antisymm h2
      exact ⟨x, .done a x hx, .done a x hx, by simp [stepList], rfl, fun _ _ => Iff.rfl⟩
    | @seg a b c x y f hab hf hx q ih =>
      rcases le_total t b with h | h
      · obtain ⟨p, r, hn, hs, hv⟩ := ((seg f hab hf hx q).visitsAfter_iff_exists_cut hΦ (n := 0)).1
          (.inl ⟨rfl, ⟨h1, h⟩, rfl⟩)
        exact ⟨f t, p, r, by simp [List.length_eq_zero_iff.1 hn], hs, hv⟩
      · obtain ⟨w, p, r, hn, hs, hv⟩ := ih h h2
        exact ⟨w, .seg f hab hf hx p, r, hn, hs, fun s v => or_congr_right (hv s v)⟩
    | @evt a c x z y o ho q ih =>
      rcases h1.eq_or_lt with rfl | h1'
      · exact ⟨x, .done a x (hΦ _ _ _ ho), .evt o ho q, by simp [stepList], rfl, fun _ _ => Iff.rfl⟩
      · obtain ⟨w, p, r, hn, hs, hv⟩ := ih h1 h2
        exact ⟨w, .evt o ho p, r, List.forall_mem_cons.2 ⟨h1'.ne, hn⟩, congrArg (List.cons _) hs,
          fun s v => or_congr_right (hv s v)⟩
  · -- the steps before the cut are those dated before `t`
    have count {w} (p : Hist D Ev a t x w) (r : Hist D Ev t c w y) (hn : ∀ s ∈ p.stepList, s.time ≠ t)
        (hs : h.stepList = (p.append r).stepList) :
        p.stepList.length = h.stepList.countP fun s => decide (s.time < t) := by
      rw [hs, stepList_append, List.countP_append, List.countP_eq_length.2 fun s hm => ?_,
        List.countP_eq_zero.2 fun s hm => ?_, add_zero]
      · simpa using (r.stepList_time hm).1
      · simpa using (p.stepList_time hm).2.lt_of_ne (hn s hm)
    rintro w w' ⟨p, r, hn, hs, hv⟩ ⟨p', r', hn', hs', hv'⟩
    exact h.visitsAfter_unique hΦ ((h.visitsAfter_iff_exists_cut hΦ).2 ⟨p, r, count p r hn hs, hs, hv⟩)
      ((h.visitsAfter_iff_exists_cut hΦ).2 ⟨p', r', count p' r' hn' hs', hs', hv'⟩)

end After

/-! ## The steps of one date -/

section OneDate
variable [PartialOrder T] [DecidableEq T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {a c : T} {x y : V}

theorem pre_of_first_step_at_start (h : Hist D Ev a c x y) {s : Step T O V} {l : List (Step T O V)}
    (e : h.stepList.filter (·.time = a) = s :: l) : s.pre = x := by
  induction h with
  | done => simp [stepList] at e
  | @seg a b c x y f hab _ hx q ih =>
    have hm : s ∈ q.stepList.filter (·.time = a) := by
      rw [show q.stepList.filter (·.time = a) = s :: l from e]
      exact List.mem_cons_self
    simp only [List.mem_filter, decide_eq_true_eq] at hm
    obtain rfl := hab.antisymm (hm.2 ▸ (q.stepList_time hm.1).1)
    exact (ih e).trans hx
  | evt =>
    simp only [stepList, List.filter_cons, decide_true, if_true, List.cons.injEq] at e
    exact e.1 ▸ rfl

theorem steps_at_isChain (h : Hist D Ev a c x y) (t : T) :
    (h.stepList.filter (·.time = t)).IsChain fun s s' => s.post = s'.pre := by
  induction h with
  | done => simp [stepList]
  | seg _ _ _ _ _ ih => exact ih
  | @evt a c x z y o ho q ih =>
    simp only [stepList, List.filter_cons]
    split_ifs with ht
    · obtain rfl := of_decide_eq_true ht
      have first := fun s l => q.pre_of_first_step_at_start (s := s) (l := l)
      generalize q.stepList.filter (·.time = a) = l at ih first
      cases l with
      | nil => exact .singleton _
      | cons s l => exact List.isChain_cons_cons.2 ⟨(first s l rfl).symm, ih⟩
    · exact ih

theorem visits_iff_of_steps_at (h : Hist D Ev a c x y) {t : T} {s : Step T O V} {l : List (Step T O V)}
    (e : h.stepList.filter (·.time = t) = s :: l) (v : V) :
    h.Visits t v ↔ v = s.pre ∨ ∃ s' ∈ s :: l, v = s'.post := by
  have mem {s'} : s' ∈ s :: l ↔ s' ∈ h.stepList ∧ s'.time = t := by simp [← e]
  rw [h.visits_iff_side ⟨s, mem.1 List.mem_cons_self⟩]
  constructor
  · rintro ⟨s', h1, h2, h3 | h3⟩
    · have key : ∀ (l : List (Step T O V)) (s : Step T O V), (s :: l).IsChain (fun s s' => s.post = s'.pre) →
          ∀ s' ∈ s :: l, s'.pre = s.pre ∨ ∃ s'' ∈ s :: l, s'.pre = s''.post := by
        intro l
        induction l with
        | nil => simp
        | cons r l ih =>
          intro s hc s' hs'
          rw [List.isChain_cons_cons] at hc
          rcases List.mem_cons.1 hs' with rfl | hs'
          · exact .inl rfl
          rcases ih r hc.2 s' hs' with h | ⟨s'', hm, h⟩
          · exact .inr ⟨s, List.mem_cons_self, h.trans hc.1.symm⟩
          · exact .inr ⟨s'', List.mem_cons_of_mem _ hm, h⟩
      rw [h3]
      exact key l s (e ▸ h.steps_at_isChain t) s' (mem.2 ⟨h1, h2⟩)
    · exact .inr ⟨s', mem.2 ⟨h1, h2⟩, h3⟩
  · rintro (h | ⟨s', hs', h⟩)
    · exact ⟨s, (mem.1 List.mem_cons_self).1, (mem.1 List.mem_cons_self).2, .inl h⟩
    · exact ⟨s', (mem.1 hs').1, (mem.1 hs').2, .inr h⟩

end OneDate

end Hist

theorem Examples.glue_without_subintervals : ∃ Adm : ℕ → ℕ → (ℕ → Unit) → Prop,
    (∀ {a b : ℕ} {p q : ℕ → Unit}, (∀ t, a ≤ t → t ≤ b → p t = q t) → Adm a b p → Adm a b q) ∧
      (∀ {a b c : ℕ} {p : ℕ → Unit}, a ≤ b → b ≤ c → Adm a b p → Adm b c p → Adm a c p) ∧
      Adm 0 2 (fun _ => ()) ∧ ∀ p, ¬ Adm 0 1 p :=
  ⟨fun a b _ => (a = 0 ∧ b = 2) ∨ a = b, fun _ h => h, by intros; omega, .inl ⟨rfl, rfl⟩, by intros; omega⟩

end Cascade.Histories.Time
