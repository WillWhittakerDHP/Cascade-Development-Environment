import Pinned.BookIIIPreparation.BookIII.Source.HistDuration
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# BookIII.History.Log — what the ordered log of a history carries

New mathematics over the historical `Hist` (`BookIII.Source.History`).  Order-only except the last section.

* `stepChain_ops`: in a dynamics whose segments do not move the present (`SegmentsConstant`), the operations of
  a history, in log order, are a chain of typed steps from its start to its stop (`StepChain`).  This is what
  lets a question about *which orders of a set of same-stamp entries are lawful* be asked of the step relation.
* `ops_bounds`, `ops_sorted`: the stamps of the log lie in the span and are nondecreasing.
* `after g β l t`: the value of a tracked quantity after every log entry stamped at or before `t`, starting
  from `β`, under a step law `g`.  `value_of_visit`: away from operation stamps, the tracked quantity of the
  visited present is `after … t`.
* `timeIn_iff_of_after_eq` (**when a same-clock record suffices for durations**): two histories over ONE span
  whose `after` functions agree off the stamps spend the same time in every condition on the tracked quantity,
  over every window.  `timeIn_iff_of_perm_commute`: commuting step maps are a sufficient, not necessary,
  special case (`after_eq_without_commuting`).
* `after_eq_of_timeIn_iff`: the criterion is exact.
* The common span is a premise: with it dropped the statement is false
  (`Cascade.History.Furnace.window_premise_needed`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.History

open ASIMath ASIMath.Inquiry ASIMath.Dynamics

universe u v w z

section Order
variable {T : Type u} {V : Type v} {A : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop}

/-! ## Chains of typed steps -/

/-- **A chain of typed steps**: the operations of `l`, in order, lead from `x` to `y`. -/
def StepChain (Ev : O → V → V → Prop) : List O → V → V → Prop
  | [], x, y => x = y
  | o :: l, x, y => ∃ z, Ev o x z ∧ StepChain Ev l z y

theorem stepChain_append {l₁ l₂ : List O} {x y z : V} (h₁ : StepChain Ev l₁ x y) (h₂ : StepChain Ev l₂ y z) :
    StepChain Ev (l₁ ++ l₂) x z := by
  induction l₁ generalizing x with
  | nil => exact (show x = y from h₁) ▸ h₂
  | cons o l ih => obtain ⟨w, hw, hr⟩ := h₁; exact ⟨w, hw, ih hr⟩

/-- **Segments do not move the present**: on an admissible segment the present is the present at its start. -/
def SegmentsConstant (D : Dyn T V) : Prop :=
  ∀ {a b : T} {p : T → V}, D.L.Adm a b p → ∀ t, a ≤ t → t ≤ b → p t = p a

/-- **The log of a history is a chain of typed steps**, when segments do not move the present. -/
theorem stepChain_ops (hD : SegmentsConstant D) :
    ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), StepChain Ev (h.ops.map Prod.snd) x y
  | _, _, _, _, Hist.done _ _ _ => rfl
  | _, _, _, _, Hist.seg (b := b) p hab hp hx rest => by
    have e : p b = _ := (hD hp b hab (tle_refl b)).trans hx
    exact Eq.subst (motive := fun w => StepChain Ev (rest.ops.map Prod.snd) w _) e (stepChain_ops hD rest)
  | _, _, _, _, Hist.evt _ hE rest => ⟨_, hE, stepChain_ops hD rest⟩

/-! ## Stamps of the log -/

/-- Every stamp of the log lies in the span. -/
theorem ops_bounds {a c : T} {x y : V} (h : Hist D Ev a c x y) {e : T × O} (he : e ∈ h.ops) :
    a ≤ e.1 ∧ e.1 ≤ c := by
  obtain ⟨u, w, hs⟩ := (Hist.mem_ops_iff h (t := e.1) (o := e.2)).1 he
  exact Hist.visits_time h (Hist.steps_visits h hs).1

/-- **The stamps of the log are nondecreasing.** -/
theorem ops_sorted : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y),
    h.ops.Pairwise (fun e e' => e.1 ≤ e'.1)
  | _, _, _, _, Hist.done _ _ _ => List.Pairwise.nil
  | _, _, _, _, Hist.seg _ _ _ _ rest => ops_sorted rest
  | _, _, _, _, Hist.evt _ _ rest =>
    List.Pairwise.cons (fun _ he => (ops_bounds rest he).1) (ops_sorted rest)

theorem stepAt_iff_stamp {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T) :
    h.StepAt t ↔ ∃ e ∈ h.ops, e.1 = t := by
  rw [Hist.stepAt_iff_ops]
  exact ⟨fun ⟨o, ho⟩ => ⟨(t, o), ho, rfl⟩, fun ⟨e, he, ht⟩ => ⟨e.2, by rw [← ht]; exact he⟩⟩

/-! ## The value after the entries stamped at or before a time -/

variable [DecidableLE T]

/-- **The tracked value after every log entry stamped at or before `t`**, from the value `β`, under the step
law `g`. -/
def after (g : O → A → A) : A → List (T × O) → T → A
  | β, [], _ => β
  | β, e :: l, t => if e.1 ≤ t then after g (g e.2 β) l t else after g β l t

theorem after_nil (g : O → A → A) (β : A) (t : T) : after g β [] t = β := rfl

theorem after_cons_of_le (g : O → A → A) (β : A) {e : T × O} (l : List (T × O)) {t : T} (h : e.1 ≤ t) :
    after g β (e :: l) t = after g (g e.2 β) l t := by
  simp only [after, if_pos h]

theorem after_cons_of_not_le (g : O → A → A) (β : A) {e : T × O} (l : List (T × O)) {t : T} (h : ¬ e.1 ≤ t) :
    after g β (e :: l) t = after g β l t := by
  simp only [after, if_neg h]

/-- `after` is the fold of the step law over the entries stamped at or before `t`. -/
theorem after_eq_foldl (g : O → A → A) (l : List (T × O)) (t : T) (β : A) :
    after g β l t = (l.filter fun e => decide (e.1 ≤ t)).foldl (fun b e => g e.2 b) β := by
  induction l generalizing β with
  | nil => rfl
  | cons e l ih =>
    by_cases h : e.1 ≤ t
    · rw [after_cons_of_le g β l h, List.filter_cons_of_pos (by simpa using h), List.foldl_cons, ih]
    · rw [after_cons_of_not_le g β l h, List.filter_cons_of_neg (by simpa using h), ih]

theorem after_of_all_later (g : O → A → A) (β : A) {l : List (T × O)} {t : T} (h : ∀ e ∈ l, ¬ e.1 ≤ t) :
    after g β l t = β := by
  induction l generalizing β with
  | nil => rfl
  | cons e l ih =>
    rw [after_cons_of_not_le g β l (h e List.mem_cons_self)]
    exact ih β fun e' he' => h e' (List.mem_cons_of_mem _ he')

/-- A quantity `q` of the present is **kept on the segments** of a history: on every closed segment it has the
value it has at the segment's start.  (The historical `SegConstB` is the case of a two-valued `q` over real
time, `keptOnSegments_iff_segConstB`.) -/
def KeptOnSegments (q : V → A) : {a c : T} → {x y : V} → Hist D Ev a c x y → Prop
  | _, _, _, _, Hist.done _ _ _ => True
  | a, _, _, _, Hist.seg (b := b) p _ _ _ rest => (∀ t, a ≤ t → t ≤ b → q (p t) = q (p a)) ∧ KeptOnSegments q rest
  | _, _, _, _, Hist.evt _ _ rest => KeptOnSegments q rest

/-- In a dynamics whose segments do not move the present, every quantity is kept on segments. -/
theorem keptOnSegments_of_constant (hD : SegmentsConstant D) (q : V → A) :
    ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), KeptOnSegments q h
  | _, _, _, _, Hist.done _ _ _ => trivial
  | _, _, _, _, Hist.seg _ _ hp _ rest =>
    ⟨fun t h1 h2 => congrArg q (hD hp t h1 h2), keptOnSegments_of_constant hD q rest⟩
  | _, _, _, _, Hist.evt _ _ rest => keptOnSegments_of_constant hD q rest

/-- **Away from operation stamps, the tracked quantity of the visited present is the value after the log
entries so far.**  Premises: `q` is kept on segments, and has a step law `g` (its value after a step of `o` is
`g o` of its value before). -/
theorem value_of_visit (q : V → A) (g : O → A → A) (hg : ∀ o u w, Ev o u w → q w = g o (q u)) :
    ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), KeptOnSegments q h →
      ∀ {t : T} {v : V}, ¬ h.StepAt t → h.Visits t v → q v = after g (q x) h.ops t
  | _, _, _, _, Hist.done _ _ _, _, _, _, _, hv => by rw [hv.2]; rfl
  | a, _, x, _, Hist.seg (b := b) p hab hp hx rest, hc, t, v, hn, hv => by
    have hn' : ¬ rest.StepAt t := hn
    have hb : q (p b) = q x := (hc.1 b hab (tle_refl b)).trans (congrArg q hx)
    show q v = after g (q x) rest.ops t
    rcases hv with ⟨h1, h2, rfl⟩ | hv
    · rw [after_of_all_later g (q x) (l := rest.ops) (t := t) fun e he hle => by
        have hbe := (ops_bounds rest he).1
        have het : e.1 = t := tle_antisymm hle (tle_trans h2 hbe)
        exact hn' ((stepAt_iff_stamp rest t).2 ⟨e, he, het⟩)]
      exact (hc.1 t h1 h2).trans (congrArg q hx)
    · rw [← hb]
      exact value_of_visit q g hg rest hc.2 hn' hv
  | a, _, x, _, Hist.evt (z := z) o hE rest, hc, t, v, hn, hv => by
    have hta : t ≠ a := fun e => hn ⟨_, List.mem_cons_self, e.symm⟩
    have hn' : ¬ rest.StepAt t := fun ⟨s, hs, ht⟩ => hn ⟨s, List.mem_cons_of_mem _ hs, ht⟩
    rcases hv with ⟨e, -⟩ | hv
    · exact absurd e hta
    · have hat : a ≤ t := (Hist.visits_time rest hv).1
      show q v = after g (q x) ((a, o) :: rest.ops) t
      rw [after_cons_of_le g (q x) rest.ops (e := (a, o)) hat, ← hg o x z hE]
      exact value_of_visit q g hg rest hc hn' hv

end Order

/-! ## Durations from a record that does not order same-stamp entries (real time) -/

section Durations
variable {V : Type v} {A : Type w} {O : Type z} {D : Dyn ℝ V} {Ev : O → V → V → Prop}

open ASIMath.Duration

theorem keptOnSegments_iff_segConstB (q : V → Bool) :
    ∀ {a c : ℝ} {x y : V} (h : Hist D Ev a c x y), KeptOnSegments q h ↔ h.SegConstB q
  | _, _, _, _, Hist.done _ _ _ => Iff.rfl
  | _, _, _, _, Hist.seg _ _ _ _ rest => and_congr Iff.rfl (keptOnSegments_iff_segConstB q rest)
  | _, _, _, _, Hist.evt _ _ rest => keptOnSegments_iff_segConstB q rest

/-- **When a record that does not order same-stamp entries suffices for durations.**  Two histories over ONE
span `[a, c]`, a quantity `q` kept on the segments of both, with a step law `g`.  If, at every time of the open
span that is a stamp of neither, the value after the entries so far is the same for the two logs, then the two
histories spend the same time in every condition on `q`, over every window. -/
theorem timeIn_iff_of_after_eq (q : V → A) (g : O → A → A) (hg : ∀ o u w, Ev o u w → q w = g o (q u))
    {a c : ℝ} {x y x' y' : V} (h : Hist D Ev a c x y) (h' : Hist D Ev a c x' y')
    (hc : KeptOnSegments q h) (hc' : KeptOnSegments q h')
    (hafter : ∀ t, a < t → t < c → ¬ h.StepAt t → ¬ h'.StepAt t →
      after g (q x) h.ops t = after g (q x') h'.ops t)
    (Q : A → Prop) {s e d : ℝ} :
    h.TimeIn (fun v => Q (q v)) s e d ↔ h'.TimeIn (fun v => Q (q v)) s e d := by
  have key : ∀ t, s < t → t < e → t ∉ (a :: c :: (h.stamps ++ h'.stamps)) →
      (t ∈ h.timesAny (fun v => Q (q v)) ↔ t ∈ h'.timesAny (fun v => Q (q v))) := by
    intro t _ _ hl
    have hta : t ≠ a := fun e' => hl (by rw [e']; exact List.mem_cons_self)
    have htc : t ≠ c := fun e' => hl (by rw [e']; exact List.mem_cons_of_mem _ List.mem_cons_self)
    have hn : ¬ h.StepAt t := fun hst =>
      hl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ((Hist.mem_stamps_iff h t).2 hst))))
    have hn' : ¬ h'.StepAt t := fun hst =>
      hl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ((Hist.mem_stamps_iff h' t).2 hst))))
    constructor
    · rintro ⟨v, hv, hQ⟩
      obtain ⟨h1, h2⟩ := Hist.visits_time h hv
      obtain ⟨v', hv'⟩ := Hist.visits_exists h' h1 h2
      refine ⟨v', hv', ?_⟩
      have e1 := value_of_visit q g hg h hc hn hv
      have e2 := value_of_visit q g hg h' hc' hn' hv'
      show Q (q v')
      rw [e2, ← hafter t (lt_of_le_of_ne h1 (Ne.symm hta)) (lt_of_le_of_ne h2 htc) hn hn', ← e1]
      exact hQ
    · rintro ⟨v', hv', hQ⟩
      obtain ⟨h1, h2⟩ := Hist.visits_time h' hv'
      obtain ⟨v, hv⟩ := Hist.visits_exists h h1 h2
      refine ⟨v, hv, ?_⟩
      have e1 := value_of_visit q g hg h hc hn hv
      have e2 := value_of_visit q g hg h' hc' hn' hv'
      show Q (q v)
      rw [e1, hafter t (lt_of_le_of_ne h1 (Ne.symm hta)) (lt_of_le_of_ne h2 htc) hn hn', ← e2]
      exact hQ
  exact ⟨fun hd => hd.modify_list _ key, fun hd => hd.modify_list _ fun t h1 h2 hl => (key t h1 h2 hl).symm⟩

/-- **Commuting step maps are sufficient.**  If the two logs are permutations of each other, the start values
agree, and the step maps of the logged operations commute pairwise, the two histories spend the same time in
every condition on `q`.  (Equality of the composites at the value reached is all that
`timeIn_iff_of_after_eq` uses; commutation is a stronger premise, see `after_eq_without_commuting`.) -/
theorem timeIn_iff_of_perm_commute (q : V → A) (g : O → A → A) (hg : ∀ o u w, Ev o u w → q w = g o (q u))
    {a c : ℝ} {x y x' y' : V} (h : Hist D Ev a c x y) (h' : Hist D Ev a c x' y')
    (hc : KeptOnSegments q h) (hc' : KeptOnSegments q h') (hx : q x = q x') (hperm : h.ops.Perm h'.ops)
    (hcomm : ∀ e ∈ h.ops, ∀ e' ∈ h.ops, ∀ β, g e'.2 (g e.2 β) = g e.2 (g e'.2 β))
    (Q : A → Prop) {s e d : ℝ} :
    h.TimeIn (fun v => Q (q v)) s e d ↔ h'.TimeIn (fun v => Q (q v)) s e d := by
  refine timeIn_iff_of_after_eq q g hg h h' hc hc' (fun t _ _ _ _ => ?_) Q
  rw [after_eq_foldl, after_eq_foldl, ← hx]
  refine List.Perm.foldl_eq' (hperm.filter _) (fun e he e' he' β => ?_) _
  exact hcomm e (List.mem_of_mem_filter he) e' (List.mem_of_mem_filter he') β

/-! ### The criterion is exact -/

theorem after_congr_times {T : Type u} [LE T] [DecidableLE T] (g : O → A → A) :
    ∀ (β : A) (l : List (T × O)) {t t' : T}, (∀ e ∈ l, (e.1 ≤ t ↔ e.1 ≤ t')) → after g β l t = after g β l t'
  | _, [], _, _, _ => rfl
  | β, e :: l, t, t', h => by
    have ih : ∀ β', after g β' l t = after g β' l t' := fun β' =>
      after_congr_times g β' l fun e' he' => h e' (List.mem_cons_of_mem _ he')
    by_cases he : e.1 ≤ t
    · simp only [after, if_pos he, if_pos ((h e List.mem_cons_self).1 he), ih]
    · simp only [after, if_neg he, if_neg (fun h' => he ((h e List.mem_cons_self).2 h')), ih]

theorem exists_gap_below (F : List ℝ) (t : ℝ) : ∃ s, s < t ∧ ∀ f ∈ F, f < t → f ≤ s := by
  induction F with
  | nil => exact ⟨t - 1, by linarith, fun _ hf => absurd hf List.not_mem_nil⟩
  | cons f F ih =>
    obtain ⟨s, hs, hF⟩ := ih
    by_cases hf : f < t
    · refine ⟨max s f, max_lt hs hf, fun f' hf' hlt => ?_⟩
      rcases List.mem_cons.1 hf' with rfl | hm
      · exact le_max_right _ _
      · exact le_trans (hF f' hm hlt) (le_max_left _ _)
    · refine ⟨s, hs, fun f' hf' hlt => ?_⟩
      rcases List.mem_cons.1 hf' with rfl | hm
      · exact absurd hlt hf
      · exact hF f' hm hlt

theorem exists_gap_above (F : List ℝ) (t : ℝ) : ∃ e, t < e ∧ ∀ f ∈ F, t < f → e ≤ f := by
  induction F with
  | nil => exact ⟨t + 1, by linarith, fun _ hf => absurd hf List.not_mem_nil⟩
  | cons f F ih =>
    obtain ⟨e, he, hF⟩ := ih
    by_cases hf : t < f
    · refine ⟨min e f, lt_min he hf, fun f' hf' hlt => ?_⟩
      rcases List.mem_cons.1 hf' with rfl | hm
      · exact min_le_right _ _
      · exact le_trans (min_le_left _ _) (hF f' hm hlt)
    · refine ⟨e, he, fun f' hf' hlt => ?_⟩
      rcases List.mem_cons.1 hf' with rfl | hm
      · exact absurd hlt hf
      · exact hF f' hm hlt

theorem gap_facts {F : List ℝ} {s t e : ℝ} (hs : ∀ f ∈ F, f < t → f ≤ s) (he : ∀ f ∈ F, t < f → e ≤ f)
    (ht : t ∉ F) {u : ℝ} (h1 : s < u) (h2 : u < e) : u ∉ F ∧ ∀ f ∈ F, (f ≤ t ↔ f ≤ u) := by
  refine ⟨fun hu => ?_, fun f hf => ?_⟩
  · rcases lt_trichotomy u t with h | h | h
    · linarith [hs u hu h]
    · exact ht (h ▸ hu)
    · linarith [he u hu h]
  · rcases lt_trichotomy f t with h | h | h
    · exact ⟨fun _ => by linarith [hs f hf h], fun _ => le_of_lt h⟩
    · exact absurd (h ▸ hf) ht
    · exact ⟨fun h' => absurd h' (not_le.2 h), fun h' => by linarith [he f hf h]⟩

/-- The tracked value of a history at every time of a stamp-free gap around `t` is its value at `t`. -/
theorem value_in_gap (q : V → A) (g : O → A → A) (hg : ∀ o u w, Ev o u w → q w = g o (q u))
    {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) (hc : KeptOnSegments q h) {F : List ℝ}
    (hF : ∀ f ∈ h.stamps, f ∈ F) {s t e : ℝ} (hs : ∀ f ∈ F, f < t → f ≤ s) (he : ∀ f ∈ F, t < f → e ≤ f)
    (ht : t ∉ F) {u : ℝ} (h1 : s < u) (h2 : u < e) {v : V} (hv : h.Visits u v) :
    q v = after g (q x) h.ops t := by
  obtain ⟨hu, hiff⟩ := gap_facts hs he ht h1 h2
  have hn : ¬ h.StepAt u := fun hst => hu (hF u ((Hist.mem_stamps_iff h u).2 hst))
  rw [value_of_visit q g hg h hc hn hv]
  exact (after_congr_times g (q x) h.ops fun e' he' =>
    hiff e'.1 (hF e'.1 (List.mem_map.2 ⟨e', he', rfl⟩))).symm

/-- **The criterion is exact.**  If two histories over one span spend the same time in every condition on `q`
over every window, then at every time of the open span that is a stamp of neither, the values after the entries
so far agree.  With `timeIn_iff_of_after_eq`: a record determines every duration question about `q` on a pair
of histories exactly when it determines the value of `q` off the stamps. -/
theorem after_eq_of_timeIn_iff (q : V → A) (g : O → A → A) (hg : ∀ o u w, Ev o u w → q w = g o (q u))
    {a c : ℝ} {x y x' y' : V} (h : Hist D Ev a c x y) (h' : Hist D Ev a c x' y')
    (hc : KeptOnSegments q h) (hc' : KeptOnSegments q h')
    (H : ∀ (Q : A → Prop) (s e d : ℝ),
      h.TimeIn (fun v => Q (q v)) s e d ↔ h'.TimeIn (fun v => Q (q v)) s e d) :
    ∀ t, a < t → t < c → ¬ h.StepAt t → ¬ h'.StepAt t →
      after g (q x) h.ops t = after g (q x') h'.ops t := by
  intro t hat htc hn hn'
  by_contra hne
  let F : List ℝ := a :: c :: (h.stamps ++ h'.stamps)
  have htF : t ∉ F := by
    intro hm
    rcases List.mem_cons.1 hm with e | hm
    · exact absurd e (ne_of_gt hat)
    rcases List.mem_cons.1 hm with e | hm
    · exact absurd e (ne_of_lt htc)
    rcases List.mem_append.1 hm with hm | hm
    · exact hn ((Hist.mem_stamps_iff h t).1 hm)
    · exact hn' ((Hist.mem_stamps_iff h' t).1 hm)
  obtain ⟨s, hst, hs⟩ := exists_gap_below F t
  obtain ⟨e, hte, he⟩ := exists_gap_above F t
  have has : a ≤ s := hs a List.mem_cons_self hat
  have hec : e ≤ c := he c (List.mem_cons_of_mem _ List.mem_cons_self) htc
  have hF : ∀ f ∈ h.stamps, f ∈ F := fun f hf =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hf))
  have hF' : ∀ f ∈ h'.stamps, f ∈ F := fun f hf =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hf))
  have d1 : h.TimeIn (fun v => q v = after g (q x) h.ops t) s e (e - s) :=
    Dur.full (by linarith) fun u h1 h2 => by
      obtain ⟨v, hv⟩ := Hist.visits_exists h (t := u) (by linarith) (by linarith)
      exact ⟨v, hv, value_in_gap q g hg h hc hF hs he htF h1 h2 hv⟩
  have d2 : h'.TimeIn (fun v => q v = after g (q x) h.ops t) s e 0 :=
    Dur.empty (by linarith) fun u h1 h2 ⟨v, hv, hQ⟩ =>
      hne ((show q v = after g (q x) h.ops t from hQ).symm.trans
        (value_in_gap q g hg h' hc' hF' hs he htF h1 h2 hv))
  have := ((H (fun β => β = after g (q x) h.ops t) s e (e - s)).1 d1).unique d2
  linarith

end Durations

/-! ## Equality at the reached value without commutation -/

/-- **Two step maps that do not commute can still agree at the value reached.**  On three values, `g₀` sends
`2 ↦ 0` and `g₁` sends `2 ↦ 1`, both fixing `0` and `1`.  They do not commute (at `2`), yet from the reached
value `0` the two orders of the same-stamp bucket give the same value, so the hypothesis of
`timeIn_iff_of_after_eq` holds for the two logs while that of `timeIn_iff_of_perm_commute` fails. -/
theorem after_eq_without_commuting :
    ∃ g : Bool → Fin 3 → Fin 3,
      (∃ β, g true (g false β) ≠ g false (g true β)) ∧
      ∀ t : Nat, after g 0 [(4, false), (4, true)] t = after g 0 [(4, true), (4, false)] t := by
  refine ⟨fun o β => if β = 2 then (if o then 1 else 0) else β, ⟨2, by decide⟩, fun t => ?_⟩
  by_cases h : 4 ≤ t <;> simp [after, h]

end Cascade.History
