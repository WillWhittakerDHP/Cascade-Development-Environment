import CascadeMemory.Histories.Time.SegmentedHistories

/-!
# The order of steps that share an instant

Two consecutive steps of one date may change places in a history if the second operation and then the first lead from
the value before the two steps to the value after them: the history keeps its ends, its other steps and its visits at
all other instants (`Hist.exists_swap_steps`).  If only the log is given, it is enough that the operations can change
places between any two values that the history has at the date (`Hist.exists_swap_at`), and so if they can between any
two values at all (`Exchange`).  If this holds for any two operations of the log that share a date, every sorted
rearrangement of the log is the log of a history with the same ends and the same visits away from the dates
(`Hist.exists_of_perm`).

If operations start at formed values, a history with a dated operation can be cut around the first one
(`Hist.exists_first_step`).  If they also end at formed values, every sorted rearrangement of the log of every history
is the log of a history with the same ends if and only if `Exchange` holds for any two operations
(`perm_iff_exchange`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

universe u v w

variable {T : Type u} {V : Type v} {O : Type w}

/-- Every value that `o₁` and then `o₂` can reach is one that `o₂` and then `o₁` can reach. -/
def Exchange (Ev : O → V → V → Prop) (o₁ o₂ : O) : Prop :=
  Relation.Comp (Ev o₁) (Ev o₂) ≤ Relation.Comp (Ev o₂) (Ev o₁)

namespace Hist

section First
variable [LE T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {a c t : T} {x y : V} {l : List (T × O)}

theorem exists_first_step (hE : ∀ o x z, Ev o x z → D.Φ x) {o : O} (h : Hist D Ev a c x y) (hl : h.ops = (t, o) :: l) :
    ∃ w z, ∃ (p : Hist D Ev a t x w) (r : Hist D Ev t c z y), Ev o w z ∧ p.ops = [] ∧ r.ops = l ∧
      ∀ s v, h.Visits s v ↔ p.Visits s v ∨ r.Visits s v := by
  induction h with
  | done => cases hl
  | seg q hab hq hx _ ih =>
    obtain ⟨w, z, p, r, h1, h2, h3, h4⟩ := ih hl
    exact ⟨w, z, .seg q hab hq hx p, r, h1, h2, h3, fun s v => (or_congr_right (h4 s v)).trans or_assoc.symm⟩
  | @evt a _ x z _ o' h r _ =>
    simp only [ops, List.cons.injEq, Prod.mk.injEq] at hl
    obtain ⟨⟨rfl, rfl⟩, hl⟩ := hl
    exact ⟨x, z, .done a x (hE _ _ _ h), r, h, rfl, hl, fun _ _ => Iff.rfl⟩

end First

variable [PartialOrder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {a c t : T} {x y : V} {l : List (T × O)}

theorem eq_of_no_step (h : Hist D Ev a a x y) (hl : h.ops = []) : x = y :=
  h.visits_unique_of_no_step (by simp [stepAt_iff_ops, hl]) h.visits_start h.visits_stop

theorem exists_tail_of_step (h : Hist D Ev a c x y) {s : Step T O V} {l : List (Step T O V)}
    (hl : h.stepList = s :: l) (ht : s.time = a) :
    s.pre = x ∧ ∃ r : Hist D Ev a c s.post y, r.stepList = l ∧ ∀ u v, u ≠ a → (r.Visits u v ↔ h.Visits u v) := by
  induction h with
  | done => cases hl
  | @seg a b _ _ _ p hab _ hx rest ih =>
    obtain rfl : a = b := hab.antisymm (ht ▸ (rest.stepList_time (hl ▸ List.mem_cons_self)).1)
    obtain ⟨h1, r, h2, h3⟩ := ih hl ht
    exact ⟨h1.trans hx, r, h2, fun u v hu => (h3 u v hu).trans
      ⟨.inr, fun h => h.elim (fun h => (hu (h.2.1.antisymm h.1)).elim) id⟩⟩
  | evt o _ rest _ =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    exact ⟨rfl, rest, rfl, fun u v hu => ⟨.inr, fun h => h.elim (fun h => (hu h.1).elim) id⟩⟩

theorem exists_swap_steps (h : Hist D Ev a c x y) {k l : List (Step T O V)} {s₁ s₂ : Step T O V}
    (hl : h.stepList = k ++ s₁ :: s₂ :: l) (ht : s₂.time = s₁.time) {m : V} (h₂ : Ev s₂.op s₁.pre m)
    (h₁ : Ev s₁.op m s₂.post) :
    ∃ h' : Hist D Ev a c x y,
      h'.stepList = k ++ ⟨s₁.time, s₂.op, s₁.pre, m⟩ :: ⟨s₁.time, s₁.op, m, s₂.post⟩ :: l ∧
      ∀ u v, u ≠ s₁.time → (h'.Visits u v ↔ h.Visits u v) := by
  induction h generalizing k with
  | done => simp [stepList] at hl
  | seg p hab hp hx rest ih =>
    obtain ⟨r, h3, h4⟩ := ih hl
    exact ⟨.seg p hab hp hx r, h3, fun u v hu => or_congr_right (h4 u v hu)⟩
  | evt o ho rest ih =>
    cases k with
    | nil =>
      obtain ⟨rfl, hl'⟩ := List.cons.inj hl
      obtain ⟨-, r, rfl, h4⟩ := rest.exists_tail_of_step hl' ht
      refine ⟨.evt _ h₂ (.evt _ h₁ r), rfl, fun u v hu => ?_⟩
      dsimp only at hu
      simp [Visits, hu, h4 u v hu]
    | cons d k =>
      obtain ⟨rfl, hl'⟩ := List.cons.inj hl
      obtain ⟨r, h3, h4⟩ := ih hl'
      exact ⟨.evt o ho r, congrArg (_ :: ·) h3, fun u v hu => or_congr_right (h4 u v hu)⟩

theorem comp_of_steps (h : Hist D Ev a c x y) {k l : List (Step T O V)} {s₁ s₂ : Step T O V}
    (hl : h.stepList = k ++ s₁ :: s₂ :: l) (ht : s₂.time = s₁.time) :
    Relation.Comp (Ev s₁.op) (Ev s₂.op) s₁.pre s₂.post := by
  have e₂ := h.stepList_ev (s := s₂) (by simp [hl])
  induction h generalizing k with
  | done => simp [stepList] at hl
  | seg _ _ _ _ _ ih => exact ih hl
  | evt o ho rest ih =>
    cases k with
    | nil =>
      obtain ⟨rfl, hl'⟩ := List.cons.inj hl
      exact ⟨_, ho, (rest.exists_tail_of_step hl' ht).1 ▸ e₂⟩
    | cons d k => exact ih (List.cons.inj hl).2

theorem exists_swap_at {o₁ o₂ : O} {k l : List (T × O)} (h : Hist D Ev a c x y)
    (hl : h.ops = k ++ (t, o₁) :: (t, o₂) :: l)
    (hx : ∀ w z, h.Visits t w → h.Visits t z → Relation.Comp (Ev o₁) (Ev o₂) w z → Relation.Comp (Ev o₂) (Ev o₁) w z) :
    ∃ h' : Hist D Ev a c x y, h'.ops = k ++ (t, o₂) :: (t, o₁) :: l ∧
      ∀ u v, u ≠ t → (h'.Visits u v ↔ h.Visits u v) := by
  rw [← h.stepList_stamp] at hl
  obtain ⟨k', r, hs, rfl, hr⟩ := List.map_eq_append_iff.1 hl
  obtain ⟨s₁, r, rfl, h1, hr⟩ := List.map_eq_cons_iff.1 hr
  obtain ⟨s₂, r, rfl, h2, rfl⟩ := List.map_eq_cons_iff.1 hr
  simp only [Step.stamp, Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨ht, rfl⟩ := h2
  have m₁ : s₁ ∈ h.stepList := by simp [hs]
  have m₂ : s₂ ∈ h.stepList := by simp [hs]
  obtain ⟨m, h₂, h₁⟩ := hx _ _ (h.stepList_visits m₁).1 (ht ▸ (h.stepList_visits m₂).2)
    (h.comp_of_steps hs ht)
  obtain ⟨h', h3, h4⟩ := h.exists_swap_steps hs ht h₂ h₁
  exact ⟨h', by simp [← stepList_stamp, h3, Step.stamp], h4⟩

theorem exists_move_front {e : T × O} {k r : List (T × O)} (s : List (T × O))
    (hs : ∀ d ∈ s, d.1 = e.1 ∧ Exchange Ev d.2 e.2) (h : Hist D Ev a c x y) (hl : h.ops = k ++ (s ++ e :: r)) :
    ∃ h' : Hist D Ev a c x y, h'.ops = k ++ e :: (s ++ r) ∧ ∀ s v, s ≠ e.1 → (h'.Visits s v ↔ h.Visits s v) := by
  induction s generalizing k with
  | nil => exact ⟨h, hl, fun _ _ _ => Iff.rfl⟩
  | cons d s ih =>
    obtain ⟨hd, hx⟩ := hs d List.mem_cons_self
    have hd' : (e.1, d.2) = d := Prod.ext hd.symm rfl
    obtain ⟨g, h1, h2⟩ := ih (k := k ++ [d]) (fun d hd => hs d (List.mem_cons_of_mem _ hd)) (by simp [hl])
    obtain ⟨g', h3, h4⟩ := g.exists_swap_at (t := e.1) (o₁ := d.2) (o₂ := e.2) (k := k) (l := s ++ r)
      (by simp [h1, hd']) fun w z _ _ => hx w z
    exact ⟨g', by simp [h3, hd'], fun u v hu => (h4 u v hu).trans (h2 u v hu)⟩

theorem exists_of_perm (h : Hist D Ev a c x y) (hx : ∀ d ∈ h.ops, ∀ e ∈ h.ops, d.1 = e.1 → Exchange Ev d.2 e.2)
    (hp : l.Perm h.ops) (hl : l.Pairwise (·.1 ≤ ·.1)) :
    ∃ h' : Hist D Ev a c x y, h'.ops = l ∧ ∀ s v, ¬ h.StepAt s → (h'.Visits s v ↔ h.Visits s v) := by
  suffices H : ∀ (k m : List (T × O)) (g : Hist D Ev a c x y), g.ops = k ++ m → g.ops.Perm h.ops → l.Perm m →
      ∃ h' : Hist D Ev a c x y, h'.ops = k ++ l ∧ ∀ s v, ¬ h.StepAt s → (h'.Visits s v ↔ g.Visits s v) from
    H [] _ h rfl (.refl _) hp
  clear hp
  induction l with
  | nil => exact fun k m g hg _ hp => ⟨g, by rw [hg, hp.nil_eq], fun _ _ _ => Iff.rfl⟩
  | cons e l ih =>
    intro k m g hg hgh hp
    have he := hp.subset List.mem_cons_self
    obtain ⟨s, r, rfl⟩ := List.append_of_mem he
    have hsort := g.ops_sorted
    rw [hg, List.pairwise_append, List.pairwise_append] at hsort
    have hmem : ∀ d ∈ s ++ e :: r, d ∈ h.ops := fun d hd => hgh.subset (hg ▸ List.mem_append_right _ hd)
    obtain ⟨g₁, h1, h2⟩ := g.exists_move_front s (fun d hd => by
      have hd' : d ∈ s ++ e :: r := List.mem_append_left _ hd
      have : d.1 = e.1 := (hsort.2.1.2.2 d hd e List.mem_cons_self).antisymm <|
        (List.mem_cons.1 (hp.symm.subset hd')).elim (fun h => h ▸ le_rfl) (List.rel_of_pairwise_cons hl)
      exact ⟨this, hx d (hmem d hd') e (hmem e he) this⟩) hg
    obtain ⟨g₂, h3, h4⟩ := ih hl.of_cons (k ++ [e]) (s ++ r) g₁ (by simp [h1])
      ((h1 ▸ hg ▸ List.Perm.append_left k List.perm_middle.symm : g₁.ops.Perm g.ops).trans hgh)
      ((List.perm_cons e).1 (hp.trans List.perm_middle))
    exact ⟨g₂, by simp [h3], fun u v hu => (h4 u v hu).trans
      (h2 u v fun hue => hu ((h.stepAt_iff_ops u).2 ⟨e, hmem e he, hue.symm⟩))⟩

end Hist

theorem perm_iff_exchange [PartialOrder T] [Nonempty T] {D : SegmentLaw T V} {Ev : O → V → V → Prop}
    (hE : ∀ o x z, Ev o x z → D.Φ x ∧ D.Φ z) :
    (∀ (a c : T) (x y : V) (h : Hist D Ev a c x y) (l : List (T × O)), l.Perm h.ops → l.Pairwise (·.1 ≤ ·.1) →
      ∃ h' : Hist D Ev a c x y, h'.ops = l) ↔ ∀ o₁ o₂, Exchange Ev o₁ o₂ := by
  have hE' : ∀ o x z, Ev o x z → D.Φ x := fun o x z h => (hE o x z h).1
  refine ⟨fun H o₁ o₂ x y ⟨z, h₁, h₂⟩ => ?_, fun H a c x y h l hp hl =>
    (h.exists_of_perm (fun _ _ _ _ _ => H _ _) hp hl).imp fun _ h => h.1⟩
  obtain ⟨a⟩ := ‹Nonempty T›
  obtain ⟨g, hg⟩ := H a a x y (.evt o₁ h₁ (.evt o₂ h₂ (.done a y (hE _ _ _ h₂).2))) [(a, o₂), (a, o₁)]
    (List.Perm.swap _ _ _) (by simp)
  obtain ⟨w, z, p, r, h1, h2, h3, -⟩ := g.exists_first_step hE' hg
  obtain ⟨w', z', p', r', h1', h2', h3', -⟩ := r.exists_first_step hE' h3
  obtain rfl := p.eq_of_no_step h2
  obtain rfl := p'.eq_of_no_step h2'
  obtain rfl := r'.eq_of_no_step h3'
  exact ⟨_, h1, h1'⟩

end Cascade.Histories.Time
