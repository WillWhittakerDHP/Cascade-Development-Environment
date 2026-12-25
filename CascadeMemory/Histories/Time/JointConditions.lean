import CascadeMemory.Histories.Time.TimeInConditions

/-!
# The time spent in two conditions together

If two sets occupy times in a window, so do their intersection and their union, and the four times satisfy the equation
of inclusion and exclusion (`Dur.inter_union`, `Dur.sdiff`).  The time of the intersection can be any `j` with
`0 ≤ j ≤ d, d'` and `d + d' ≤ e - s + j` (`exists_dur_inter_iff`).  So the two times settle it exactly when one of the
sets fills the window or has time zero in it (`dur_inter_settled_iff`).  In any linearly ordered commutative group the
range `[max 0 (a + b - n), min a b]` of the overlap has at most one point iff `a` or `b` is `0` or `n`
(`subsingleton_overlap_iff`).

Along a history, at an instant that is no date of a step, some visited value satisfies `P` and some satisfies `Q`
exactly when one value satisfies both (`Hist.mem_inter_iff`).  At a step the value before it may satisfy `P` alone and
the value after it `Q` alone (`Hist.mem_inter_of_step`).  Durations do not see the difference (`Hist.dur_inter_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

theorem subsingleton_overlap_iff {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {a b n : G} (ha0 : 0 ≤ a) (ha : a ≤ n) (hb0 : 0 ≤ b) (hb : b ≤ n) :
    (Icc (max 0 (a + b - n)) (min a b)).Subsingleton ↔ a = 0 ∨ a = n ∨ b = 0 ∨ b = n := by
  rw [subsingleton_Icc_iff, min_le_iff, le_max_iff, le_max_iff]
  have e1 : a ≤ a + b - n ↔ b = n := by
    rw [le_sub_iff_add_le, add_le_add_iff_left]; exact ⟨hb.antisymm, ge_of_eq⟩
  have e2 : b ≤ a + b - n ↔ a = n := by
    rw [le_sub_iff_add_le, add_comm a, add_le_add_iff_left]; exact ⟨ha.antisymm, ge_of_eq⟩
  rw [e1, e2, ha0.ge_iff_eq', hb0.ge_iff_eq']
  tauto

namespace Dur
variable {S S' : Set ℝ} {s e d d' j : ℝ}

theorem inter_union (h : Dur S s e d) (h' : Dur S' s e d') :
    ∃ j, Dur (S ∩ S') s e j ∧ Dur (S ∪ S') s e (d + d' - j) := by
  induction h generalizing d' with
  | full hse hS =>
    exact ⟨d', h'.congr fun t h1 h2 => (and_iff_right (hS t h1 h2)).symm,
      (full hse fun t h1 h2 => mem_union_left _ (hS t h1 h2)).of_eq (by ring)⟩
  | empty hse hS =>
    exact ⟨0, empty hse fun t h1 h2 h => hS t h1 h2 h.1,
      (h'.congr fun t h1 h2 => (or_iff_right (hS t h1 h2)).symm).of_eq (by ring)⟩
  | cat h₁ h₂ ih₁ ih₂ =>
    obtain ⟨d₁, d₂, k₁, k₂, rfl⟩ := h'.split h₁.le h₂.le
    obtain ⟨j₁, i₁, u₁⟩ := ih₁ k₁
    obtain ⟨j₂, i₂, u₂⟩ := ih₂ k₂
    exact ⟨_, i₁.cat i₂, (u₁.cat u₂).of_eq (by ring)⟩

theorem sdiff (h : Dur S s e d) (hj : Dur (S ∩ S') s e j) : Dur (S \ S') s e (d - j) := by
  obtain ⟨i, h1, h2⟩ := hj.inter_union h.compl
  have hi : i = 0 := h1.eq_zero_of_empty fun t _ _ ht => ht.2 ht.1.1
  refine (h2.compl.congr fun t _ _ => ?_).of_eq (by rw [hi]; ring)
  simp only [mem_compl_iff, mem_union, mem_inter_iff, mem_diff]
  tauto

end Dur

variable {s e d d' : ℝ}

theorem exists_dur_inter_iff {j : ℝ} :
    (∃ S S', Dur S s e d ∧ Dur S' s e d' ∧ Dur (S ∩ S') s e j) ↔
      0 ≤ j ∧ j ≤ d ∧ j ≤ d' ∧ d + d' ≤ e - s + j := by
  constructor
  · rintro ⟨S, S', h, h', hj⟩
    obtain ⟨i, h1, h2⟩ := h.inter_union h'
    rw [h1.unique hj] at h2
    exact ⟨hj.nonneg, h.mono hj fun _ _ _ => And.left, h'.mono hj fun _ _ _ => And.right, by linarith [h2.le_span]⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨Icc s (s + d), Icc (s + d - j) (s + d - j + d'), (Dur.Icc le_rfl ?_ ?_).of_eq (by ring),
      (Dur.Icc ?_ ?_ ?_).of_eq (by ring), ?_⟩ <;> try linarith
    rw [Icc_inter_Icc, sup_eq_right.2 (by linarith), inf_eq_left.2 (by linarith)]
    exact (Dur.Icc (by linarith) (by linarith) (by linarith)).of_eq (by ring)

theorem dur_inter_settled_iff (h0 : 0 ≤ d) (h1 : d ≤ e - s) (h0' : 0 ≤ d') (h1' : d' ≤ e - s) :
    (∃ j, ∀ S S', Dur S s e d → Dur S' s e d' → Dur (S ∩ S') s e j) ↔
      d = 0 ∨ d = e - s ∨ d' = 0 ∨ d' = e - s := by
  constructor
  · rintro ⟨j, hj⟩
    have key i (h2 : 0 ≤ i) (h3 : i ≤ d) (h4 : i ≤ d') (h5 : d + d' ≤ e - s + i) : i = j := by
      obtain ⟨S, S', a, b, c⟩ := exists_dur_inter_iff.2 ⟨h2, h3, h4, h5⟩
      exact c.unique (hj S S' a b)
    have h := (key (min d d') (le_min h0 h0') (min_le_left _ _) (min_le_right _ _)
      (by rcases min_cases d d' with h | h <;> linarith)).trans
      (key (max 0 (d + d' - (e - s))) (le_max_left _ _) (max_le h0 (by linarith)) (max_le h0' (by linarith))
        (by linarith [le_max_right 0 (d + d' - (e - s))])).symm
    rcases min_cases d d' with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rcases max_cases 0 (d + d' - (e - s)) with ⟨h3, -⟩ | ⟨h3, -⟩ <;>
      rw [h2, h3] at h
    · exact .inl h
    · exact .inr (.inr (.inr (by linarith)))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl (by linarith))
  · intro H
    refine ⟨if d = 0 ∨ d' = 0 then 0 else min d d', fun S S' h h' => ?_⟩
    obtain ⟨i, hi, hu⟩ := h.inter_union h'
    have a := hi.nonneg
    have b := h.mono hi fun _ _ _ => And.left
    have c := h'.mono hi fun _ _ _ => And.right
    have k := hu.le_span
    refine hi.of_eq ?_
    split_ifs with hz
    · rcases hz with hz | hz <;> linarith
    · rw [not_or] at hz
      rcases H with H | H | H | H
      · exact absurd H hz.1
      · rw [min_eq_right (by linarith)]; linarith
      · exact absurd H hz.2
      · rw [min_eq_left (by linarith)]; linarith

namespace Hist
variable {V O : Type*} {D : SegmentLaw ℝ V} {Ev : O → V → V → Prop} {a c t j : ℝ} {x y : V} {P Q : V → Prop}

theorem mem_inter_iff (h : Hist D Ev a c x y) (hn : ¬ h.StepAt t) :
    t ∈ h.timesAny P ∩ h.timesAny Q ↔ t ∈ h.timesAny fun v => P v ∧ Q v :=
  ⟨fun ⟨⟨v, hv, hp⟩, _, hw, hq⟩ => ⟨v, hv, hp, h.visits_unique_of_no_step hn hw hv ▸ hq⟩,
    fun ⟨v, hv, hp, hq⟩ => ⟨⟨v, hv, hp⟩, v, hv, hq⟩⟩

theorem mem_inter_of_step (h : Hist D Ev a c x y) {σ : Step ℝ O V} (hσ : σ ∈ h.stepList) (hp : P σ.pre)
    (hq : Q σ.post) : σ.time ∈ h.timesAny P ∩ h.timesAny Q :=
  ⟨⟨_, (h.stepList_visits hσ).1, hp⟩, _, (h.stepList_visits hσ).2, hq⟩

theorem dur_inter_iff (h : Hist D Ev a c x y) :
    Dur (h.timesAny P ∩ h.timesAny Q) s e j ↔ h.TimeIn (fun v => P v ∧ Q v) s e j := by
  have hc t (hl : t ∉ h.stamps) := h.mem_inter_iff (P := P) (Q := Q) fun H => hl ((h.mem_stamps_iff t).2 H)
  exact ⟨fun H => H.modify_list _ fun t _ _ hl => hc t hl, fun H => H.modify_list _ fun t _ _ hl => (hc t hl).symm⟩

theorem timeIn_and_not (h : Hist D Ev a c x y) (hP : h.TimeIn P s e d) (hj : h.TimeIn (fun v => P v ∧ Q v) s e j) :
    h.TimeIn (fun v => P v ∧ ¬ Q v) s e (d - j) := by
  refine (hP.sdiff (h.dur_inter_iff.2 hj)).modify_list h.stamps fun t _ _ hl => ?_
  have hn : ¬ h.StepAt t := fun H => hl ((h.mem_stamps_iff t).2 H)
  exact ⟨fun ⟨⟨v, hv, hp⟩, hq⟩ => ⟨v, hv, hp, fun H => hq ⟨v, hv, H⟩⟩, fun ⟨v, hv, hp, hq⟩ =>
    ⟨⟨v, hv, hp⟩, fun ⟨_, hw, H⟩ => hq (h.visits_unique_of_no_step hn hw hv ▸ H)⟩⟩

end Hist

end Cascade.Histories.Time
