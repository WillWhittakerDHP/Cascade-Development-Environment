import CascadeMemory.Histories.JointReturns.CommonHistory

/-!
# Which histories have the same records

When every kind is watched by somebody, two histories have the same records exactly when exchanging
neighbouring occurrences that nobody watches together turns one into the other (`sameRecords_iff`).  The records fix
the word itself exactly when every kind is watched and any two neighbours in it are watched together (`unique_iff`).
A dependence relation of kinds is the case of one observer for each two dependent kinds (`sameOrder_iff_of_dependence`).
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.CommonHistory

open Relation (ReflTransGen)

variable {L : Type} {ι : Type*} (A : ι → L → Prop)

/-- `w'` is `w` with two neighbouring occurrences exchanged that no observer watches together. -/
def Exchange (w w' : List L) : Prop :=
  ∃ s x y t, w = s ++ x :: y :: t ∧ w' = s ++ y :: x :: t ∧ ¬ ∃ i, A i x ∧ A i y

variable {A}

theorem Exchange.cons {w w' : List L} (a : L) : Exchange A w w' → Exchange A (a :: w) (a :: w')
  | ⟨s, x, y, t, h, h', hn⟩ => ⟨a :: s, x, y, t, by simp [h], by simp [h'], hn⟩

theorem Exchange.proj_eq [∀ i, DecidablePred (A i)] {w w' : List L} (h : Exchange A w w') (i : ι) :
    proj (A i) w = proj (A i) w' := by
  obtain ⟨s, x, y, t, rfl, rfl, hn⟩ := h
  rw [proj_append, proj_append]
  by_cases hx : A i x
  · have hy : ¬ A i y := fun hy => hn ⟨i, hx, hy⟩
    simp [proj, hx, hy]
  · simp [proj, List.filter_cons, hx]

private theorem move {a : L} : ∀ {s : List L} (t : List L), (∀ b ∈ s, ¬ ∃ i, A i a ∧ A i b) →
    ReflTransGen (Exchange A) (a :: (s ++ t)) (s ++ a :: t)
  | [], _, _ => .refl
  | b :: _, t, h => .head ⟨[], a, b, _, rfl, rfl, h b (by simp)⟩
      (ReflTransGen.lift (b :: ·) (fun _ _ => Exchange.cons b) _ _
        (move t fun c hc => h c (List.mem_cons_of_mem _ hc)))

theorem proj_eq_of_exchanges [∀ i, DecidablePred (A i)] {w w' : List L}
    (h : ReflTransGen (Exchange A) w w') (i : ι) : proj (A i) w = proj (A i) w' := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (h.proj_eq i)

theorem sameRecords_iff [∀ i, DecidablePred (A i)] (hA : ∀ x, ∃ i, A i x) {w w' : List L} :
    (∀ i, proj (A i) w = proj (A i) w') ↔ ReflTransGen (Exchange A) w w' := by
  refine ⟨fun h => ?_, proj_eq_of_exchanges⟩
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil => exact .refl
    | cons b t => obtain ⟨i, hi⟩ := hA b; simpa [proj, hi] using h i
  | cons a w ih =>
    obtain ⟨i, hi⟩ := hA a
    have ha : a ∈ proj (A i) w' := by rw [← h i, proj_cons_pos _ hi]; simp
    obtain ⟨s, t, rfl, has⟩ := List.eq_append_cons_of_mem (List.mem_filter.1 ha).1
    have hs : ∀ b ∈ s, ¬ ∃ i, A i a ∧ A i b := fun b hb ⟨j, h1, h2⟩ => by
      have e := h j
      rw [proj_cons_pos _ h1, proj_append] at e
      have hb' : b ∈ proj (A j) s := List.mem_filter.2 ⟨hb, by simpa using h2⟩
      obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hb')
      rw [hl] at e
      exact has ((List.cons.inj e).1 ▸ (List.mem_filter.1 (hl ▸ List.mem_cons_self : c ∈ proj (A j) s)).1)
    have hm := move t hs
    refine .trans (ReflTransGen.lift (a :: ·) (fun _ _ => Exchange.cons a) _ _ (ih fun j => ?_)) hm
    have e := (h j).trans (proj_eq_of_exchanges hm j).symm
    by_cases hj : A j a
    · simpa [proj_cons_pos _ hj] using e
    · simpa [proj_cons_neg _ hj] using e

theorem sameOrder_iff_of_dependence [DecidableEq L] {D : L → L → Prop} (hr : ∀ x, D x x) (hs : ∀ x y, D x y → D y x)
    {w w' : List L} :
    (∀ x y, D x y → proj (fun z => z = x ∨ z = y) w = proj (fun z => z = x ∨ z = y) w') ↔
      ReflTransGen (fun v v' => ∃ s x y t, v = s ++ x :: y :: t ∧ v' = s ++ y :: x :: t ∧ ¬ D x y) w w' := by
  have hD : ∀ x y, (∃ p : {p : L × L // D p.1 p.2}, (x = p.1.1 ∨ x = p.1.2) ∧ (y = p.1.1 ∨ y = p.1.2)) ↔ D x y :=
    fun x y => ⟨by rintro ⟨⟨⟨a, b⟩, h⟩, rfl | rfl, rfl | rfl⟩; exacts [hr _, h, hs _ _ h, hr _],
      fun h => ⟨⟨(x, y), h⟩, .inl rfl, .inr rfl⟩⟩
  have := sameRecords_iff (A := fun (p : {p : L × L // D p.1 p.2}) z => z = p.1.1 ∨ z = p.1.2)
    (fun x => ⟨⟨(x, x), hr x⟩, .inl rfl⟩) (w := w) (w' := w')
  unfold Exchange at this
  simp only [hD] at this
  exact Iff.trans ⟨fun h p => h _ _ p.2, fun h x y hxy => h ⟨(x, y), hxy⟩⟩ this

theorem unique_iff [∀ i, DecidablePred (A i)] {w : List L} :
    (∀ w', (∀ i, proj (A i) w' = proj (A i) w) → w' = w) ↔
      (∀ x, ∃ i, A i x) ∧ w.IsChain fun x y => ∃ i, A i x ∧ A i y := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  constructor
  · intro h
    have hA : ∀ x, ∃ i, A i x := fun x => by
      by_contra hx
      push Not at hx
      simpa using h (w ++ [x]) fun i => by simp [proj, hx i]
    refine ⟨hA, fun x y s t e => ?_⟩
    by_contra hn
    have := h (s ++ y :: x :: t) fun i => (Exchange.proj_eq ⟨s, x, y, t, e, rfl, hn⟩ i).symm
    rw [e, List.append_cancel_left_eq, List.cons.injEq] at this
    exact hn (this.1 ▸ (hA y).imp fun _ h => ⟨h, h⟩)
  · rintro ⟨hA, h⟩ w' hw
    rcases ((sameRecords_iff hA).1 fun i => (hw i).symm).cases_head with e | ⟨_, ⟨s, x, y, t, e, -, hn⟩, -⟩
    · exact e.symm
    · exact absurd (h e) hn

end Cascade.Histories.JointReturns.CommonHistory
