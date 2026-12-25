import CascadeMemory.Histories.Time.SegmentedHistories

/-!
# Whether a condition was ever met, from the start and the operations that bring it about

Suppose that a condition `P` which holds somewhere on a segment holds at its start, and that a step from a value without
`P` to one with it uses an operation in `S`.  A history meets `P` by the time `t` only if it starts with `P` or an
operation in `S` is dated `t` or earlier (`Hist.start_or_onset_of_visit`).  If moreover every step with an operation in
`S` leads to `P`, the start and the log restricted to `S` settle whether `P` is ever met (`Hist.exists_visit_iff`).

Suppose that a condition `Q` which holds somewhere on a segment holds at its start, and that a step from a value without
`Q` to one with it starts from a value with `P`.  Then a history that starts without `Q` and meets `Q` at `t` met `P` at
`t` or earlier (`Hist.exists_earlier_visit`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.Hist

variable {T V O : Type*} [Preorder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {P Q : V → Prop} {S : Set O}
  {a c t : T} {x y v : V}

theorem start_or_onset_of_visit
    (hD : ∀ {a b : T} {p : T → V}, D.L.Adm a b p → ∀ t, a ≤ t → t ≤ b → P (p t) → P (p a))
    (hS : ∀ o x z, Ev o x z → ¬ P x → P z → o ∈ S) (h : Hist D Ev a c x y) (hv : h.Visits t v) (hP : P v) :
    P x ∨ ∃ e ∈ h.ops, e.1 ≤ t ∧ e.2 ∈ S := by
  induction h with
  | done => exact .inl (hv.2 ▸ hP)
  | seg p hab hp hx rest ih =>
    rcases hv with ⟨h1, h2, rfl⟩ | hv
    · exact .inl (hx ▸ hD hp t h1 h2 hP)
    · exact (ih hv).imp_left fun h => hx ▸ hD hp _ hab le_rfl h
  | @evt a _ x z _ o hE rest ih =>
    rcases hv with ⟨-, rfl⟩ | hv
    · exact .inl hP
    rcases ih hv with h | ⟨e, he, h⟩
    · by_cases hx : P x
      · exact .inl hx
      · exact .inr ⟨(a, o), List.mem_cons_self, (rest.visits_time hv).1, hS o x z hE hx h⟩
    · exact .inr ⟨e, List.mem_cons_of_mem _ he, h⟩

theorem exists_visit_iff
    (hD : ∀ {a b : T} {p : T → V}, D.L.Adm a b p → ∀ t, a ≤ t → t ≤ b → P (p t) → P (p a))
    (hS : ∀ o x z, Ev o x z → ¬ P x → P z → o ∈ S) (hS' : ∀ o x z, Ev o x z → o ∈ S → P z) (h : Hist D Ev a c x y) :
    (∃ t v, h.Visits t v ∧ P v) ↔ P x ∨ ∃ e ∈ h.ops, e.2 ∈ S := by
  constructor
  · rintro ⟨t, v, hv, hP⟩
    exact (h.start_or_onset_of_visit hD hS hv hP).imp_right fun ⟨e, he, h⟩ => ⟨e, he, h.2⟩
  · rintro (hP | ⟨e, he, heS⟩)
    · exact ⟨a, x, h.visits_start, hP⟩
    · rw [← h.stepList_stamp] at he
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
      exact ⟨s.time, s.post, (h.stepList_visits hs).2, hS' _ _ _ (h.stepList_ev hs) heS⟩

theorem exists_earlier_visit
    (hD : ∀ {a b : T} {p : T → V}, D.L.Adm a b p → ∀ t, a ≤ t → t ≤ b → Q (p t) → Q (p a))
    (hQ : ∀ o x z, Ev o x z → ¬ Q x → Q z → P x) (h : Hist D Ev a c x y) (hx : ¬ Q x) (hv : h.Visits t v) (hv' : Q v) :
    ∃ s w, s ≤ t ∧ h.Visits s w ∧ P w := by
  induction h with
  | done => exact absurd (hv.2 ▸ hv') hx
  | seg p hab hp e rest ih =>
    rcases hv with ⟨h1, h2, rfl⟩ | hv
    · exact absurd (e ▸ hD hp t h1 h2 hv') hx
    · obtain ⟨s, w, h1, h2, h3⟩ := ih (fun h => hx (e ▸ hD hp _ hab le_rfl h)) hv
      exact ⟨s, w, h1, .inr h2, h3⟩
  | @evt a _ x z _ o hE rest ih =>
    rcases hv with ⟨-, rfl⟩ | hv
    · exact absurd hv' hx
    by_cases hz : Q z
    · exact ⟨a, x, (rest.visits_time hv).1, .inl ⟨rfl, rfl⟩, hQ o x z hE hx hz⟩
    · obtain ⟨s, w, h1, h2, h3⟩ := ih hz hv
      exact ⟨s, w, h1, .inr h2, h3⟩

end Cascade.Histories.Time.Hist
