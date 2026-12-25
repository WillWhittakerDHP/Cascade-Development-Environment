import CascadeMemory.Histories.Time.TimeInConditions

/-!
# Levels that rise in one mode only

Let `q` be a real quantity of the values of a history that no step raises and that does not rise over a segment outside
the mode `P`.  If `q` is higher at the end than at the start, some value in the mode was visited
(`Hist.exists_visit_of_rise`).  Let moreover `q` rise at most at the rate `ρ` over every segment, and let the inside of
each segment lie in the mode or outside it.  Then the rise is at most `ρ` times the time spent in the mode
(`Hist.rise_le_mul_timeIn`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.Hist

variable {V O : Type*} {D : SegmentLaw ℝ V} {Ev : O → V → V → Prop} {P : V → Prop} {q : V → ℝ} {ρ a c d : ℝ} {x y : V}

theorem exists_visit_of_rise
    (hoff : ∀ {a b : ℝ} {p : ℝ → V}, a ≤ b → D.L.Adm a b p → (∀ t, a < t → t < b → ¬ P (p t)) → q (p b) ≤ q (p a))
    (hE : ∀ o x z, Ev o x z → q z ≤ q x) (h : Hist D Ev a c x y) (hq : q x < q y) : ∃ t v, h.Visits t v ∧ P v := by
  by_contra! H
  refine hq.not_ge ?_
  clear hq
  induction h with
  | done => exact le_rfl
  | seg p hab hp hx rest ih =>
    subst hx
    exact (ih fun t v hv => H t v (.inr hv)).trans (hoff hab hp fun t h1 h2 => H t _ (.inl ⟨h1.le, h2.le, rfl⟩))
  | evt o h rest ih => exact (ih fun t v hv => H t v (.inr hv)).trans (hE o _ _ h)

theorem rise_le_mul_timeIn
    (hon : ∀ {a b : ℝ} {p : ℝ → V}, a ≤ b → D.L.Adm a b p → q (p b) - q (p a) ≤ ρ * (b - a))
    (hoff : ∀ {a b : ℝ} {p : ℝ → V}, a ≤ b → D.L.Adm a b p → (∀ t, a < t → t < b → ¬ P (p t)) → q (p b) ≤ q (p a))
    (hE : ∀ o x z, Ev o x z → q z ≤ q x) (h : Hist D Ev a c x y) (hc : h.SegConst P) (hd : h.TimeIn P a c d) :
    q y - q x ≤ ρ * d := by
  obtain rfl := hd.unique (h.timeIn_scan hc)
  clear hd
  induction h with
  | done => simp [scan]
  | @seg a b _ _ _ p hab hp hx rest ih =>
    subst hx
    have hr := ih hc.2
    rw [scan, mul_add]
    rcases hab.eq_or_lt with rfl | hlt
    · simpa using hr
    have hm : a < (a + b) / 2 ∧ (a + b) / 2 < b := by constructor <;> linarith
    rcases hc.1 with h | h
    · rw [if_pos (h _ hm.1 hm.2)]
      linarith [hon hab hp]
    · rw [if_neg (h _ hm.1 hm.2)]
      linarith [hoff hab hp h]
  | evt o h rest ih =>
    have hr := ih hc
    rw [scan]
    linarith [hE o _ _ h]

end Cascade.Histories.Time.Hist
