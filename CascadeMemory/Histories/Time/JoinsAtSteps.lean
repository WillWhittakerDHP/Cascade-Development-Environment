import CascadeMemory.Histories.Time.SegmentedHistories

/-!
# Joining histories, and splitting them at a step

Joining histories is associative (`Hist.append_assoc`), and `Hist.done`, the history of one formed value with neither
segment nor step, is a unit on either side (`Hist.done_append`, `Hist.append_done`).

If every step starts from a formed value, a history is the join of a part with the steps before its `n`-th step and a
part with that step and the later ones (`Hist.exists_append_before_step`).  If every step ends at a formed value, it is
the join of a part with the steps through the `n`-th and a part with the later ones (`Hist.exists_append_after_step`).
The parts meet at the instant of the step, at the value before it and at the value after it respectively.
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.Hist

universe u v w

variable {T : Type u} {V : Type v} {O : Type w} [LE T] {D : SegmentLaw T V} {Ev : O → V → V → Prop}
  {a b c d : T} {x y z v : V}

theorem done_append (hx : D.Φ x) (h : Hist D Ev a c x y) : (done a x hx).append h = h := rfl

theorem append_done (h : Hist D Ev a c x y) (hy : D.Φ y) : h.append (done c y hy) = h := by
  induction h with
  | done => rfl
  | seg p hab hp hx _ ih => exact congrArg (seg p hab hp hx) (ih hy)
  | evt o h _ ih => exact congrArg (evt o h) (ih hy)

theorem append_assoc (h : Hist D Ev a b x y) (r : Hist D Ev b c y z) (s : Hist D Ev c d z v) :
    (h.append r).append s = h.append (r.append s) := by
  induction h with
  | done => rfl
  | seg p hab hp hx _ ih => exact congrArg (seg p hab hp hx) (ih r)
  | evt o h _ ih => exact congrArg (evt o h) (ih r)

theorem exists_append_before_step (hΦ : ∀ o x z, Ev o x z → D.Φ x) (h : Hist D Ev a c x y) {n : ℕ} {s : Step T O V}
    (hs : h.stepList[n]? = some s) : ∃ (p : Hist D Ev a s.time x s.pre) (r : Hist D Ev s.time c s.pre y),
      p.append r = h ∧ p.stepList = h.stepList.take n ∧ r.stepList = h.stepList.drop n := by
  induction h generalizing n with
  | done => cases hs
  | seg p hab hp hx _ ih =>
    obtain ⟨q, r, e, h1, h2⟩ := ih hs
    exact ⟨seg p hab hp hx q, r, congrArg (seg p hab hp hx) e, h1, h2⟩
  | evt o hE rest ih =>
    cases n with
    | zero => cases hs; exact ⟨done _ _ (hΦ _ _ _ hE), evt o hE rest, rfl, rfl, rfl⟩
    | succ n =>
      obtain ⟨q, r, e, h1, h2⟩ := ih hs
      exact ⟨evt o hE q, r, congrArg (evt o hE) e, congrArg (List.cons _) h1, h2⟩

theorem exists_append_after_step (hΦ : ∀ o x z, Ev o x z → D.Φ z) (h : Hist D Ev a c x y) {n : ℕ} {s : Step T O V}
    (hs : h.stepList[n]? = some s) : ∃ (p : Hist D Ev a s.time x s.post) (r : Hist D Ev s.time c s.post y),
      p.append r = h ∧ p.stepList = h.stepList.take (n + 1) ∧ r.stepList = h.stepList.drop (n + 1) := by
  induction h generalizing n with
  | done => cases hs
  | seg p hab hp hx _ ih =>
    obtain ⟨q, r, e, h1, h2⟩ := ih hs
    exact ⟨seg p hab hp hx q, r, congrArg (seg p hab hp hx) e, h1, h2⟩
  | evt o hE rest ih =>
    cases n with
    | zero => cases hs; exact ⟨evt o hE (done _ _ (hΦ _ _ _ hE)), rest, rfl, rfl, rfl⟩
    | succ n =>
      obtain ⟨q, r, e, h1, h2⟩ := ih hs
      exact ⟨evt o hE q, r, congrArg (evt o hE) e, congrArg (List.cons _) h1, h2⟩

end Cascade.Histories.Time.Hist
