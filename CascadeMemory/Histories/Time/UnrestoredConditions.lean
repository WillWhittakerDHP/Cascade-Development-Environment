import CascadeMemory.Histories.Time.Followers
import CascadeMemory.Histories.Time.Onsets

/-!
# Conditions that no move restores

A move leads along a segment or by a step (`Moves`).  If no move leads from a value without `P` to one with it, then
`P` at the end of a history gives `P` at every visit (`Hist.throughout_of_stop`), and `P` at any visit gives it at the
visits of all earlier instants (`Hist.holds_before`).  Where steps lead to formed values the hypothesis is also
necessary: the value at the end shows, for every history, whether `P` held throughout exactly when no move restores `P`
(`stop_settles_throughout_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

variable {T V O : Type*} [LinearOrder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {P : V → Prop} {a c s t : T}
  {x y v w : V}

theorem Hist.start_of_visit (hP : ∀ x y, Moves D Ev x y → P y → P x) (h : Hist D Ev a c x y) (hv : h.Visits t v)
    (hPv : P v) : P x := by
  refine (h.start_or_onset_of_visit (P := P) (S := ∅) (fun {a b p} hp t h1 h2 => ?_) (fun o x z hE hx hz => ?_)
    hv hPv).resolve_right fun ⟨_, _, _, h⟩ => h
  · exact hP _ _ (.inl ⟨a, t, p, h1, D.L.mono le_rfl h1 h2 hp, rfl, rfl⟩)
  · exact hx (hP _ _ (.inr ⟨o, hE⟩) hz)

theorem Hist.holds_before (hP : ∀ x y, Moves D Ev x y → P y → P x) (h : Hist D Ev a c x y) (hst : s < t)
    (hv : h.Visits s v) (hw : h.Visits t w) (hPw : P w) : P v := by
  induction h with
  | done => exact absurd (hv.1.trans hw.1.symm) hst.ne
  | @seg a b _ _ _ p hab hp hx rest ih =>
    have back {m : T} (h1 : a ≤ s) (h2 : s ≤ m) (h3 : m ≤ b) (hm : P (p m)) : P (p s) :=
      hP _ _ (.inl ⟨s, m, p, h2, D.L.mono h1 h2 h3 hp, rfl, rfl⟩) hm
    rcases hv with ⟨h1, h2, rfl⟩ | hv <;> rcases hw with ⟨h3, h4, rfl⟩ | hw
    · exact back h1 hst.le h4 hPw
    · exact back h1 h2 le_rfl (rest.start_of_visit hP hw hPw)
    · exact absurd ((rest.visits_time hv).1.trans_lt hst) h4.not_gt
    · exact ih hv hw
  | evt o hE rest ih =>
    rcases hw with ⟨rfl, -⟩ | hw
    · rcases hv with ⟨e, -⟩ | hv
      · exact absurd e hst.ne
      · exact absurd (rest.visits_time hv).1 hst.not_ge
    · rcases hv with ⟨-, rfl⟩ | hv
      · exact hP _ _ (.inr ⟨o, hE⟩) (rest.start_of_visit hP hw hPw)
      · exact ih hv hw

theorem Hist.throughout_of_stop (hP : ∀ x y, Moves D Ev x y → P y → P x) (h : Hist D Ev a c x y) (hy : P y)
    (hv : h.Visits t v) : P v := by
  induction h with
  | done => exact hv.2 ▸ hy
  | @seg a b _ _ _ p hab hp hx rest ih =>
    rcases hv with ⟨h1, h2, rfl⟩ | hv
    · exact hP _ _ (.inl ⟨t, b, p, h2, D.L.mono h1 h2 le_rfl hp, rfl, rfl⟩) (rest.start_of_visit hP rest.visits_stop hy)
    · exact ih hy hv
  | evt o hE rest ih =>
    rcases hv with ⟨-, rfl⟩ | hv
    · exact hP _ _ (.inr ⟨o, hE⟩) (rest.start_of_visit hP rest.visits_stop hy)
    · exact ih hy hv

theorem stop_settles_throughout_iff [Nonempty T] (hE : ∀ o x z, Ev o x z → D.Φ z) :
    (∀ (a c : T) (x y : V) (h : Hist D Ev a c x y), P y ↔ ∀ t v, h.Visits t v → P v) ↔
      ∀ x y, Moves D Ev x y → P y → P x := by
  constructor
  · rintro H x y (⟨a, t, p, hat, hp, rfl, rfl⟩ | ⟨o, h⟩) hy
    · let k : Hist D Ev a t (p a) (p t) := .seg p hat hp rfl (.done t _ (D.formed hp t hat le_rfl))
      exact (H _ _ _ _ k).1 hy a _ k.visits_start
    · obtain ⟨a⟩ := ‹Nonempty T›
      let k : Hist D Ev a a x y := .evt o h (.done a y (hE o x y h))
      exact (H _ _ _ _ k).1 hy a _ k.visits_start
  · exact fun hP a c x y h => ⟨fun hy t v => h.throughout_of_stop hP hy, fun H => H c y h.visits_stop⟩

end Cascade.Histories.Time
