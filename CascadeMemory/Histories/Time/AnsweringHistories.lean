import CascadeMemory.Histories.Time.GapBehaviours

/-!
# Answering the timed histories of one system in another

Let `R w v` relate values of a system `(E, Ev')` to values of a system `(D, Ev)`, over the same time and with the same
operations.  From every formed `w` with `R w x`, every history from `x` is answered by a history with the same log whose
values are related to the values of the first at the same instant after as many steps, exactly when each single
segment and each single step is (`hist_answers_iff`).  Operations are assumed to lead from formed values to formed
values.

If related values are those with equal readouts, `σ w = ρ v`, it is enough for one history that the segments and the
steps of the operations that occur in it are answered.  The answering history then has the same readouts before and
after each occurrence, and at each instant after as many steps (`Hist.exists_same_readouts`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

universe u v v' w

variable {T : Type u} {V : Type v} {W : Type v'} {O : Type w}

/-- The behaviours in `A` can be followed by behaviours in `A'`, from every value in `Φ` related to their start.
`A a c p` says that `p` is one of them on `[a, c]`. -/
def SegAnswers [LE T] (A : T → T → (T → V) → Prop) (Φ : W → Prop) (A' : T → T → (T → W) → Prop) (R : W → V → Prop) :
    Prop :=
  ∀ ⦃a c p⦄, a ≤ c → A a c p → ∀ x', Φ x' → R x' (p a) →
    ∃ p', A' a c p' ∧ p' a = x' ∧ ∀ t, a ≤ t → t ≤ c → R (p' t) (p t)

/-- The steps in `S` can be followed by steps in `S'`, from every value in `Φ` related to their start. -/
def StepAnswers (S : V → V → Prop) (Φ : W → Prop) (S' : W → W → Prop) (R : W → V → Prop) : Prop :=
  ∀ ⦃x y⦄, S x y → ∀ x', Φ x' → R x' x → ∃ y', S' x' y' ∧ Φ y' ∧ R y' y

/-- The occurrence with the values before and after it replaced by their readouts. -/
def Step.map {K : Type*} (π : V → K) (s : Step T O V) : Step T O K := ⟨s.time, s.op, π s.pre, π s.post⟩

theorem Hist.exists_same_readouts [Preorder T] {K : Type*} {D : SegmentLaw T V} {E : SegmentLaw T W}
    {Ev : O → V → V → Prop} {Ev' : O → W → W → Prop} {Φ : W → Prop} {ρ : V → K} {σ : W → K}
    (hΦ : ∀ w, E.Φ w → Φ w) (hΦ' : ∀ w v, Φ w → σ w = ρ v → D.Φ v → E.Φ w)
    (hs : SegAnswers D.L.Adm Φ E.L.Adm fun w v => σ w = ρ v) {a c : T} {x y : V} (h : Hist D Ev a c x y)
    (hE : ∀ e ∈ h.ops, StepAnswers (Ev e.2) Φ (Ev' e.2) fun w v => σ w = ρ v) {w : W} (hw : Φ w) (hR : σ w = ρ x) :
    ∃ z, σ z = ρ y ∧ ∃ h' : Hist E Ev' a c w z, h'.stepList.map (Step.map σ) = h.stepList.map (Step.map ρ) ∧
      ∀ n t k, (∃ u, h'.VisitsAfter n t u ∧ σ u = k) ↔ ∃ v, h.VisitsAfter n t v ∧ ρ v = k := by
  induction h generalizing w with
  | done a x hx =>
    refine ⟨w, hR, .done a w (hΦ' w x hw hR hx), rfl, fun n t k => ?_⟩
    simp only [VisitsAfter, and_assoc, exists_and_left, exists_eq_left, hR]
  | @seg a b c x y p hab hp hx rest ih =>
    obtain ⟨q, hq, e, he⟩ := hs hab hp w hw (hR.trans (congrArg ρ hx.symm))
    obtain ⟨z, hz, r, h1, h2⟩ := ih hE (hΦ _ (E.formed hq b hab le_rfl)) (he b hab le_rfl)
    refine ⟨z, hz, .seg q hab hq e r, h1, fun n t k => ?_⟩
    simp only [VisitsAfter, or_and_right, exists_or, h2]
    refine or_congr_left ⟨?_, ?_⟩
    · rintro ⟨_, ⟨h3, ⟨h4, h5⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨h3, ⟨h4, h5⟩, rfl⟩, (he t h4 h5).symm⟩
    · rintro ⟨_, ⟨h3, ⟨h4, h5⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨h3, ⟨h4, h5⟩, rfl⟩, he t h4 h5⟩
  | @evt a c x x₁ y o ho rest ih =>
    obtain ⟨w₁, ho', hw₁, e⟩ := hE _ List.mem_cons_self ho w hw hR
    obtain ⟨z, hz, r, h1, h2⟩ := ih (fun e he => hE e (List.mem_cons_of_mem _ he)) hw₁ e
    refine ⟨z, hz, .evt o ho' r, ?_, fun n t k => ?_⟩
    · simp only [stepList, List.map_cons, h1, Step.map, hR, e]
    · cases n with
      | zero => simp only [VisitsAfter, and_assoc, exists_and_left, exists_eq_left, hR]
      | succ n => exact h2 n t k

theorem Hist.ops_eq_of_readouts [LE T] {K : Type*} {D : SegmentLaw T V} {E : SegmentLaw T W} {Ev : O → V → V → Prop}
    {Ev' : O → W → W → Prop} {ρ : V → K} {σ : W → K} {a a' c c' : T} {x y : V} {w z : W} {h : Hist D Ev a c x y}
    {h' : Hist E Ev' a' c' w z} (H : h'.stepList.map (Step.map σ) = h.stepList.map (Step.map ρ)) : h'.ops = h.ops := by
  have := congrArg (List.map Step.stamp) H
  rw [List.map_map, List.map_map] at this
  exact h'.stepList_stamp.symm.trans (this.trans h.stepList_stamp)

theorem Hist.visits_readout_iff [LE T] {K : Type*} {D : SegmentLaw T V} {E : SegmentLaw T W} {Ev : O → V → V → Prop}
    {Ev' : O → W → W → Prop} {ρ : V → K} {σ : W → K} {a c : T} {x y : V} {w z : W} {h : Hist D Ev a c x y}
    {h' : Hist E Ev' a c w z}
    (H : ∀ n t k, (∃ u, h'.VisitsAfter n t u ∧ σ u = k) ↔ ∃ v, h.VisitsAfter n t v ∧ ρ v = k) (t : T) (k : K) :
    (∃ u, h'.Visits t u ∧ σ u = k) ↔ ∃ v, h.Visits t v ∧ ρ v = k := by
  simp only [visits_iff_exists_after, ← exists_and_right]
  rw [exists_comm, exists_congr (H · t k), exists_comm]

theorem Follows.exists_answer [Preorder T] {D : SegmentLaw T V} {E : SegmentLaw T W} {Ev : O → V → V → Prop}
    {Ev' : O → W → W → Prop} {R : W → V → Prop} (hs : SegAnswers D.L.Adm E.Φ E.L.Adm R)
    (hE : ∀ o, StepAnswers (Ev o) E.Φ (Ev' o) R) {c : T} :
    ∀ {a : T} {l : List (T × O)} {p : ℕ → T → V}, Follows D Ev c a l p → ∀ {w}, E.Φ w → R w (p 0 a) →
      ∃ q, Follows E Ev' c a l q ∧ q 0 a = w ∧ ∀ n t, InGap c a l n t → R (q n t) (p n t)
  | a, [], p, h, w, hw, hR => by
    obtain ⟨q, h1, h2, h3⟩ := hs h.1 h.2 w hw hR
    exact ⟨fun _ => q, ⟨h.1, h1⟩, h2, fun | 0, t, ht => h3 t ht.1 ht.2⟩
  | a, e :: l, p, h, w, hw, hR => by
    obtain ⟨f, h1, h2, h3⟩ := hs h.1 h.2.1 w hw hR
    obtain ⟨z, h4, hz, h5⟩ := hE _ h.2.2.1 _ (E.formed h1 _ h.1 le_rfl) (h3 _ h.1 le_rfl)
    obtain ⟨q, h6, rfl, h7⟩ := Follows.exists_answer hs hE h.2.2.2 hz h5
    let q' : ℕ → T → W := fun n => n.casesOn f q
    exact ⟨q', ⟨h.1, h1, h4, h6⟩, h2, fun | 0, t, ht => h3 t ht.1 ht.2 | n + 1, t, ht => h7 n t ht⟩

theorem hist_answers_iff [LinearOrder T] [Nonempty T] {D : SegmentLaw T V} {E : SegmentLaw T W}
    {Ev : O → V → V → Prop} {Ev' : O → W → W → Prop} {R : W → V → Prop} (hD : ∀ o x y, Ev o x y → D.Φ x ∧ D.Φ y)
    (hE : ∀ o x y, Ev' o x y → E.Φ x ∧ E.Φ y) :
    (∀ (a c : T) (x y : V) (h : Hist D Ev a c x y) (w : W), E.Φ w → R w x →
      ∃ z, R z y ∧ ∃ h' : Hist E Ev' a c w z, h'.ops = h.ops ∧
        ∀ n t, (∀ v, h.VisitsAfter n t v → ∃ u, h'.VisitsAfter n t u ∧ R u v) ∧
          ∀ u, h'.VisitsAfter n t u → ∃ v, h.VisitsAfter n t v ∧ R u v) ↔
      SegAnswers D.L.Adm E.Φ E.L.Adm R ∧ ∀ o, StepAnswers (Ev o) E.Φ (Ev' o) R := by
  constructor
  · refine fun H => ⟨fun a c p hac hp w hw hR => ?_, fun o x y ho w hw hR => ?_⟩
    · obtain ⟨z, -, h', h1, h2⟩ := H a c _ _ (.seg p hac hp rfl (.done c _ (D.formed hp c hac le_rfl))) w hw hR
      obtain ⟨q, h3, h4, -, -, h5⟩ := h'.exists_follows fun o x y ho => (hE o x y ho).1
      rw [h1] at h3 h5
      refine ⟨q 0, h3.2, h4, fun t t1 t2 => ?_⟩
      obtain ⟨v, hv, hR'⟩ := (h2 0 t).2 _ ((h5 0 t _).2 ⟨⟨t1, t2⟩, rfl⟩)
      rcases hv with ⟨-, -, rfl⟩ | ⟨-, rfl, rfl⟩ <;> exact hR'
    · obtain ⟨a⟩ := ‹Nonempty T›
      obtain ⟨z, hz, h', h1, -⟩ := H a a x y (.evt o ho (.done a y (hD o x y ho).2)) w hw hR
      obtain ⟨q, h3, h4, h5, -, -⟩ := h'.exists_follows fun o x y ho => (hE o x y ho).1
      rw [h1] at h3 h5
      have h6 : Ev' o (q 0 a) (q 1 a) := h3.2.2.1
      rw [h4, show q 1 a = z from h5] at h6
      exact ⟨z, h6, (hE _ _ _ h6).2, hz⟩
  · rintro ⟨h1, h2⟩ a c x y h w hw hR
    obtain ⟨p, h3, hx, hy, -, h4⟩ := h.exists_follows fun o x y ho => (hD o x y ho).1
    obtain ⟨q, h5, rfl, h6⟩ := h3.exists_answer h1 h2 hw (hx.symm ▸ hR)
    obtain ⟨h', -, h7, h8⟩ := h5.exists_hist
    refine ⟨_, hy.subst (motive := R _) (h6 _ _ h3.stop_mem), h', h7, fun n t => ⟨fun v hv => ?_, fun u hu => ?_⟩⟩
    · obtain ⟨ht, rfl⟩ := (h4 n t v).1 hv
      exact ⟨_, (h8 n t _).2 ⟨ht, rfl⟩, h6 n t ht⟩
    · obtain ⟨ht, rfl⟩ := (h8 n t u).1 hu
      exact ⟨_, (h4 n t _).2 ⟨ht, rfl⟩, h6 n t ht⟩

end Cascade.Histories.Time
