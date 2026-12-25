import CascadeMemory.Histories.Time.Followers

/-!
# When the start and a readout determine a timed history

Let `f` read the values of timed histories, and let operations lead from formed values to formed values.  Any two
histories with the same start, the same log and the same readouts at each instant after as many steps have the same
values there exactly when this holds of single segments and of single steps (`hist_determined_iff`).  By
`readouts_after_iff` in `OccurrencesAndVisits.lean` it is the same to give the occurrences with their readouts and the
readouts at each instant.  With a constant readout: the start and the log determine the values exactly when the start
of a segment determines the segment, and the value before a step the value after it (`hist_determined_by_log_iff`).

A joint history of a system and its follower gives a history of the system alone (`exists_hist_of_follow`).  The
follower keeps its bearer and has the output of the system as its reference throughout a joint history
(`follow_visits`).  So if its bearer and its reference determine it among its formed values, then the start and
the log of a joint history and the values of the system determine all its values (`follower_determined`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

universe u v w

variable {T : Type u} {V : Type v} {O : Type w} {K : Type*}

/-- A segment is determined by its start and its readouts. -/
def SegDetermined [LE T] (D : SegmentLaw T V) (f : V → K) : Prop :=
  ∀ ⦃a c p q⦄, a ≤ c → D.L.Adm a c p → D.L.Adm a c q → p a = q a → (∀ t, a ≤ t → t ≤ c → f (p t) = f (q t)) →
    ∀ t, a ≤ t → t ≤ c → p t = q t

/-- The value after a step is determined by the operation, the value before it and the readout after it. -/
def StepDetermined (Ev : O → V → V → Prop) (f : V → K) : Prop :=
  ∀ ⦃o x y z⦄, Ev o x y → Ev o x z → f y = f z → y = z

theorem Follows.eq_of_readout [Preorder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop} {f : V → K}
    (hs : SegDetermined D f) (hE : StepDetermined Ev f) {c : T} :
    ∀ {a : T} {l : List (T × O)} {p q : ℕ → T → V}, Follows D Ev c a l p → Follows D Ev c a l q → p 0 a = q 0 a →
      (∀ n t, InGap c a l n t → f (p n t) = f (q n t)) → ∀ n t, InGap c a l n t → p n t = q n t
  | _, [], _, _, h, h', h0, H, 0, t, ht => hs h.1 h.2 h'.2 h0 (fun t h1 h2 => H 0 t ⟨h1, h2⟩) t ht.1 ht.2
  | a, e :: l, p, q, h, h', h0, H, n, t, ht => by
    have h1 := hs h.1 h.2.1 h'.2.1 h0 fun t h1 h2 => H 0 t ⟨h1, h2⟩
    cases n with
    | zero => exact h1 t ht.1 ht.2
    | succ n =>
      have h2 := h'.2.2.1
      rw [← h1 e.1 h.1 le_rfl] at h2
      exact Follows.eq_of_readout hs hE (p := fun n => p (n + 1)) (q := fun n => q (n + 1)) h.2.2.2 h'.2.2.2
        (hE h.2.2.1 h2 (H 1 e.1 (Follows.start_mem h.2.2.2))) (fun n t ht => H (n + 1) t ht) n t ht

section Determined
variable [LinearOrder T] {D : SegmentLaw T V} {Ev : O → V → V → Prop}

theorem Hist.visitsAfter_eq_of_readout {f : V → K} (hD : ∀ o x y, Ev o x y → D.Φ x) (hs : SegDetermined D f)
    (hE : StepDetermined Ev f) {a c : T} {x y z : V} (h : Hist D Ev a c x y) (h' : Hist D Ev a c x z)
    (hl : h.ops = h'.ops)
    (H : ∀ n t k, (∃ v, h.VisitsAfter n t v ∧ f v = k) ↔ ∃ v, h'.VisitsAfter n t v ∧ f v = k) (n : ℕ) (t : T) (v : V) :
    h.VisitsAfter n t v ↔ h'.VisitsAfter n t v := by
  obtain ⟨p, h1, h2, -, -, h4⟩ := h.exists_follows hD
  obtain ⟨q, h1', h2', -, -, h4'⟩ := h'.exists_follows hD
  rw [← hl] at h1' h4'
  rw [h4, h4']
  refine and_congr_right fun ht => ?_
  rw [Follows.eq_of_readout hs hE h1 h1' (h2.trans h2'.symm) (fun n t ht => ?_) n t ht]
  obtain ⟨v, hv, e⟩ := (H n t _).1 ⟨_, (h4 n t _).2 ⟨ht, rfl⟩, rfl⟩
  rw [← e, ((h4' n t v).1 hv).2]

theorem hist_determined_iff [Nonempty T] {f : V → K} (hD : ∀ o x y, Ev o x y → D.Φ x ∧ D.Φ y) :
    (∀ (a c : T) (x y z : V) (h : Hist D Ev a c x y) (h' : Hist D Ev a c x z), h.ops = h'.ops →
      (∀ n t k, (∃ v, h.VisitsAfter n t v ∧ f v = k) ↔ ∃ v, h'.VisitsAfter n t v ∧ f v = k) →
        ∀ n t v, h.VisitsAfter n t v ↔ h'.VisitsAfter n t v) ↔ SegDetermined D f ∧ StepDetermined Ev f := by
  refine ⟨fun H => ⟨fun a c p q hac hp hq h0 hf t h1 h2 => ?_, fun o x y z hy hz hf => ?_⟩,
    fun ⟨hs, hE⟩ a c x y z h h' => h.visitsAfter_eq_of_readout (fun o x y ho => (hD o x y ho).1) hs hE h'⟩
  · have vis {r : T → V} (hr : D.L.Adm a c r) (e : r a = p a) (n : ℕ) (s : T) (v : V) :
        (Hist.seg (Ev := Ev) r hac hr e (.done c _ (D.formed hr c hac le_rfl))).VisitsAfter n s v ↔
          n = 0 ∧ (a ≤ s ∧ s ≤ c) ∧ v = r s := by
      refine ⟨?_, .inl⟩
      rintro (h | ⟨rfl, rfl, rfl⟩)
      exacts [h, ⟨rfl, ⟨hac, le_rfl⟩, rfl⟩]
    refine (((vis hq h0.symm 0 t _).1 ((H a c _ _ _ (.seg p hac hp rfl (.done c _ (D.formed hp c hac le_rfl)))
      (.seg q hac hq h0.symm (.done c _ (D.formed hq c hac le_rfl))) rfl (fun n s k => ?_) 0 t (p t)).1
        ((vis hp rfl 0 t _).2 ⟨rfl, ⟨h1, h2⟩, rfl⟩))).2.2)
    simp only [vis, and_assoc, exists_and_left, exists_eq_left]
    exact and_congr_right fun _ => and_congr_right fun h3 => and_congr_right fun h4 => by rw [hf s h3 h4]
  · obtain ⟨a⟩ := ‹Nonempty T›
    refine ((H a a x y z (.evt o hy (.done a y (hD o x y hy).2)) (.evt o hz (.done a z (hD o x z hz).2)) rfl
      (fun n t k => ?_) 1 a y).1 ⟨rfl, rfl, rfl⟩).2.2
    cases n with
    | zero => rfl
    | succ n => simp only [Hist.VisitsAfter, and_assoc, exists_and_left, exists_eq_left, hf]

theorem hist_determined_by_log_iff [Nonempty T] (hD : ∀ o x y, Ev o x y → D.Φ x ∧ D.Φ y) :
    (∀ (a c : T) (x y z : V) (h : Hist D Ev a c x y) (h' : Hist D Ev a c x z), h.ops = h'.ops →
        ∀ n t v, h.VisitsAfter n t v ↔ h'.VisitsAfter n t v) ↔
      (∀ a c p q, a ≤ c → D.L.Adm a c p → D.L.Adm a c q → p a = q a → ∀ t, a ≤ t → t ≤ c → p t = q t) ∧
        ∀ o x y z, Ev o x y → Ev o x z → y = z := by
  have key := hist_determined_iff (f := fun _ => ()) hD
  constructor
  · intro H
    obtain ⟨h1, h2⟩ := key.1 fun a c x y z h h' hl _ => H a c x y z h h' hl
    exact ⟨fun a c p q hac hp hq h0 => h1 hac hp hq h0 fun _ _ _ => rfl, fun o x y z hy hz => h2 hy hz rfl⟩
  · rintro ⟨h1, h2⟩ a c x y z h h' hl
    refine key.2 ⟨fun a c p q hac hp hq h0 _ => h1 a c p q hac hp hq h0, fun o x y z hy hz _ => h2 o x y z hy hz⟩
      a c x y z h h' hl fun n t k => ?_
    obtain ⟨p, -, -, -, -, h4⟩ := h.exists_follows fun o x y ho => (hD o x y ho).1
    obtain ⟨q, -, -, -, -, h4'⟩ := h'.exists_follows fun o x y ho => (hD o x y ho).1
    simp [h4, h4', hl]

end Determined

section Followers
variable [LinearOrder T] {Z B X : Type*} {D : SegmentLaw T V} {Ev : O → V → V → Prop} {out : V → X} {Φ' : Z → Prop}
  {β : Z → B} {ref : Z → X} {a c : T} {x y : V × Z}

theorem exists_hist_of_follow (h : Hist (D.follow out Φ' β ref) (fun o => followStep (Ev o) out Φ' β ref) a c x y) :
    ∃ h' : Hist D Ev a c x.1 y.1, h'.ops = h.ops ∧
      ∀ n t v, h'.VisitsAfter n t v ↔ ∃ z, h.VisitsAfter n t (v, z) := by
  have hs : SegAnswers (D.follow out Φ' β ref).L.Adm (fun _ => True) D.L.Adm fun (w : V) v => id w = v.1 :=
    fun _ _ p _ hp _ _ e => ⟨fun t => (p t).1, hp.1.1, e.symm, fun _ _ _ => rfl⟩
  have hE (o : O) : StepAnswers (followStep (Ev o) out Φ' β ref) (fun _ => True) (Ev o)
      fun (w : V) v => id w = v.1 := by
    rintro _ y ho _ - rfl
    exact ⟨y.1, ho.1, trivial, rfl⟩
  obtain ⟨_, rfl, h', h1, h2⟩ := h.exists_same_readouts (fun _ _ => trivial)
    (fun w v _ e hv => (id_eq w).symm.trans e ▸ hv.1) hs (fun e _ => hE e.2) (w := x.1) trivial rfl
  exact ⟨h', Hist.ops_eq_of_readouts h1, fun n t v => by simpa using h2 n t v⟩

theorem follow_visits (h : Hist (D.follow out Φ' β ref) (fun o => followStep (Ev o) out Φ' β ref) a c x y) {t : T}
    {v : V × Z} (hv : h.Visits t v) : Φ' v.2 ∧ ref v.2 = out v.1 ∧ β v.2 = β x.2 := by
  induction h with
  | done _ _ hx =>
    obtain ⟨-, rfl⟩ := hv
    exact ⟨hx.2.1, hx.2.2, rfl⟩
  | seg p hab hp hx _ ih =>
    subst hx
    rcases hv with ⟨h1, h2, rfl⟩ | hv
    · exact ⟨hp.1.2.1 t h1 h2, hp.2 t h1 h2, hp.1.2.2 t h1 h2⟩
    · obtain ⟨h1, h2, h3⟩ := ih hv
      exact ⟨h1, h2, h3.trans (hp.1.2.2 _ hab le_rfl)⟩
  | evt o ho _ ih =>
    rcases hv with ⟨-, rfl⟩ | hv
    · exact ⟨ho.2.2.1.1, ho.2.2.1.2, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := ih hv
      exact ⟨h1, h2, h3.trans ho.2.1⟩

theorem follower_determined (hdet : ∀ z z', Φ' z → Φ' z' → β z = β z' → ref z = ref z' → z = z') {y' : V × Z}
    (hD : ∀ o x y, Ev o x y → D.Φ x)
    (h : Hist (D.follow out Φ' β ref) (fun o => followStep (Ev o) out Φ' β ref) a c x y)
    (h' : Hist (D.follow out Φ' β ref) (fun o => followStep (Ev o) out Φ' β ref) a c x y') (hl : h.ops = h'.ops)
    (H : ∀ n t v, (∃ z, h.VisitsAfter n t (v, z)) ↔ ∃ z, h'.VisitsAfter n t (v, z)) (n : ℕ) (t : T) (v : V × Z) :
    h.VisitsAfter n t v ↔ h'.VisitsAfter n t v := by
  refine h.visitsAfter_eq_of_readout (f := Prod.fst) (fun o x y ho => And.intro (hD o _ _ ho.1) ho.2.2.1) ?_ ?_ h' hl
    (fun n t k => ?_) n t v
  · intro a c p q hac hp hq h0 hf t h1 h2
    refine Prod.ext (hf t h1 h2) (hdet _ _ (hp.1.2.1 t h1 h2) (hq.1.2.1 t h1 h2) ?_ ?_)
    · exact (hp.1.2.2 t h1 h2).trans ((congrArg (fun x : V × Z => β x.2) h0).trans (hq.1.2.2 t h1 h2).symm)
    · exact (hp.2 t h1 h2).trans ((congrArg out (hf t h1 h2)).trans (hq.2 t h1 h2).symm)
  · intro o x y z hy hz hf
    exact Prod.ext hf (hdet _ _ hy.2.2.2.1 hz.2.2.2.1 (hy.2.1.trans hz.2.1.symm)
      (hy.2.2.2.2.trans ((congrArg out hf).trans hz.2.2.2.2.symm)))
  · simpa only [Prod.exists, exists_and_right, exists_eq_right] using H n t k

end Followers

end Cascade.Histories.Time
