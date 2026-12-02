import ASIDyn.Dynamics11.Math.Nest

/-!
# ASIDyn.Dynamics11.Math.History — one labelled history across the nesting; fitting on either side

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics11 construction.  Real time.  Generic.  No physics.

## Transfer of one segment–event–segment realization

`SESReal.map` transports the unpacked realization of Dynamics01 (`SESReal`) along a map of presents and a map of
keys that carry segments to segments and each operation's steps to steps of the SAME operation.  With the
reassociation in both directions:

* `Flat3.nested_ses`, `Flat3.flat_ses`, `Flat3.nested_ses_iff`: a nested realization IS a flat realization of the
  reassociated profiles and conversely — the same times `a ≤ b ≤ c`, the same operation (with its operand), the same
  readouts up to re-bracketing, and the event between the actual end of the first segment and the actual start of the
  second.

## Fitting

* `pfit_iff_opFitAt`, `Conn.pfit_sev_iff` (**the bridge**): for a step relation between formed presents, Dynamics01's
  part-level replay `PFit` and its dynamics-level replay `OpFitAt` are the same statement.  So replay of the inner
  pair's shared event at ANY key `κ` of the pair is exactly what the outer pair needs of its first part at `κ`.
* `Flat3.opFitAt_iff`, `Flat3.segFit_iff`: event replay and segment fitting hold for the flat account at the flat key
  iff they hold for the nest at the nested key.
* `Flat3.nested_segFit`, `Flat3.nested_opFitAt_of_parts`, `Flat3.opFitAt_of_parts`: both follow from the three parts'
  own fitting (`SegFit` of each dynamics, `PFit` of each participation), by two uses of Dynamics01's `Conn.segFit` and
  `Conn.opFitAt`.
* `Flat3.ses_replay`: under flat segment fitting and replay of the one operation at the flat key (which the
  part-level premises supply through `Flat3.segFit` and `Flat3.opFitAt_of_parts`), a witnessed flat history replays
  from every formed flat start with the same flat key.

Scope.  All fitting premises are hypotheses on the parts.  Nothing here shows they hold for a given part.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics

open ASIMath ASIMath.TimedInput

noncomputable section

/-! ## The bridge between part-level and dynamics-level replay -/

section Bridge

variable {V K O : Type}

/-- **`PFit` and `OpFitAt` agree** for a step relation whose steps relate formed presents. -/
theorem pfit_iff_opFitAt (D : Dyn ℝ V) (Ev : O → V → V → Prop) (π : V → K) (o : O)
    (hΦ : ∀ x y, Ev o x y → D.Φ x ∧ D.Φ y) : PFit D.Φ Ev π o ↔ OpFitAt D Ev π o := by
  constructor
  · intro h x y x' hE hx' hπ
    obtain ⟨y', hy', -, e⟩ := h x y x' hE (hΦ x y hE).1 (hΦ x y hE).2 hx' hπ
    exact ⟨y', hy', e⟩
  · intro h x y x' hA _ _ hx' hπ
    obtain ⟨y', hy', e⟩ := h x y x' hA hx' hπ
    exact ⟨y', hy', (hΦ x' y' hy').2, e⟩

end Bridge

/-- **The inner pair as a part.**  Replay of the pair's shared event of `o` at a key `κ` of the pair (`OpFitAt`) is
the part-level replay (`PFit`) that an enclosing pair asks of its first part at `κ`. -/
theorem Conn.pfit_sev_iff {V₁ V₂ K₁ K₂ O K : Type} (S : Conn V₁ V₂ K₁ K₂ O) (κ : V₁ × V₂ → K) (o : O) :
    PFit S.dyn.Φ S.SEv κ o ↔ OpFitAt S.dyn S.SEv κ o :=
  pfit_iff_opFitAt S.dyn S.SEv κ o (S.sev_formed o)

/-! ## Transport of one segment–event–segment realization -/

/-- **Transport along a map of presents `f` and a map of keys `g`** that commute with the keys, carry segments to
segments and carry each operation's steps to steps of the same operation.  Times, operation and event presents are
kept; profiles are composed with `g`. -/
theorem SESReal.map {V W K L O : Type} {D : Dyn ℝ V} {D' : Dyn ℝ W} {Ev : O → V → V → Prop}
    {Ev' : O → W → W → Prop} {π : V → K} {π' : W → L} (f : V → W) (g : K → L)
    (hπ : ∀ x, π' (f x) = g (π x))
    (hL : ∀ {a b : ℝ} {p : ℝ → V}, D.L.Adm a b p → D'.L.Adm a b (fun t => f (p t)))
    (hEv : ∀ (o : O) (x y : V), Ev o x y → Ev' o (f x) (f y))
    {a b c : ℝ} {q₁ q₂ : ℝ → K} {o : O} {x' : V} {p₁ p₂ : ℝ → V}
    (h : SESReal D Ev π a b c q₁ q₂ o x' p₁ p₂) :
    SESReal D' Ev' π' a b c (fun t => g (q₁ t)) (fun t => g (q₂ t)) o (f x') (fun t => f (p₁ t))
      (fun t => f (p₂ t)) where
  le₁ := h.le₁
  le₂ := h.le₂
  adm₁ := hL h.adm₁
  start := congrArg f h.start
  prof₁ := fun t h1 h2 => (hπ (p₁ t)).trans (congrArg g (h.prof₁ t h1 h2))
  ev := hEv o _ _ h.ev
  adm₂ := hL h.adm₂
  prof₂ := fun t h1 h2 => (hπ (p₂ t)).trans (congrArg g (h.prof₂ t h1 h2))

namespace Flat3

variable {V₁ V₂ V₃ K₁ K₂ K₃ O : Type} (T : Flat3 V₁ V₂ V₃ K₁ K₂ K₃ O)

/-- **A nested realization is a flat realization** of the reassociated profiles. -/
theorem nested_ses {a b c : ℝ} {q₁ q₂ : ℝ → (K₁ × K₂) × K₃} {o : O} {x' : (V₁ × V₂) × V₃}
    {p₁ p₂ : ℝ → (V₁ × V₂) × V₃}
    (h : SESReal T.nested.dyn T.nested.SEv T.nested.key a b c q₁ q₂ o x' p₁ p₂) :
    SESReal T.dyn T.SEv T.key a b c (fun t => assoc3 (q₁ t)) (fun t => assoc3 (q₂ t)) o (assoc3 x')
      (fun t => assoc3 (p₁ t)) (fun t => assoc3 (p₂ t)) :=
  SESReal.map assoc3 assoc3 (fun x => T.nested_key x) (fun hp => (T.nested_L_iff _).1 hp)
    (fun o x y h => (T.nested_sev_iff o x y).1 h) h

/-- **A flat realization is a nested realization** of the re-bracketed profiles. -/
theorem flat_ses {a b c : ℝ} {q₁ q₂ : ℝ → K₁ × K₂ × K₃} {o : O} {x' : V₁ × V₂ × V₃}
    {p₁ p₂ : ℝ → V₁ × V₂ × V₃} (h : SESReal T.dyn T.SEv T.key a b c q₁ q₂ o x' p₁ p₂) :
    SESReal T.nested.dyn T.nested.SEv T.nested.key a b c (fun t => unassoc3 (q₁ t))
      (fun t => unassoc3 (q₂ t)) o (unassoc3 x') (fun t => unassoc3 (p₁ t)) (fun t => unassoc3 (p₂ t)) :=
  SESReal.map unassoc3 unassoc3 (fun x => T.flat_key x) (fun hp => (T.flat_L_iff _).1 hp)
    (fun o x y h => (T.flat_sev_iff o x y).1 h) h

/-- **One labelled history, both directions.**  The same times, the same operation, the same event presents and
readouts up to re-bracketing. -/
theorem nested_ses_iff {a b c : ℝ} {q₁ q₂ : ℝ → (K₁ × K₂) × K₃} {o : O} {x' : (V₁ × V₂) × V₃}
    {p₁ p₂ : ℝ → (V₁ × V₂) × V₃} :
    SESReal T.nested.dyn T.nested.SEv T.nested.key a b c q₁ q₂ o x' p₁ p₂ ↔
      SESReal T.dyn T.SEv T.key a b c (fun t => assoc3 (q₁ t)) (fun t => assoc3 (q₂ t)) o (assoc3 x')
        (fun t => assoc3 (p₁ t)) (fun t => assoc3 (p₂ t)) := by
  constructor
  · exact T.nested_ses
  · intro h
    have h' := T.flat_ses h
    exact h'

/-! ### Fitting on either side -/

/-- **Event replay transfers**: the flat event of `o` replays at the flat key iff the nested event of `o` replays at
the nested key. -/
theorem opFitAt_iff (o : O) :
    OpFitAt T.dyn T.SEv T.key o ↔ OpFitAt T.nested.dyn T.nested.SEv T.nested.key o := by
  constructor
  · intro h x y x' hE hx' hπ
    have hπ' : T.key (assoc3 x') = T.key (assoc3 x) := congrArg assoc3 hπ
    obtain ⟨y', hy', e⟩ :=
      h (assoc3 x) (assoc3 y) (assoc3 x') ((T.nested_sev_iff o x y).1 hE) ((T.nested_Φ_iff x').1 hx') hπ'
    have hy'' : T.nested.SEv o x' (unassoc3 y') := (T.flat_sev_iff o (assoc3 x') y').1 hy'
    have e' : T.nested.key (unassoc3 y') = T.nested.key y := congrArg unassoc3 e
    exact ⟨unassoc3 y', hy'', e'⟩
  · intro h x y x' hE hx' hπ
    have hπ' : T.nested.key (unassoc3 x') = T.nested.key (unassoc3 x) := congrArg unassoc3 hπ
    have hx'' : T.nested.Φ (unassoc3 x') := (T.nested_Φ_iff (unassoc3 x')).2 hx'
    obtain ⟨y', hy', e⟩ :=
      h (unassoc3 x) (unassoc3 y) (unassoc3 x') ((T.flat_sev_iff o x y).1 hE) hx'' hπ'
    have hy'' : T.SEv o x' (assoc3 y') := (T.nested_sev_iff o (unassoc3 x') y').1 hy'
    have e' : T.key (assoc3 y') = T.key y := congrArg assoc3 e
    exact ⟨assoc3 y', hy'', e'⟩

/-- **Segment fitting transfers.** -/
theorem segFit_iff : SegFit T.dyn T.key ↔ SegFit T.nested.dyn T.nested.key := by
  constructor
  · intro h a c p hac hp x' hx' hπ
    have hπ' : T.key (assoc3 x') = T.key (assoc3 (p a)) := congrArg assoc3 hπ
    obtain ⟨p', hp', e, g⟩ := h hac ((T.nested_L_iff p).1 hp) (assoc3 x') ((T.nested_Φ_iff x').1 hx') hπ'
    refine ⟨fun t => unassoc3 (p' t), (T.flat_L_iff p').1 hp', ?_, fun t h1 h2 => ?_⟩
    · show unassoc3 (p' a) = x'
      rw [e]
      rfl
    · have e2 : T.key (p' t) = T.key (assoc3 (p t)) := g t h1 h2
      exact congrArg unassoc3 e2
  · intro h a c p hac hp x' hx' hπ
    have hπ' : T.nested.key (unassoc3 x') = T.nested.key (unassoc3 (p a)) := congrArg unassoc3 hπ
    have hx'' : T.nested.Φ (unassoc3 x') := (T.nested_Φ_iff (unassoc3 x')).2 hx'
    obtain ⟨p', hp', e, g⟩ := h hac ((T.flat_L_iff p).1 hp) (unassoc3 x') hx'' hπ'
    refine ⟨fun t => assoc3 (p' t), (T.nested_L_iff p').1 hp', ?_, fun t h1 h2 => ?_⟩
    · show assoc3 (p' a) = x'
      rw [e]
      rfl
    · have e2 : T.nested.key (p' t) = T.nested.key (unassoc3 (p t)) := g t h1 h2
      exact congrArg assoc3 e2

/-- Segment fitting of the nest from the three parts: Dynamics01's `Conn.segFit`, twice. -/
theorem nested_segFit (hs₁ : SegFit T.D₁ T.π₁) (hs₂ : SegFit T.D₂ T.π₂) (hs₃ : SegFit T.D₃ T.π₃) :
    SegFit T.nested.dyn T.nested.key :=
  Conn.segFit (S := T.nested) (Conn.segFit (S := T.inner) hs₁ hs₂) hs₃

/-- **Replay of the nested event from the three parts.**  The inner pair's event replays at its native key by
Dynamics01's `Conn.opFitAt`; the bridge turns that into the first part's `PFit` for the outer pair; `Conn.opFitAt`
again gives the nest. -/
theorem nested_opFitAt_of_parts {o : O} (h₁ : PFit T.D₁.Φ T.A₁ T.π₁ o) (h₂ : PFit T.D₂.Φ T.A₂ T.π₂ o)
    (h₃ : PFit T.D₃.Φ T.A₃ T.π₃ o) : OpFitAt T.nested.dyn T.nested.SEv T.nested.key o :=
  Conn.opFitAt (S := T.nested)
    ((T.inner.pfit_sev_iff T.inner.key o).2 (Conn.opFitAt (S := T.inner) h₁ h₂)) h₃

/-- Segment fitting of the flat account from the three parts. -/
theorem segFit (hs₁ : SegFit T.D₁ T.π₁) (hs₂ : SegFit T.D₂ T.π₂) (hs₃ : SegFit T.D₃ T.π₃) :
    SegFit T.dyn T.key :=
  T.segFit_iff.2 (T.nested_segFit hs₁ hs₂ hs₃)

/-- **Replay of the flat event from the three parts.** -/
theorem opFitAt_of_parts {o : O} (h₁ : PFit T.D₁.Φ T.A₁ T.π₁ o) (h₂ : PFit T.D₂.Φ T.A₂ T.π₂ o)
    (h₃ : PFit T.D₃.Φ T.A₃ T.π₃ o) : OpFitAt T.dyn T.SEv T.key o :=
  (T.opFitAt_iff o).2 (T.nested_opFitAt_of_parts h₁ h₂ h₃)

/-- **Replay of a witnessed flat history from a chosen formed flat start.**  Premises: flat segment fitting and
replay of the one operation at the flat key.  The profiles, the event time, the operation and the readouts are the
witnessed ones; the retained end is the witnessed one. -/
theorem ses_replay (hs : SegFit T.dyn T.key) {o : O} (he : OpFitAt T.dyn T.SEv T.key o) {a b c : ℝ}
    {q₁ q₂ : ℝ → K₁ × K₂ × K₃} {x x' : V₁ × V₂ × V₃} {p₁ p₂ : ℝ → V₁ × V₂ × V₃}
    (h : SESReal T.dyn T.SEv T.key a b c q₁ q₂ o x p₁ p₂) (hx' : T.Φ x') (hπ : T.key x' = T.key x) :
    ∃ p₁' p₂' : ℝ → V₁ × V₂ × V₃,
      SESReal T.dyn T.SEv T.key a b c q₁ q₂ o x' p₁' p₂' ∧ T.key (p₂' c) = T.key (p₂ c) := by
  have hstart : T.key x = q₁ a := by
    rw [← h.start]
    exact h.prof₁ a (le_refl a) h.le₁
  have hk : OpKRun T.dyn T.SEv T.key (sesWord a b c q₁ q₂ o) (q₁ a) (T.key (p₂ c)) := by
    have hk' := opRealizes_kRun (D := T.dyn) (Ev := T.SEv) (π := T.key) _ _ _ h.realizes
    rw [hstart] at hk'
    exact hk'
  exact ASIMath.Dynamics.ses_replay T.labels hs he hk x' hx' (hπ.trans hstart)

end Flat3

end

end ASIMath.Dynamics
