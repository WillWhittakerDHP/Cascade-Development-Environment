import ASIDyn.Dynamics15.Math.Transport
import ASIDyn.Dynamics11.Math.History

/-!
# ASIDyn.Dynamics15.Math.Regroup — an actual history of a nested whole IS an actual history of the flat whole

STATUS: Private candidate of the isolated ASI extension (Dynamics15; not accepted, not promoted; Cascade unchanged).
Real time.  Generic over the Dynamics11 three-part account `Flat3`.  No physics.

## The two maps and the correspondence

Dynamics11 proves, at the actual presents and through the reassociation `assoc3`, that the nested pair
`T.nested` and the flat account `T` agree on formation (`Flat3.nested_Φ_iff`), segments (`nested_L_iff`) and the
typed event of each operation (`nested_sev_iff`), with inverse forms `flat_L_iff`, `flat_sev_iff`.  Those are
exactly the three laws of a `HistMap` (`Transport`), in both directions:

* `Flat3.toFlatMap : HistMap T.nested.dyn T.nested.SEv T.dyn T.SEv` with `f = assoc3`;
* `Flat3.toNestedMap : HistMap T.dyn T.SEv T.nested.dyn T.nested.SEv` with `f = unassoc3`.

`toNested_toFlat`, `toFlat_toNested`: the two rebuilt histories are inverse, as DATA (the same segment profiles up
to re-bracketing, the same operations at the same positions, the same junction presents).  `Flat3.caseEquiv` is the
resulting equivalence of history cases over every span.  So the correspondence is one actual witness to one actual
witness; it is not a reconstruction from readings and never compares two independently obtained histories.

## What is recovered (`toFlat_*`)

* visits at every time, the typed steps with their actual junction presents, the occurrence list (so the typed
  occurrence order, including equal-time occurrences and their shared intermediate), the six windows;
* the key reassociation `T.key (assoc3 x) = assoc3 (T.nested.key x)` (Dynamics11 `nested_key`), and with it the
  retained word (`toFlat_word`) and what the retained record shows through every window (`toFlat_sees`);
* channel reassociation: a channel family on the flat carrier, read on the nested carrier through `assoc3`
  (`Channels.along`), gives the same readings on every window (`toFlat_reading`).

## The one-event history

`sesHist` turns a Dynamics01 segment–event–segment realization (`SESReal`, a proposition about SUPPLIED profiles
with chosen realizing ones) into the actual Dynamics13 history through the realizing profiles: first segment, the
event between its actual end and the second segment's actual start, second segment.  It tracks the supplied word
(`sesHist_tracks`).  `toFlat_sesHist`: the inherited `Flat3.nested_ses` (the realization counterpart of the regroup)
and the history map commute — mapping the history of a nested realization gives the history of its flat
realization, on the nose.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Inquiry

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.Readings ASIMath.TimedInput

/-! ## The actual history of a segment–event–segment realization (generic time) -/

section SES

universe u v w z
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop} {π : V → K}

/-- **The actual history of a realization**: the realizing first segment, the event between the actual end of the
first segment and the actual start of the second, the realizing second segment. -/
def sesHist {a b c : T} {q₁ q₂ : T → K} {o : O} {x' : V} {p₁ p₂ : T → V}
    (h : SESReal D Ev π a b c q₁ q₂ o x' p₁ p₂) : Hist D Ev a c x' (p₂ c) :=
  Hist.seg p₁ h.le₁ h.adm₁ h.start
    (Hist.evt o h.ev (Hist.seg p₂ h.le₂ h.adm₂ rfl (Hist.done c (p₂ c) (D.formed h.adm₂ c h.le₂ (tle_refl c)))))

variable {a b c : T} {q₁ q₂ : T → K} {o : O} {x' : V} {p₁ p₂ : T → V}

theorem sesHist_ops (h : SESReal D Ev π a b c q₁ q₂ o x' p₁ p₂) : (sesHist h).ops = [(b, o)] := rfl

/-- The one occurrence, with its actual junction presents. -/
theorem sesHist_stepList (h : SESReal D Ev π a b c q₁ q₂ o x' p₁ p₂) :
    (sesHist h).stepList = [⟨b, o, p₁ b, p₂ b⟩] := rfl

/-- **The actual history tracks the supplied word** (Dynamics14 `Tracks`): same event piece with the supplied
readouts, same number of pieces, same readings at every time. -/
theorem sesHist_tracks (h : SESReal D Ev π a b c q₁ q₂ o x' p₁ p₂) :
    Tracks π (sesWord a b c q₁ q₂ o) (sesHist h) := by
  have hr := h.readouts
  have ht : Tracks π [OpPiece.seg b c q₂]
      (Hist.seg p₂ h.le₂ h.adm₂ rfl (Hist.done (Ev := Ev) c (p₂ c) (D.formed h.adm₂ c h.le₂ (tle_refl c)))) :=
    Tracks.seg h.le₂ h.adm₂ rfl h.prof₂ (tracks_nil c (p₂ c) _)
  have he := Tracks.evt (o := o) h.ev ht
  rw [hr.1, hr.2] at he
  exact Tracks.seg h.le₁ h.adm₁ h.start h.prof₁ he

end SES

/-! ## Channels read along a map of carriers -/

section Along
universe s v v' x
variable {S : Type s} {V : Type v} {W : Type v'}

/-- **A channel family read along a map**: the same subjects and value types, each present read through `f`. -/
def Channels.along (C : Channels.{v', s, x} S W) (f : V → W) : Channels.{v, s, x} S V := ⟨C.Val, fun s v => C.read s (f v)⟩

end Along

end ASIMath.Inquiry

namespace ASIMath.Dynamics.Flat3

open ASIMath ASIMath.Inquiry ASIMath.Dynamics.Readings ASIMath.TimedInput

variable {V₁ V₂ V₃ K₁ K₂ K₃ O : Type} (T : Flat3 V₁ V₂ V₃ K₁ K₂ K₃ O)

/-! ## The two history maps -/

/-- **Nested to flat**, through `assoc3`: the three laws are Dynamics11's `nested_Φ_iff`, `nested_L_iff`,
`nested_sev_iff`. -/
def toFlatMap : HistMap T.nested.dyn T.nested.SEv T.dyn T.SEv where
  f := assoc3
  formed := fun x hx => (T.nested_Φ_iff x).1 hx
  seg := fun _ hp => (T.nested_L_iff _).1 hp
  step := fun o x y h => (T.nested_sev_iff o x y).1 h

/-- **Flat to nested**, through `unassoc3`: Dynamics11's inverse forms. -/
def toNestedMap : HistMap T.dyn T.SEv T.nested.dyn T.nested.SEv where
  f := unassoc3
  formed := fun x hx => (T.nested_Φ_iff (unassoc3 x)).2 hx
  seg := fun _ hp => (T.flat_L_iff _).1 hp
  step := fun o x y h => (T.flat_sev_iff o x y).1 h

/-- **Round trip from the nested side**: the same actual history, as data. -/
theorem toNested_toFlat : ∀ {a c : ℝ} {x y : (V₁ × V₂) × V₃} (h : Hist T.nested.dyn T.nested.SEv a c x y),
    T.toNestedMap.hist (T.toFlatMap.hist h) = h
  | _, _, _, _, Hist.done _ _ _ => rfl
  | _, _, _, _, Hist.seg _ _ _ _ rest => by
    have ih := toNested_toFlat rest
    simp only [HistMap.hist] at ih ⊢
    rw [ih]
    rfl
  | _, _, _, _, Hist.evt _ _ rest => by
    have ih := toNested_toFlat rest
    simp only [HistMap.hist] at ih ⊢
    rw [ih]
    rfl

/-- **Round trip from the flat side.** -/
theorem toFlat_toNested : ∀ {a c : ℝ} {x y : V₁ × V₂ × V₃} (h : Hist T.dyn T.SEv a c x y),
    T.toFlatMap.hist (T.toNestedMap.hist h) = h
  | _, _, _, _, Hist.done _ _ _ => rfl
  | _, _, _, _, Hist.seg _ _ _ _ rest => by
    have ih := toFlat_toNested rest
    simp only [HistMap.hist] at ih ⊢
    rw [ih]
    rfl
  | _, _, _, _, Hist.evt _ _ rest => by
    have ih := toFlat_toNested rest
    simp only [HistMap.hist] at ih ⊢
    rw [ih]
    rfl

/-- **The two-way correspondence of actual histories**, over every span. -/
def caseEquiv (a c : ℝ) : HistCase T.nested.dyn T.nested.SEv a c ≃ HistCase T.dyn T.SEv a c where
  toFun := T.toFlatMap.case
  invFun := T.toNestedMap.case
  left_inv := fun h => by
    obtain ⟨x, y, h⟩ := h
    show (⟨unassoc3 (assoc3 x), unassoc3 (assoc3 y), T.toNestedMap.hist (T.toFlatMap.hist h)⟩ :
      HistCase T.nested.dyn T.nested.SEv a c) = ⟨x, y, h⟩
    congr 1
    exact T.toNested_toFlat h
  right_inv := fun h => by
    obtain ⟨x, y, h⟩ := h
    show (⟨assoc3 (unassoc3 x), assoc3 (unassoc3 y), T.toFlatMap.hist (T.toNestedMap.hist h)⟩ :
      HistCase T.dyn T.SEv a c) = ⟨x, y, h⟩
    congr 1
    exact T.toFlat_toNested h

/-! ## What the flat image recovers -/

variable {a c : ℝ} {x y : (V₁ × V₂) × V₃}

theorem toFlat_ops (h : Hist T.nested.dyn T.nested.SEv a c x y) : (T.toFlatMap.hist h).ops = h.ops :=
  T.toFlatMap.ops_hist h

/-- **Visits.** -/
theorem toFlat_visits (h : Hist T.nested.dyn T.nested.SEv a c x y) (t : ℝ) (v : V₁ × V₂ × V₃) :
    (T.toFlatMap.hist h).Visits t v ↔ h.Visits t (unassoc3 v) := by
  rw [T.toFlatMap.visits_hist h t v]
  exact ⟨fun ⟨u, hu, e⟩ => by rw [← e]; exact hu, fun hv => ⟨unassoc3 v, hv, rfl⟩⟩

/-- **The occurrence list**, position by position: typed occurrence order and the actual junction presents. -/
theorem toFlat_stepList (h : Hist T.nested.dyn T.nested.SEv a c x y) :
    (T.toFlatMap.hist h).stepList = h.stepList.map (Step.map assoc3) :=
  T.toFlatMap.stepList_hist h

/-- **Typed steps with their actual junction presents.** -/
theorem toFlat_steps (h : Hist T.nested.dyn T.nested.SEv a c x y) (t : ℝ) (o : O) (u w : V₁ × V₂ × V₃) :
    (T.toFlatMap.hist h).Steps t o u w ↔ h.Steps t o (unassoc3 u) (unassoc3 w) := by
  rw [T.toFlatMap.steps_hist h]
  constructor
  · rintro ⟨u', w', hs, rfl, rfl⟩
    exact hs
  · intro hs
    exact ⟨unassoc3 u, unassoc3 w, hs, rfl, rfl⟩

/-- **Every window.** -/
theorem toFlat_eligible (h : Hist T.nested.dyn T.nested.SEv a c x y) (win : Window ℝ) (v : V₁ × V₂ × V₃) :
    (T.toFlatMap.hist h).Eligible win v ↔ h.Eligible win (unassoc3 v) := by
  rw [T.toFlatMap.eligible_hist h win v]
  exact ⟨fun ⟨u, hu, e⟩ => by rw [← e]; exact hu, fun hv => ⟨unassoc3 v, hv, rfl⟩⟩

/-- **The key reassociation**, and the retained word it gives. -/
theorem toFlat_key (u : (V₁ × V₂) × V₃) : T.key (T.toFlatMap.f u) = assoc3 (T.nested.key u) :=
  T.nested_key u

theorem toFlat_word (h : Hist T.nested.dyn T.nested.SEv a c x y) :
    (T.toFlatMap.hist h).word T.key = retain assoc3 (h.word T.nested.key) :=
  T.toFlatMap.word_hist T.nested.key T.key assoc3 T.nested_key h

/-- **What the records show, every window**: the flat record shows `k` iff the nested record shows its
re-bracketing. -/
theorem toFlat_sees (h : Hist T.nested.dyn T.nested.SEv a c x y) (win : Window ℝ) (k : K₁ × K₂ × K₃) :
    ((T.toFlatMap.hist h).retained T.key).Sees win k ↔ (h.retained T.nested.key).Sees win (unassoc3 k) := by
  rw [T.toFlatMap.sees_hist T.nested.key T.key assoc3 T.nested_key h win k]
  exact ⟨fun ⟨k', hk', e⟩ => by rw [← e]; exact hk', fun hk => ⟨unassoc3 k, hk, rfl⟩⟩

/-- **Channel reassociation**: a channel family on the flat carrier gives, on every window, the same readings of
the flat image as the family read along `assoc3` gives of the nested history. -/
theorem toFlat_reading {S : Type} (C : Channels.{0, 0, 0} S (V₁ × V₂ × V₃)) (h : HistCase T.nested.dyn T.nested.SEv a c)
    (q : Selector S ℝ) (val : C.Val q.subject) :
    (T.toFlatMap.case h).Reading C q val ↔ h.Reading (C.along assoc3) q val := by
  have e := T.toFlatMap.reading_case (C.along assoc3) C q.subject q.subject id (fun _ => rfl) h q.window val
  exact e.trans ⟨fun ⟨_, hr, hv⟩ => hv ▸ hr, fun hr => ⟨val, hr, rfl⟩⟩

/-! ## The one-event history -/

/-- **The regroup map and the inherited realization counterpart commute**: the flat image of the actual history
of a nested realization is the actual history of the flat realization given by Dynamics11's `nested_ses`. -/
theorem toFlat_sesHist {a b c : ℝ} {q₁ q₂ : ℝ → (K₁ × K₂) × K₃} {o : O} {x' : (V₁ × V₂) × V₃}
    {p₁ p₂ : ℝ → (V₁ × V₂) × V₃} (h : SESReal T.nested.dyn T.nested.SEv T.nested.key a b c q₁ q₂ o x' p₁ p₂) :
    T.toFlatMap.hist (sesHist h) = sesHist (T.nested_ses h) := rfl

/-- The same in the other direction. -/
theorem toNested_sesHist {a b c : ℝ} {q₁ q₂ : ℝ → K₁ × K₂ × K₃} {o : O} {x' : V₁ × V₂ × V₃}
    {p₁ p₂ : ℝ → V₁ × V₂ × V₃} (h : SESReal T.dyn T.SEv T.key a b c q₁ q₂ o x' p₁ p₂) :
    T.toNestedMap.hist (sesHist h) = sesHist (T.flat_ses h) := rfl

/-- **The one-event history, read**: the flat image tracks the reassociated supplied word, has the one occurrence
at the same time with the re-bracketed actual junction presents. -/
theorem toFlat_sesHist_facts {a b c : ℝ} {q₁ q₂ : ℝ → (K₁ × K₂) × K₃} {o : O} {x' : (V₁ × V₂) × V₃}
    {p₁ p₂ : ℝ → (V₁ × V₂) × V₃} (h : SESReal T.nested.dyn T.nested.SEv T.nested.key a b c q₁ q₂ o x' p₁ p₂) :
    Tracks T.key (sesWord a b c (fun t => assoc3 (q₁ t)) (fun t => assoc3 (q₂ t)) o)
        (T.toFlatMap.hist (sesHist h)) ∧
      (T.toFlatMap.hist (sesHist h)).stepList = [⟨b, o, assoc3 (p₁ b), assoc3 (p₂ b)⟩] := by
  rw [T.toFlat_sesHist h]
  exact ⟨sesHist_tracks (T.nested_ses h), rfl⟩

end ASIMath.Dynamics.Flat3
