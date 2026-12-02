import BookIII.History.Places

/-!
# BookIII.History.Cuts — cutting a history at a time: where a segment must be split, and which middle

Order-only.  The three sketches S1, S2 of the first draft and its Proposition 13.4, over the historical `Hist`
and `Run`.

* **S1** `cut_middle_unique`: away from occurrence stamps the middle present of a cut at `t` is forced.
  `cut_middle_not_unique_at_stamp`: at a stamp it is not.
* **S2** `exists_cut_earliest`: at any time of the span there is a cut whose first part carries no occurrence
  stamped `t`.  `earliest_middle_unique`: that cut's middle is unique — it is the first place of the column at
  `t` (`earliest_middle_eq`).  So the earliest-side cut is canonical.
* **Where a cut must split a segment** `exact_cut_iff`: a history decomposes EXACTLY at `t`
  (`h₁.append h₂ = h`) iff `t` is in the span and not strictly inside one of its segments.  Strictly inside a
  segment every cut refines (`no_exact_cut_inside_segment`); the refined cut is the draft's `exists_cut`,
  which uses `mono`.
* **13.4** `run_iff_exists_mid`: a run over `[a, c]` is two runs meeting at one present at `b` (the source's
  `Run.cut` and `Run.seq`).  `no_cut_without_mono`: the cut direction fails for an admissibility that
  satisfies `ext` and `glue` but not `mono`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.History

open ASIMath ASIMath.Inquiry ASIMath.Dynamics

universe u v z

section Cuts
variable {T : Type u} {V : Type v} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop}

/-- The log of a concatenation. -/
theorem append_ops : ∀ {a b c : T} {x y z : V} (h₁ : Hist D Ev a b x y) (h₂ : Hist D Ev b c y z),
    (h₁.append h₂).ops = h₁.ops ++ h₂.ops
  | _, _, _, _, _, _, Hist.done _ _ _, _ => rfl
  | _, _, _, _, _, _, Hist.seg _ _ _ _ rest, h₂ => append_ops rest h₂
  | _, _, _, _, _, _, Hist.evt _ _ rest, h₂ => congrArg _ (append_ops rest h₂)

/-- The stop of a history is formed.  No premise on the typed steps: every history ends in `done`. -/
theorem stop_formed : ∀ {a c : T} {x y : V}, Hist D Ev a c x y → D.Φ y
  | _, _, _, _, Hist.done _ _ hx => hx
  | _, _, _, _, Hist.seg _ _ _ _ rest => stop_formed rest
  | _, _, _, _, Hist.evt _ _ rest => stop_formed rest

/-! ## S1: the middle of a cut away from a stamp -/

/-- **S1.  Away from occurrence stamps the middle of a cut is forced.**  If two decompositions at `t` each
visit only what `h` visits and no occurrence of `h` is stamped `t`, their middles are equal.  (Only the
inclusion "the concatenation visits ⊆ `h` visits" is used.) -/
theorem cut_middle_unique {a t c : T} {x y w w' : V} (h : Hist D Ev a c x y)
    (h₁ : Hist D Ev a t x w) (h₂ : Hist D Ev t c w y) (h₁' : Hist D Ev a t x w') (h₂' : Hist D Ev t c w' y)
    (hv : ∀ τ v, (h₁.append h₂).Visits τ v → h.Visits τ v)
    (hv' : ∀ τ v, (h₁'.append h₂').Visits τ v → h.Visits τ v)
    (hno : ¬ h.StepAt t) : w = w' :=
  Hist.visits_unique_of_no_step h hno
    (hv t w ((BookIII.History.visits_append_iff h₁ h₂ t w).2 (Or.inl (Hist.visits_stop h₁))))
    (hv' t w' ((BookIII.History.visits_append_iff h₁' h₂' t w').2 (Or.inl (Hist.visits_stop h₁'))))

/-- The first draft's statement of S1 (`S1_cut_middle_unique`), verbatim. -/
theorem S1_cut_middle_unique {a t c : T} {x y w w' : V} (h : Hist D Ev a c x y)
    (h₁ : Hist D Ev a t x w) (h₂ : Hist D Ev t c w y) (h₁' : Hist D Ev a t x w') (h₂' : Hist D Ev t c w' y)
    (hv : ∀ τ v, (h₁.append h₂).Visits τ v ↔ h.Visits τ v)
    (hv' : ∀ τ v, (h₁'.append h₂').Visits τ v ↔ h.Visits τ v)
    (hno : ∀ s, s ∈ h.stepList → s.time ≠ t) : w = w' :=
  cut_middle_unique h h₁ h₂ h₁' h₂' (fun τ v => (hv τ v).1) (fun τ v => (hv' τ v).1)
    fun ⟨s, hs, ht⟩ => hno s hs ht

/-! ## S2: the earliest-side cut -/

/-- **S2.  A cut before every occurrence stamped `t`.**  At any time of the span there are a middle `w` and
parts `h₁`, `h₂` whose concatenation visits exactly what `h` visits and has exactly its occurrences, and whose
first part carries no occurrence stamped `t`.  Premise: the present before a typed step is formed. -/
theorem exists_cut_earliest (hΦ : ∀ o x z, Ev o x z → D.Φ x) :
    ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T), a ≤ t → t ≤ c →
      ∃ (w : V) (h₁ : Hist D Ev a t x w) (h₂ : Hist D Ev t c w y),
        (∀ τ v, (h₁.append h₂).Visits τ v ↔ h.Visits τ v) ∧ (h₁.append h₂).stepList = h.stepList ∧
          ∀ s, s ∈ h₁.stepList → s.time ≠ t
  | _, _, _, _, Hist.done a x hx, t, h1, h2 => by
    have e : t = a := tle_antisymm h2 h1
    subst e
    exact ⟨x, Hist.done t x hx, Hist.done t x hx, fun _ _ => Iff.rfl, rfl, fun s hs => absurd hs List.not_mem_nil⟩
  | a, _, _, _, Hist.seg (b := b) p hab hp hx rest, t, h1, h2 => by
    rcases tle_total t b with htb | hbt
    · refine ⟨p t, Hist.seg p h1 (D.L.mono (tle_refl a) h1 htb hp) hx (Hist.done t (p t) (D.formed hp t h1 htb)),
        Hist.seg p htb (D.L.mono h1 htb (tle_refl b) hp) rfl rest, ?_, rfl, fun s hs => absurd hs List.not_mem_nil⟩
      intro τ v
      show ((a ≤ τ ∧ τ ≤ t ∧ v = p τ) ∨ ((t ≤ τ ∧ τ ≤ b ∧ v = p τ) ∨ rest.Visits τ v)) ↔
        ((a ≤ τ ∧ τ ≤ b ∧ v = p τ) ∨ rest.Visits τ v)
      constructor
      · rintro (⟨g1, g2, e⟩ | ⟨g1, g2, e⟩ | hv)
        · exact Or.inl ⟨g1, tle_trans g2 htb, e⟩
        · exact Or.inl ⟨tle_trans h1 g1, g2, e⟩
        · exact Or.inr hv
      · rintro (⟨g1, g2, e⟩ | hv)
        · rcases tle_total τ t with hτ | hτ
          · exact Or.inl ⟨g1, hτ, e⟩
          · exact Or.inr (Or.inl ⟨hτ, g2, e⟩)
        · exact Or.inr (Or.inr hv)
    · obtain ⟨w, r₁, r₂, hv, hs, hno⟩ := exists_cut_earliest hΦ rest t hbt h2
      refine ⟨w, Hist.seg p hab hp hx r₁, r₂, ?_, hs, hno⟩
      intro τ v
      show (_ ∨ (r₁.append r₂).Visits τ v) ↔ (_ ∨ rest.Visits τ v)
      rw [hv τ v]
  | a, _, x, _, Hist.evt (z := z) o hE rest, t, h1, h2 => by
    by_cases hta : t ≤ a
    · have e : t = a := tle_antisymm hta h1
      subst e
      exact ⟨x, Hist.done t x (hΦ o x z hE), Hist.evt o hE rest, fun _ _ => Iff.rfl, rfl,
        fun s hs => absurd hs List.not_mem_nil⟩
    · obtain ⟨w, r₁, r₂, hv, hs, hno⟩ := exists_cut_earliest hΦ rest t h1 h2
      refine ⟨w, Hist.evt o hE r₁, r₂, ?_, ?_, ?_⟩
      · intro τ v
        show (_ ∨ (r₁.append r₂).Visits τ v) ↔ (_ ∨ rest.Visits τ v)
        rw [hv τ v]
      · show (_ :: (r₁.append r₂).stepList) = (_ :: rest.stepList)
        rw [hs]
      · intro s hs'
        rcases List.mem_cons.1 hs' with e | hs''
        · rw [e]
          exact fun e' => hta (by rw [show a = t from e']; exact tle_refl t)
        · exact hno s hs''

variable [DecidableEq T]

/-- **The earliest-side middle is the first place of the column.**  If the first part of a cut at `t` carries no
occurrence stamped `t` and the cut has the occurrences of `h`, its middle is the present before the first
occurrence of `h` stamped `t`. -/
theorem earliest_middle_eq {a t c : T} {x y w : V} (h : Hist D Ev a c x y) (h₁ : Hist D Ev a t x w)
    (h₂ : Hist D Ev t c w y) (hs : (h₁.append h₂).stepList = h.stepList)
    (hno : ∀ s, s ∈ h₁.stepList → s.time ≠ t) {s : Step T O V} {l : List (Step T O V)}
    (e : occsAt h t = s :: l) : w = s.pre := by
  have e₁ : h₁.stepList.filter (fun s => decide (s.time = t)) = [] :=
    List.filter_eq_nil_iff.2 fun s hs' => by simpa using hno s hs'
  have e₂ : occsAt h₂ t = s :: l := by
    rw [← e, occsAt, occsAt, ← hs, BookIII.History.append_stepList, List.filter_append, e₁, List.nil_append]
  exact (column_head_of_start h₂ e₂).symm

/-- **The earliest-side cut is canonical**: any two cuts at `t` whose first parts carry no occurrence stamped
`t` have the same middle. -/
theorem earliest_middle_unique {a t c : T} {x y w w' : V} (h : Hist D Ev a c x y)
    (h₁ : Hist D Ev a t x w) (h₂ : Hist D Ev t c w y) (h₁' : Hist D Ev a t x w') (h₂' : Hist D Ev t c w' y)
    (hv : ∀ τ v, (h₁.append h₂).Visits τ v → h.Visits τ v) (hs : (h₁.append h₂).stepList = h.stepList)
    (hno : ∀ s, s ∈ h₁.stepList → s.time ≠ t)
    (hv' : ∀ τ v, (h₁'.append h₂').Visits τ v → h.Visits τ v) (hs' : (h₁'.append h₂').stepList = h.stepList)
    (hno' : ∀ s, s ∈ h₁'.stepList → s.time ≠ t) : w = w' := by
  by_cases hst : h.StepAt t
  · have hne := (occsAt_ne_nil_iff h t).2 hst
    obtain ⟨s, l, e⟩ := List.exists_cons_of_ne_nil hne
    rw [earliest_middle_eq h h₁ h₂ hs hno e, earliest_middle_eq h h₁' h₂' hs' hno' e]
  · exact cut_middle_unique h h₁ h₂ h₁' h₂' hv hv' hst

/-! ## Where a cut must split a segment -/

omit [DecidableEq T] in
/-- Strictly inside the first segment no exact decomposition exists: every cut there refines the segment. -/
theorem no_exact_cut_inside_segment {a b c t : T} {x y : V} {p : T → V} (hab : a ≤ b) (hp : D.L.Adm a b p)
    (hx : p a = x) (rest : Hist D Ev b c (p b) y) (hat : ¬ t ≤ a) (htb : ¬ b ≤ t) :
    ¬ ∃ (w : V) (h₁ : Hist D Ev a t x w) (h₂ : Hist D Ev t c w y), h₁.append h₂ = Hist.seg p hab hp hx rest := by
  rintro ⟨w, h₁, h₂, e⟩
  cases h₁ with
  | done => exact hat (tle_refl _)
  | seg p' hab' hp' hx' rest' =>
    simp only [Hist.append] at e
    injection e with _ hb
    exact htb (hb ▸ Hist.le rest')
  | evt o hE rest' =>
    simp only [Hist.append] at e
    cases e

/-- `t` lies strictly inside one of the segments of the history. -/
def InsideSegment : {a c : T} → {x y : V} → Hist D Ev a c x y → T → Prop
  | _, _, _, _, Hist.done _ _ _, _ => False
  | a, _, _, _, Hist.seg (b := b) _ _ _ _ rest, t => (¬ t ≤ a ∧ ¬ b ≤ t) ∨ InsideSegment rest t
  | _, _, _, _, Hist.evt _ _ rest, t => InsideSegment rest t

omit [DecidableEq T] in
theorem insideSegment_not_le_start : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T},
    InsideSegment h t → ¬ t ≤ a
  | _, _, _, _, Hist.done _ _ _, _, hi => hi.elim
  | _, _, _, _, Hist.seg _ hab _ _ rest, _, hi => by
    rcases hi with ⟨h1, -⟩ | hi
    · exact h1
    · exact fun hta => insideSegment_not_le_start rest hi (tle_trans hta hab)
  | _, _, _, _, Hist.evt _ _ rest, _, hi => insideSegment_not_le_start rest hi

omit [DecidableEq T] in
/-- **Exactly where a cut must split.**  A history decomposes exactly at `t` — two histories meeting at one
present whose concatenation IS the history — iff `t` is in its span and not strictly inside one of its
segments.  Inside a segment the only cuts are refinements (`BookIII.History.exists_cut`), which is where the
interval law's `mono` is used. -/
theorem exact_cut_iff : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T),
    (∃ (w : V) (h₁ : Hist D Ev a t x w) (h₂ : Hist D Ev t c w y), h₁.append h₂ = h) ↔
      (a ≤ t ∧ t ≤ c ∧ ¬ InsideSegment h t)
  | _, _, _, _, Hist.done a x hx, t => by
    constructor
    · rintro ⟨w, h₁, h₂, -⟩
      exact ⟨Hist.le h₁, Hist.le h₂, fun hi => hi⟩
    · rintro ⟨h1, h2, -⟩
      have e : t = a := tle_antisymm h2 h1
      subst e
      exact ⟨x, Hist.done t x hx, Hist.done t x hx, rfl⟩
  | a, c, x, y, Hist.seg (b := b) p hab hp hx rest, t => by
    constructor
    · rintro ⟨w, h₁, h₂, e⟩
      refine ⟨Hist.le h₁, Hist.le h₂, ?_⟩
      rintro (⟨hat, htb⟩ | hi)
      · exact no_exact_cut_inside_segment hab hp hx rest hat htb ⟨w, h₁, h₂, e⟩
      · cases h₁ with
        | done => exact insideSegment_not_le_start rest hi hab
        | seg p' hab' hp' hx' rest' =>
          simp only [Hist.append] at e
          injection e with _ hb _ _ _ hp'' hrest
          subst hb
          subst hp''
          exact ((exact_cut_iff rest t).1 ⟨w, rest', h₂, eq_of_heq hrest⟩).2.2 hi
        | evt o hE rest' =>
          simp only [Hist.append] at e
          cases e
    · rintro ⟨h1, h2, hni⟩
      by_cases hta : t ≤ a
      · have e : t = a := tle_antisymm hta h1
        subst e
        have hfx : D.Φ x := hx ▸ D.formed hp t (tle_refl t) hab
        exact ⟨x, Hist.done t x hfx, Hist.seg p hab hp hx rest, rfl⟩
      · have hbt : b ≤ t := Classical.byContradiction fun hbt => hni (Or.inl ⟨hta, hbt⟩)
        obtain ⟨w, r₁, r₂, e⟩ := (exact_cut_iff rest t).2 ⟨hbt, h2, fun hi => hni (Or.inr hi)⟩
        exact ⟨w, Hist.seg p hab hp hx r₁, r₂, congrArg (Hist.seg p hab hp hx) e⟩
  | a, c, x, y, Hist.evt (z := z) o hE rest, t => by
    constructor
    · rintro ⟨w, h₁, h₂, e⟩
      refine ⟨Hist.le h₁, Hist.le h₂, fun hi => ?_⟩
      cases h₁ with
      | done => exact insideSegment_not_le_start rest hi (tle_refl _)
      | seg p' hab' hp' hx' rest' =>
        simp only [Hist.append] at e
        cases e
      | evt o' hE' rest' =>
        simp only [Hist.append] at e
        injection e with _ _ _ hz _ ho hrest
        subst hz
        exact ((exact_cut_iff rest t).1 ⟨w, rest', h₂, eq_of_heq hrest⟩).2.2 hi
    · rintro ⟨h1, h2, hni⟩
      obtain ⟨w, r₁, r₂, e⟩ := (exact_cut_iff rest t).2 ⟨h1, h2, hni⟩
      exact ⟨w, Hist.evt o hE r₁, r₂, congrArg (Hist.evt o hE) e⟩

end Cuts

/-! ## 13.4: runs -/

section Runs
variable {T : Type u} {V : Type v} [LE T] [Std.IsLinearOrder T]

/-- **Draft 13.4.**  For `a ≤ b ≤ c`, a run over `[a, c]` is two runs meeting at ONE present at `b`.  The
forward direction is the source's `Run.cut` (it uses `mono`, the unit segment and formed events); the
converse is the constructor. -/
theorem run_iff_exists_mid {D : Dyn T V} {a b c : T} {x z : V} (hab : a ≤ b) (hbc : b ≤ c) :
    Run D a c x z ↔ ∃ y, Run D a b x y ∧ Run D b c y z :=
  ⟨fun r => r.cut b hab hbc, fun ⟨_, r₁, r₂⟩ => Run.seq r₁ r₂⟩

/-- Runs over a bare admissibility predicate, with the constructors of the source's `Run`. -/
inductive RunOf (Adm : T → T → (T → V) → Prop) (E : V → V → Prop) : T → T → V → V → Prop
  | seg {a b : T} {p : T → V} : a ≤ b → Adm a b p → RunOf Adm E a b (p a) (p b)
  | ev {a : T} {x y : V} : E x y → RunOf Adm E a a x y
  | seq {a b c : T} {x y z : V} : RunOf Adm E a b x y → RunOf Adm E b c y z → RunOf Adm E a c x z

omit [Std.IsLinearOrder T] in
theorem runOf_iff_run (D : Dyn T V) {a c : T} {x z : V} : RunOf D.L.Adm D.E a c x z ↔ Run D a c x z := by
  constructor
  · intro r
    induction r with
    | seg hab h => exact Run.seg hab h
    | ev h => exact Run.ev h
    | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂
  · intro r
    induction r with
    | seg hab h => exact RunOf.seg hab h
    | ev h => exact RunOf.ev h
    | seq _ _ ih₁ ih₂ => exact RunOf.seq ih₁ ih₂

end Runs

/-- An admissibility on `ℕ`-time that admits the whole interval `[0, 2]` and single instants, and nothing
between. -/
def wholeOrPoint (a b : Nat) (_ : Nat → Unit) : Prop := (a = 0 ∧ b = 2) ∨ a = b

/-- It depends only on the interval (`ext`) and glues at a shared endpoint (`glue`) ... -/
theorem wholeOrPoint_ext_glue :
    (∀ {a b : Nat} {p q : Nat → Unit}, (∀ t, a ≤ t → t ≤ b → p t = q t) → wholeOrPoint a b p → wholeOrPoint a b q) ∧
      (∀ {a b c : Nat} {p : Nat → Unit}, a ≤ b → b ≤ c → wholeOrPoint a b p → wholeOrPoint b c p →
        wholeOrPoint a c p) := by
  refine ⟨fun _ h => h, fun _ _ h₁ h₂ => ?_⟩
  unfold wholeOrPoint at *
  omega

/-- ... but does not restrict to subintervals (`mono` fails). -/
theorem wholeOrPoint_not_mono : wholeOrPoint 0 2 (fun _ => ()) ∧ ¬ wholeOrPoint 0 1 (fun _ => ()) := by
  unfold wholeOrPoint
  omega

/-- **Without `mono` a run cannot be cut.**  For `wholeOrPoint` there is a run over `[0, 2]` and no pair of
runs over `[0, 1]` and `[1, 2]` at all.  So the cut direction of 13.4 is a consequence of the interval law's
restriction to subintervals, not of composition. -/
theorem no_cut_without_mono :
    RunOf wholeOrPoint (fun _ _ : Unit => False) 0 2 () () ∧
      ¬ ∃ y, RunOf wholeOrPoint (fun _ _ : Unit => False) 0 1 () y ∧
        RunOf wholeOrPoint (fun _ _ : Unit => False) 1 2 y () := by
  have key : ∀ {a c : Nat} {x z : Unit}, RunOf wholeOrPoint (fun _ _ : Unit => False) a c x z →
      (a = 0 ∧ c = 2) ∨ a = c := by
    intro a c x z r
    induction r with
    | seg _ h => exact h
    | ev h => exact h.elim
    | seq _ _ ih₁ ih₂ => omega
  refine ⟨RunOf.seg (p := fun _ => ()) (by omega) (Or.inl ⟨rfl, rfl⟩), ?_⟩
  rintro ⟨y, r₁, -⟩
  have := key r₁
  omega

/-! ## At a stamp the middle is not forced -/

namespace Furnace

open ASIInterp.Dynamics.Furnace ASIInterp.Dynamics14.Furnace ASIInterp.Dynamics16.Furnace

/-- **At a stamp the middle of a cut is not unique.**  The release-then-fire history decomposes exactly at
clock `4` through `s0` (before the release) and through `sQ` (after it). -/
theorem cut_middle_not_unique_at_stamp :
    (∃ (h₁ : Hist fur Ev 0 4 s0 s0) (h₂ : Hist fur Ev 4 15 s0 sR), h₁.append h₂ = relThenFireHist) ∧
      (∃ (h₁ : Hist fur Ev 0 4 s0 sQ) (h₂ : Hist fur Ev 4 15 sQ sR), h₁.append h₂ = relThenFireHist) ∧
      s0 ≠ sQ := by
  refine ⟨?_, ?_, by decide⟩
  · obtain ⟨h₁, h₂, e, -, -⟩ := BookIII.History.exists_cut_before (D := fur) (Ev := Ev)
      (fun o x z h => h.1) relThenFireHist 0 (s := ⟨4, Op.callOff, s0, sQ⟩) rfl
    exact ⟨h₁, h₂, e⟩
  · obtain ⟨h₁, h₂, e, -, -⟩ := BookIII.History.exists_cut_after (D := fur) (Ev := Ev)
      (fun o x z h => (ev_formed h).2) relThenFireHist 0 (s := ⟨4, Op.callOff, s0, sQ⟩) rfl
    exact ⟨h₁, h₂, e⟩

end Furnace

end Cascade.History
