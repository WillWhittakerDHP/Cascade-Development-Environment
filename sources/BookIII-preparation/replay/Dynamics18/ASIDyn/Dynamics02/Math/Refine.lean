import ASIDyn.Dynamics02.Math.Word

/-!
# ASIDyn.Dynamics02.Math.Refine — subdivision of a word: restriction, rejoining, fitting

Module path `ASIDyn.Dynamics02.Math.Refine` (Governor layout clarification for Dynamics02, so that the private leaves lie
outside the accepted library's `ASIMath.+` glob).  Declarations stay in the namespace `ASIMath.Dynamics.TimeSubdivision`.

STATUS: Private candidate of the isolated ASI extension (Dynamics02; not accepted, not promoted; Cascade
unchanged).  Real time; generic over `D : Dyn ℝ V` and `π : V → K`.  No physics, no events.

## The relation

`Refines a w' w`: read from the same start `a`, the word `w'` subdivides `w`.  Every cell of `w'` lies in
one cell of `w` and its profile agrees with that cell's profile on the closed refined cell
(`refines_cell_within`); every cut of `w` is a cut of `w'` (`refines_cuts_sub`); the two words end at the
same time (`refines_endT`).  The relation fixes which original piece each refined piece maps back to.

## Three different theorems (they must not be confused)

1. **Restricting an existing realization** — `carries_restrict`, `wreal_restrict`, `restrict_present`.  The
   SAME behaviour that carries `w` carries `w'`.  Nothing is chosen: `restrict_present` states that at every
   time of every original cell — an inserted cut or a pre-existing end — the present is the value of that
   cell's supplied witness.  Uses `ILaw.mono` only.
2. **Rejoining ONE coherent refined realization** — `carries_rejoin`, `wreal_rejoin`.  A realization of
   `w'` whose consecutive witnesses share their full cut presents (that is what `WReal` and `Realizes`
   say) glues into a realization of `w` with the same start and end, agreeing with every refined witness
   on its cell, and keeping every profile of `w` on its whole original interval.  Uses `ILaw.glue`.
   `carries_refines_iff` and `realizes_refines_iff` state both directions: the same endpoint pairs are
   possible for a word and for each of its subdivisions.  `wreal_rejoin_original`: the refined witnesses
   may be ANY functions agreeing cell by cell with the restricted behaviour; their glue still agrees with
   every original witness on its original interval.
3. **Fitting from a different start** — `segword_lift`, `refit_both`, `krun_rejoin`.  Under the hypothesis
   `SegFit D π`, a formed present with the same retained start value has SOME realization of both
   presentations with the same retained profiles.  It is a new witness: its hidden data and its end present
   may differ from the original's.  `KRun` alone gives a witness per piece at the retained level and no
   shared present at a cut; `krun_restrict` needs no fitting, `krun_rejoin` is proved under `SegFit`, and
   `Adverse.modeDyn_not_segFit` exhibits a dynamics where the retained run of a subdivision exists and that
   of the original word does not, so the hypothesis cannot simply be dropped.

Separately obtained neighbouring pieces whose full presents differ at the cut are covered by none of 1–2;
`ASIDyn.Dynamics02.Math.Adverse` gives the checked obstruction.

## Junction interface

`junction_recut`: for two realized blocks and a fixed relation `J` on their actual adjacent end and start
presents, recutting either block keeps the same four endpoint presents, so the same junction witness stays
available, at the same time (`refines_endT`).  `junction_run` specializes `J` to the event relation.
Event semantics, event fitting and moving an event time are outside this file.

Reused: `ILaw.mono`, `ILaw.glue`, `Agree`, `SegFit`, `KRun`, `Realizes`, `realizes_krun`, `Run`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.TimeSubdivision

open ASIMath ASIMath.TimedInput

noncomputable section

/-! ## The subdivision relation -/

section Relation

variable {K : Type}

/-- **`w'` subdivides `w`**, both read from the start `a`.  `last`: the refined cell ends at the original
cut `b`.  `cut`: an inserted cut `c` inside the original cell `[a, b]`; the rest of that cell is still to be
covered.  The refined profile need only agree with the original on the closed refined cell.
The inequalities are NOT strict: a zero-length refined cell or a repeated cut is allowed, so a subdivision
of an ascending word need not itself be ascending.  Strictness is the separate predicate `Asc`; `common`
produces ascending subdivisions (`common_asc`). -/
inductive Refines : ℝ → SegWord K → SegWord K → Prop
  | nil (a : ℝ) : Refines a [] []
  | last {a b : ℝ} {q q' : ℝ → K} {w' w : SegWord K} :
      Agree a b q' q → Refines b w' w → Refines a ((b, q') :: w') ((b, q) :: w)
  | cut {a c b : ℝ} {q q' : ℝ → K} {w' w : SegWord K} :
      a ≤ c → c ≤ b → Agree a c q' q → Refines c w' ((b, q) :: w) →
      Refines a ((c, q') :: w') ((b, q) :: w)

/-- Every word subdivides itself. -/
theorem refines_refl : ∀ (w : SegWord K) (a : ℝ), Refines a w w
  | [], a => Refines.nil a
  | (_, _) :: w, _ => Refines.last (fun _ _ _ => rfl) (refines_refl w _)

/-- A subdivision ends when the original ends. -/
theorem refines_endT {a : ℝ} {w' w : SegWord K} (h : Refines a w' w) : endT a w' = endT a w := by
  induction h with
  | nil a => rfl
  | last _ _ ih => exact ih
  | cut _ _ _ _ ih => exact ih

/-- Every cut of the original is a cut of the subdivision. -/
theorem refines_cuts_sub {a : ℝ} {w' w : SegWord K} (h : Refines a w' w) :
    ∀ t ∈ cuts w, t ∈ cuts w' := by
  induction h with
  | nil a => exact fun t ht => ht
  | last _ _ ih =>
      intro t ht
      simp only [cuts_cons, List.mem_cons] at ht ⊢
      rcases ht with rfl | ht'
      · exact Or.inl rfl
      · exact Or.inr (ih t ht')
  | cut _ _ _ _ ih =>
      intro t ht
      simp only [cuts_cons, List.mem_cons]
      exact Or.inr (ih t ht)

/-- **Each refined cell lies in an original cell and keeps its profile there.**  This is the map from
refined pieces back to original pieces. -/
theorem refines_cell_within {a : ℝ} {w' w : SegWord K} (h : Refines a w' w) :
    ∀ {s e : ℝ} {r : ℝ → K}, Cell a w' s e r →
      ∃ s₀ e₀ q₀, Cell a w s₀ e₀ q₀ ∧ s₀ ≤ s ∧ e ≤ e₀ ∧ Agree s e r q₀ := by
  induction h with
  | nil a => exact fun hc => False.elim hc
  | @last a b q q' w' w hq _ ih =>
      intro s e r hc
      rcases hc with ⟨rfl, rfl, rfl⟩ | hc
      · exact ⟨_, _, q, Or.inl ⟨rfl, rfl, rfl⟩, le_refl _, le_refl _, hq⟩
      · obtain ⟨s₀, e₀, q₀, hc₀, h1, h2, h3⟩ := ih hc
        exact ⟨s₀, e₀, q₀, Or.inr hc₀, h1, h2, h3⟩
  | @cut a c b q q' w' w hac hcb hq _ ih =>
      intro s e r hc
      rcases hc with ⟨rfl, rfl, rfl⟩ | hc
      · exact ⟨_, b, q, Or.inl ⟨rfl, rfl, rfl⟩, le_refl _, hcb, hq⟩
      · obtain ⟨s₀, e₀, q₀, hc₀, h1, h2, h3⟩ := ih hc
        rcases hc₀ with ⟨rfl, rfl, rfl⟩ | hc₀
        · exact ⟨a, _, _, Or.inl ⟨rfl, rfl, rfl⟩, le_trans hac h1, h2, h3⟩
        · exact ⟨s₀, e₀, q₀, Or.inr hc₀, h1, h2, h3⟩

end Relation

/-! ## Restriction and rejoining with the same behaviour -/

section Carrier

variable {V K : Type} {D : Dyn ℝ V} {π : V → K}

/-- **Restriction.**  A behaviour that carries a word carries every subdivision of it: each refined cell is
a restriction (`ILaw.mono`) of the original segment, with the original profile. -/
theorem carries_restrict {g : ℝ → V} {a : ℝ} {w' w : SegWord K} (hr : Refines a w' w) :
    Carries D π g a w → Carries D π g a w' := by
  induction hr with
  | nil a => exact fun h => h
  | @last a b q q' w' w hq _ ih =>
      rintro ⟨hab, hp, hag, hR⟩
      exact ⟨hab, hp, fun t h1 h2 => (hag t h1 h2).trans (hq t h1 h2).symm, ih hR⟩
  | @cut a c b q q' w' w hac hcb hq _ ih =>
      rintro ⟨_, hp, hag, hR⟩
      refine ⟨hac, D.L.mono (le_refl a) hac hcb hp,
        fun t h1 h2 => (hag t h1 (le_trans h2 hcb)).trans (hq t h1 h2).symm, ih ?_⟩
      exact ⟨hcb, D.L.mono hac hcb (le_refl b) hp, fun t h1 h2 => hag t (le_trans hac h1) h2, hR⟩

/-- **Rejoining.**  A behaviour that carries a subdivision carries the original word: the cells inside one
original interval glue (`ILaw.glue`) because they are restrictions of ONE behaviour, and the original
profile is kept on the whole reconstructed interval. -/
theorem carries_rejoin {g : ℝ → V} {a : ℝ} {w' w : SegWord K} (hr : Refines a w' w) :
    Carries D π g a w' → Carries D π g a w := by
  induction hr with
  | nil a => exact fun h => h
  | @last a b q q' w' w hq _ ih =>
      rintro ⟨hab, hp, hag, hR⟩
      exact ⟨hab, hp, fun t h1 h2 => (hag t h1 h2).trans (hq t h1 h2), ih hR⟩
  | @cut a c b q q' w' w hac hcb hq _ ih =>
      rintro ⟨_, hp, hag, hR⟩
      obtain ⟨_, hp2, hag2, hR2⟩ := ih hR
      refine ⟨le_trans hac hcb, D.L.glue hac hcb hp hp2, fun t h1 h2 => ?_, hR2⟩
      by_cases ht : t ≤ c
      · exact (hag t h1 ht).trans (hq t h1 ht)
      · exact hag2 t (le_of_lt (not_le.mp ht)) h2

/-- **One behaviour, both presentations.** -/
theorem carries_refines_iff {g : ℝ → V} {a : ℝ} {w' w : SegWord K} (hr : Refines a w' w) :
    Carries D π g a w' ↔ Carries D π g a w :=
  ⟨carries_rejoin hr, carries_restrict hr⟩

/-- **The same endpoint pairs are possible for a word and for each of its subdivisions.** -/
theorem realizes_refines_iff {a : ℝ} {w' w : SegWord K} (hr : Refines a w' w) {x y : V} :
    Realizes D π (pieces a w') x y ↔ Realizes D π (pieces a w) x y := by
  constructor
  · intro h
    obtain ⟨g, hc, hx, hy⟩ := realizes_carrier h
    have h' := carries_realizes (carries_rejoin hr hc)
    rw [← refines_endT hr, hy, hx] at h'
    exact h'
  · intro h
    obtain ⟨g, hc, hx, hy⟩ := realizes_carrier h
    have h' := carries_realizes (carries_restrict hr hc)
    rw [refines_endT hr, hy, hx] at h'
    exact h'

/-- **Restricting a realization with named witnesses.**  The glued behaviour `g` agrees with every supplied
witness on its original closed cell, has the supplied start and end, and carries both the original word and
the subdivision.  Hence the present of the subdivision at ANY time `τ` of the span — an inserted cut or a
pre-existing one — is `g τ`, the value there of the supplied witness of the cell containing `τ`. -/
theorem wreal_restrict {a : ℝ} {w' w : SegWord K} {ps : List (ℝ → V)} {x y : V}
    (h : WReal D π a w ps x y) (hr : Refines a w' w) :
    ∃ g : ℝ → V, WAgree g a w ps ∧ g a = x ∧ g (endT a w) = y ∧ Carries D π g a w ∧
      Carries D π g a w' := by
  obtain ⟨hc, hx, hy, hwa⟩ := wreal_glue h
  exact ⟨_, hwa, hx, hy, hc, carries_restrict hr hc⟩

/-- **Rejoining a realization of a subdivision with named witnesses.**  The refined witnesses, which share
their full presents at every cut, glue into one behaviour that agrees with each of them on its refined
cell, has the supplied start and end, and carries the original word at the original boundaries. -/
theorem wreal_rejoin {a : ℝ} {w' w : SegWord K} {ps' : List (ℝ → V)} {x y : V}
    (h : WReal D π a w' ps' x y) (hr : Refines a w' w) :
    ∃ g : ℝ → V, WAgree g a w' ps' ∧ g a = x ∧ g (endT a w) = y ∧ Carries D π g a w' ∧
      Carries D π g a w := by
  obtain ⟨hc, hx, hy, hwa⟩ := wreal_glue h
  refine ⟨_, hwa, hx, ?_, hc, carries_rejoin hr hc⟩
  rw [← refines_endT hr]
  exact hy

/-- **Round trip.**  Cut a realization with named witnesses along a subdivision and rejoin it: the
recovered presentation of the original word is carried by a behaviour that agrees with every ORIGINAL
witness on its original closed interval.  Outside those intervals the witness functions are not inspected
and may differ. -/
theorem wreal_roundtrip {a : ℝ} {w' w : SegWord K} {ps : List (ℝ → V)} {x y : V}
    (h : WReal D π a w ps x y) (hr : Refines a w' w) :
    ∃ g : ℝ → V, WAgree g a w ps ∧
      WReal D π a w' (List.replicate w'.length g) x y ∧
      WReal D π a w (List.replicate w.length g) x y := by
  obtain ⟨g, hwa, hx, hy, hc, hc'⟩ := wreal_restrict h hr
  have h' := carries_wreal hc'
  have h'' := carries_wreal (carries_rejoin hr hc')
  rw [refines_endT hr, hy, hx] at h'
  rw [hy, hx] at h''
  exact ⟨g, hwa, h', h''⟩

/-- **Restriction, with the cut presents stated.**  Restricting a realization with named witnesses along a
subdivision gives a realization of the subdivision by ONE behaviour `g` between the supplied presents such
that, for every cell `[s, e]` of the ORIGINAL word, `g` equals that cell's supplied witness at every time of
the closed cell — at any inserted cut inside it and at its pre-existing ends. -/
theorem restrict_present {a : ℝ} {w' w : SegWord K} {ps : List (ℝ → V)} {x y : V}
    (h : WReal D π a w ps x y) (hr : Refines a w' w) :
    ∃ g : ℝ → V, WReal D π a w' (List.replicate w'.length g) x y ∧
      ∀ {s e : ℝ} {r : ℝ → K}, Cell a w s e r →
        ∃ m, WCell a w ps s e r m ∧ ∀ τ, s ≤ τ → τ ≤ e → g τ = m τ := by
  obtain ⟨g, hwa, h', -⟩ := wreal_roundtrip h hr
  exact ⟨g, h', fun hc => wagree_present h hwa hc⟩

/-- **Rejoining any refined representative recovers the original witnesses on their intervals.**  Let `g`
agree with the original named witnesses.  Take ANY named witnesses `ps'` of the subdivision between the
same presents that agree with `g` on their own refined cells (they may differ from `g`, and from each
other, everywhere else).  Their glue agrees with every ORIGINAL witness on its original closed interval. -/
theorem wreal_rejoin_original {a : ℝ} {w' w : SegWord K} {ps ps' : List (ℝ → V)} {x y : V}
    (h : WReal D π a w ps x y) (hr : Refines a w' w) (h' : WReal D π a w' ps' x y) {g : ℝ → V}
    (hg : WAgree g a w ps) (hg' : WAgree g a w' ps') : WAgree (glueW x w' ps') a w ps := by
  obtain ⟨-, -, -, hwa⟩ := wreal_glue h'
  by_cases hne : w' = []
  · subst hne
    cases hr
    exact trivial
  · refine wagree_congr_span h (fun t h1 h2 => ?_) hg
    exact wagree_unique h' hne hg' hwa t h1 (by rw [refines_endT hr]; exact h2)

end Carrier

/-! ## The retained level, and fitting from a different start -/

section Fitting

variable {V K : Type} {D : Dyn ℝ V} {π : V → K}

/-- **Restriction at the retained level** (no fitting): piece witnesses of a word restrict to piece
witnesses of a subdivision.  `KRun` asserts no shared present at a cut. -/
theorem krun_restrict {a : ℝ} {w' w : SegWord K} (hr : Refines a w' w) :
    ∀ {k l : K}, KRun D π (pieces a w) k l → KRun D π (pieces a w') k l := by
  induction hr with
  | nil a => exact fun h => h
  | @last a b q q' w' w hq _ ih =>
      rintro k l ⟨hab, ⟨p, hp, hag⟩, hk, hR⟩
      refine ⟨hab, ⟨p, hp, fun t h1 h2 => (hag t h1 h2).trans (hq t h1 h2).symm⟩,
        (hq a (le_refl a) hab).trans hk, ih ?_⟩
      rw [hq b hab (le_refl b)]
      exact hR
  | @cut a c b q q' w' w hac hcb hq _ ih =>
      rintro k l ⟨hab, ⟨p, hp, hag⟩, hk, hR⟩
      refine ⟨hac, ⟨p, D.L.mono (le_refl a) hac hcb hp,
        fun t h1 h2 => (hag t h1 (le_trans h2 hcb)).trans (hq t h1 h2).symm⟩,
        (hq a (le_refl a) hac).trans hk, ih ?_⟩
      exact ⟨hcb, ⟨p, D.L.mono hac hcb (le_refl b) hp, fun t h1 h2 => hag t (le_trans hac h1) h2⟩,
        (hq c hac (le_refl c)).symm, hR⟩

/-- **Profile-preserving realization of an event-free word from every formed start** with the right
retained value, under `SegFit` alone (the event-free part of the existing `krun_lift`; no `EvFit`). -/
theorem segword_lift (hs : SegFit D π) : ∀ {w : SegWord K} {a : ℝ} {k l : K} (x' : V),
    KRun D π (pieces a w) k l → D.Φ x' → π x' = k →
      ∃ y' : V, Realizes D π (pieces a w) x' y' ∧ π y' = l
  | [], _, _, _, x', hr, hx', hπ => ⟨x', ⟨rfl, hx'⟩, hπ.trans hr.1⟩
  | (b, q) :: w, a, k, l, x', hr, hx', hπ => by
      obtain ⟨hab, ⟨p, hp, hag⟩, hqa, hr'⟩ := hr
      have hπ' : π x' = π (p a) := by
        rw [hπ, ← hqa]
        exact (hag a (le_refl a) hab).symm
      obtain ⟨p', hp', hpa, hag'⟩ := hs hab hp x' hx' hπ'
      have hb : π (p' b) = q b := (hag' b hab (le_refl b)).trans (hag b hab (le_refl b))
      obtain ⟨y', hR, hy'⟩ :=
        segword_lift hs (w := w) (p' b) hr' (D.formed hp' b hab (le_refl b)) hb
      exact ⟨y', ⟨p', hab, hp', hpa, fun t h1 h2 => (hag' t h1 h2).trans (hag t h1 h2), hR⟩, hy'⟩

/-- **Fitting carries a continuation through either presentation.**  Under `SegFit`, from any formed
present `x'` with the retained start value of a realization of `w`, there is one end present `y'` such that
`x'` to `y'` realizes BOTH the word and its subdivision, with the same retained profiles and the same
retained end value.  This is a fitted witness from a different start, not the original realization. -/
theorem refit_both (hs : SegFit D π) {a : ℝ} {w' w : SegWord K} (hr : Refines a w' w) {x y : V}
    (h : Realizes D π (pieces a w) x y) (x' : V) (hx' : D.Φ x') (hπ : π x' = π x) :
    ∃ y' : V, Realizes D π (pieces a w) x' y' ∧ Realizes D π (pieces a w') x' y' ∧ π y' = π y := by
  obtain ⟨y', hR, hy'⟩ := segword_lift hs x' (realizes_krun _ x y h) hx' hπ
  exact ⟨y', hR, (realizes_refines_iff hr).2 hR, hy'⟩

/-- The start value of a retained run is the retained value of some formed present. -/
theorem krun_start : ∀ {w : SegWord K} {a : ℝ} {k l : K}, KRun D π (pieces a w) k l →
    ∃ x : V, D.Φ x ∧ π x = k
  | [], _, _, _, h => h.2
  | (_, _) :: _, a, _, _, h => by
      obtain ⟨hab, ⟨p, hp, hag⟩, hk, -⟩ := h
      exact ⟨p a, D.formed hp a (le_refl a) hab, (hag a (le_refl a) hab).trans hk⟩

/-- **Rejoining at the retained level, under fitting.**  Under `SegFit`, a retained run of a subdivision is
a retained run of the original word: the piece witnesses are refitted into one coherent realization, which
then rejoins.  Without `SegFit` the conclusion can fail (`Adverse.tent_no_krun`). -/
theorem krun_rejoin (hs : SegFit D π) {a : ℝ} {w' w : SegWord K} (hr : Refines a w' w) {k l : K}
    (h : KRun D π (pieces a w') k l) : KRun D π (pieces a w) k l := by
  obtain ⟨x', hx', hπ⟩ := krun_start h
  obtain ⟨y', hR, hy'⟩ := segword_lift hs x' h hx' hπ
  have h' := realizes_krun _ x' y' ((realizes_refines_iff hr).1 hR)
  rw [hπ, hy'] at h'
  exact h'

end Fitting

/-! ## A fixed junction between two realized blocks -/

section Junction

variable {V K : Type} {D : Dyn ℝ V} {π : V → K}

/-- **Recutting either block keeps the junction.**  Two realized blocks with a fixed relation `J` on the
actual end present `y` of the first and the actual start present `z` of the second: subdividing (or
coarsening) either block gives the same four endpoint presents, hence the same junction witness.  The
junction time is unchanged by `refines_endT`. -/
theorem junction_recut {J : V → V → Prop} {a c : ℝ} {w' w v' v : SegWord K}
    (hr₁ : Refines a w' w) (hr₂ : Refines c v' v) {x y z u : V} :
    (Realizes D π (pieces a w) x y ∧ J y z ∧ Realizes D π (pieces c v) z u) ↔
      (Realizes D π (pieces a w') x y ∧ J y z ∧ Realizes D π (pieces c v') z u) := by
  rw [realizes_refines_iff hr₁, realizes_refines_iff hr₂]

/-- With the junction an event of `D` at the time where the first block ends, either presentation of the
two blocks is one run through the same event, over the same span. -/
theorem junction_run {a c : ℝ} {w' w v' v : SegWord K} (hr₁ : Refines a w' w) (hr₂ : Refines c v' v)
    (hc : endT a w = c) {x y z u : V} (h₁ : Realizes D π (pieces a w) x y) (hE : D.E y z)
    (h₂ : Realizes D π (pieces c v) z u) :
    Run D a (endT c v) x u ∧
      (Realizes D π (pieces a w') x y ∧ D.E y z ∧ Realizes D π (pieces c v') z u) ∧
      endT a w' = c ∧ endT c v' = endT c v := by
  have r₁ : Run D a c x y := by
    rw [← hc]
    exact word_run h₁
  have r₂ : Run D c (endT c v) z u := word_run h₂
  exact ⟨Run.seq r₁ (Run.seq (Run.ev hE) r₂),
    (junction_recut (J := D.E) hr₁ hr₂).1 ⟨h₁, hE, h₂⟩, (refines_endT hr₁).trans hc, refines_endT hr₂⟩

end Junction

end

end ASIMath.Dynamics.TimeSubdivision
