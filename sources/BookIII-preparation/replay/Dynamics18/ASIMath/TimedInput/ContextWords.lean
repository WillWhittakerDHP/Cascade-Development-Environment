import ASIMath.TimedInput.ContextRegroup

/-!
# ASIMath.TimedInput.ContextWords — the contextual word connection (the transferred MathDev17 C-join)

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev18, Section A.  Real time; generic; no physics.  Additive leaf: no MathDev17 module is changed.

## The gap this closes

MathDev17 had two separate guarantees.  `JointWords.joint_lift_words` lifts a joint realization of the bare joint
`pairDyn` to a new first-component start and recovers the first component's input word and schedule.
`ContextRegroup.pairRC_lift` / `pRunC_iff` lift runs of the joint INSIDE a boundary-reading context `B : BCtx`,
at run/endpoint scope.  Nothing combined them: no theorem gave, from a realization of the supplied pieces inside
the context, a realization of the SAME pieces inside the SAME context from the new start together with the
component's word.

## The connecting observation

A boundary-reading context reads only the joint retained boundary.  A realization of supplied pieces fixes that
boundary at every instant of every segment and on both sides of every event (the pieces ARE its values).  So
membership in the context is a property of the supplied pieces alone (plus the start value for the empty list):
`PieceCtx B.κ B.J k m`.  Precisely (`realizes_within_iff`, `ctxC_realizes_iff`):

  *realization inside the context*  ↔  *realization of the bare joint*  ∧  *the pieces satisfy the context*.

Lifting keeps the pieces and the retained start value, so it keeps `PieceCtx`; the word layer of the bare joint
(`pair_unalign`, `treal_of_flat`) then applies unchanged.

## Results

* `PieceCtx`, `realizes_within_iff` (any dynamics, any context reading a key), `ctxC_realizes_iff`.
* `ctx_lift_left`: chosen-start lifting of a realization INSIDE the context, environment presents kept.
* `ctx_lift_words` (**the C-join**): from an actual aligned realization inside the context and another formed
  first-component start with the same retained value: (1) a realization of the SAME supplied joint pieces inside
  the SAME context (clock, interval profiles and ordered events are the pieces), and an actual run of the
  contextual joint over the declared span; (2) the first component's timed realization of its ORIGINAL word and
  schedule; (3) the environment's start and end presents kept exactly, its own timed realization of its word,
  and the retained end value.  `Align` and `JEvChange` are consumed as premises (`pair_unalign` needs them).
* `ctx_lift_words_refined`: the same with a REFINED first-component key `ρ₁` (finer than the word key
  `π₁ = g ∘ ρ₁`) read by the context, while the words are recovered at the coarse key through the projection
  `g`.  This is the form used by the response boundary of `ASIMath.ResponseBoundary`.
* `ctx_joint_of_hists`: the forward direction — joint timed histories whose aligned pieces satisfy the context are
  realized inside it.
* Environment interior.  A realization's `Agree` clause makes the joint key of the realized present equal to the
  supplied value at every instant of every segment piece, and the event readouts fix both sides of every event piece.
  With an IDENTITY environment key (both consumers) the environment component of the key IS the environment present,
  so any two realizations of the same pieces — in particular the original and the lifted one — have the same
  environment present at every such instant, not only at the ends.  `pair_seg_cut_env_id` states the cut form for the
  first segment piece of a bare-joint realization (the general case is the definition read piece by piece).  With a
  lossy environment key only the retained environment profile is pinned (`pair_seg_cut`), not hidden interior presents.

Scope.  Contexts are `BCtx` (point condition and local interval law on the joint retained boundary).  No arbitrary
relational guards, asynchronous schedules or alignment discovery.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.TimedInput

open ASIMath ASIMath.RMoore

noncomputable section

/-! ## Contexts read from the supplied pieces -/

section PieceCtx

variable {V K : Type}

/-- **The context conditions of supplied pieces**, given the current retained value: the point condition at every
instant of every segment profile and on both sides of every event, and the interval law on every segment profile.
For the empty list only the current value is read. -/
def PieceCtx (κ : K → Prop) (J : ILaw ℝ K) : K → List (KPiece ℝ K) → Prop
  | k, [] => κ k
  | _, KPiece.seg a b q :: ms => (∀ t, a ≤ t → t ≤ b → κ (q t)) ∧ J.Adm a b q ∧ PieceCtx κ J (q b) ms
  | _, KPiece.evt _ k l :: ms => κ k ∧ κ l ∧ PieceCtx κ J l ms

/-- **Membership in a key-reading context is a property of the pieces.**  For any dynamics `D` with key `π`, a
realization of supplied pieces inside the context `(κ ∘ π, J ∘ π)` is exactly a realization by `D` whose pieces
satisfy the context. -/
theorem realizes_within_iff (D : Dyn ℝ V) (π : V → K) (κ : K → Prop) (J : ILaw ℝ K)
    (hJ : ∀ (a : ℝ) (x : V), D.Φ x → κ (π x) → (ILaw.comap π J).Adm a a (fun _ => x)) :
    ∀ (ms : List (KPiece ℝ K)) (x y : V),
      Realizes (D.within (fun v => κ (π v)) (ILaw.comap π J) hJ) π ms x y ↔
        Realizes D π ms x y ∧ PieceCtx κ J (π x) ms
  | [], x, y => by
      constructor
      · rintro ⟨rfl, hx, hκ⟩
        exact ⟨⟨rfl, hx⟩, hκ⟩
      · rintro ⟨⟨rfl, hx⟩, hκ⟩
        exact ⟨rfl, hx, hκ⟩
  | KPiece.seg a b q :: ms, x, y => by
      constructor
      · rintro ⟨p, hab, ⟨hp, hκ, hJp⟩, hpa, hag, hR⟩
        have ih := (realizes_within_iff D π κ J hJ ms (p b) y).1 hR
        have hqb : π (p b) = q b := hag b hab (le_refl b)
        refine ⟨⟨p, hab, hp, hpa, hag, ih.1⟩, fun t h1 h2 => ?_, J.ext hag hJp, ?_⟩
        · rw [← hag t h1 h2]
          exact hκ t h1 h2
        · rw [← hqb]
          exact ih.2
      · rintro ⟨⟨p, hab, hp, hpa, hag, hR⟩, hκ, hJq, hrest⟩
        have hqb : π (p b) = q b := hag b hab (le_refl b)
        refine ⟨p, hab, ⟨hp, fun t h1 h2 => ?_, J.ext (fun t h1 h2 => (hag t h1 h2).symm) hJq⟩, hpa, hag,
          (realizes_within_iff D π κ J hJ ms (p b) y).2 ⟨hR, by rw [hqb]; exact hrest⟩⟩
        show κ (π (p t))
        rw [show π (p t) = q t from hag t h1 h2]
        exact hκ t h1 h2
  | KPiece.evt a k l :: ms, x, y => by
      constructor
      · rintro ⟨z, ⟨hE, hκx, hκz⟩, hk, hl, hR⟩
        have ih := (realizes_within_iff D π κ J hJ ms z y).1 hR
        refine ⟨⟨z, hE, hk, hl, ih.1⟩, ?_, ?_, ?_⟩
        · rw [← hk]; exact hκx
        · rw [← hl]; exact hκz
        · rw [← hl]; exact ih.2
      · rintro ⟨⟨z, hE, hk, hl, hR⟩, hκk, hκl, hrest⟩
        refine ⟨z, ⟨hE, ?_, ?_⟩, hk, hl, (realizes_within_iff D π κ J hJ ms z y).2 ⟨hR, by rw [hl]; exact hrest⟩⟩
        · show κ (π x); rw [hk]; exact hκk
        · show κ (π z); rw [hl]; exact hκl

/-- The context conditions of a concatenation, split at the end value of the first part. -/
theorem pieceCtx_split (κ : K → Prop) (J : ILaw ℝ K) :
    ∀ (m n : List (KPiece ℝ K)) (k : K) (D : Dyn ℝ V) (π : V → K) (x z : V), Realizes D π m x z → π x = k →
      PieceCtx κ J k (m ++ n) → PieceCtx κ J (π z) n
  | [], n, k, _, _, x, z, h, hk, hc => by
      obtain ⟨rfl, -⟩ := h
      cases n with
      | nil => simpa [hk] using hc
      | cons _ _ => simpa [hk] using hc
  | KPiece.seg a b q :: m, n, k, D, π, x, z, h, _, hc => by
      obtain ⟨p, hab, -, -, hag, hR⟩ := h
      exact pieceCtx_split κ J m n (q b) D π (p b) z hR (hag b hab (le_refl b)) hc.2.2
  | KPiece.evt a k₁ l₁ :: m, n, k, D, π, x, z, h, _, hc => by
      obtain ⟨w, -, -, hl, hR⟩ := h
      exact pieceCtx_split κ J m n l₁ D π w z hR hl hc.2.2

end PieceCtx

/-! ## Pieces that agree on their intervals -/

section PAgree

variable {V K : Type}

/-- **Supplied pieces that agree where they are read**: same segment intervals with profiles agreeing on them,
same events.  A realization reads a segment profile only on its interval. -/
def PAgree : List (KPiece ℝ K) → List (KPiece ℝ K) → Prop
  | [], [] => True
  | KPiece.seg a b q :: ms, KPiece.seg a' b' q' :: ms' => a = a' ∧ b = b' ∧ Agree a b q q' ∧ PAgree ms ms'
  | KPiece.evt a k l :: ms, KPiece.evt a' k' l' :: ms' => a = a' ∧ k = k' ∧ l = l' ∧ PAgree ms ms'
  | _, _ => False

theorem pagree_refl : ∀ ms : List (KPiece ℝ K), PAgree ms ms
  | [] => trivial
  | KPiece.seg _ _ _ :: ms => ⟨rfl, rfl, fun _ _ _ => rfl, pagree_refl ms⟩
  | KPiece.evt _ _ _ :: ms => ⟨rfl, rfl, rfl, pagree_refl ms⟩

theorem pagree_symm : ∀ ms ms' : List (KPiece ℝ K), PAgree ms ms' → PAgree ms' ms
  | [], [], h => h
  | KPiece.seg _ _ _ :: ms, KPiece.seg _ _ _ :: ms', h => by
      obtain ⟨rfl, rfl, hq, h'⟩ := h
      exact ⟨rfl, rfl, fun t h1 h2 => (hq t h1 h2).symm, pagree_symm ms ms' h'⟩
  | KPiece.evt _ _ _ :: ms, KPiece.evt _ _ _ :: ms', h => by
      obtain ⟨rfl, rfl, rfl, h'⟩ := h
      exact ⟨rfl, rfl, rfl, pagree_symm ms ms' h'⟩
  | [], _ :: _, h => h.elim
  | KPiece.seg _ _ _ :: _, [], h => h.elim
  | KPiece.evt _ _ _ :: _, [], h => h.elim
  | KPiece.seg _ _ _ :: _, KPiece.evt _ _ _ :: _, h => h.elim
  | KPiece.evt _ _ _ :: _, KPiece.seg _ _ _ :: _, h => h.elim

/-- Realizations depend on the pieces only where they are read. -/
theorem realizes_congr {D : Dyn ℝ V} {π : V → K} :
    ∀ (ms ms' : List (KPiece ℝ K)) (x y : V), PAgree ms ms' → Realizes D π ms x y → Realizes D π ms' x y
  | [], [], _, _, _, h => h
  | KPiece.seg a b q :: ms, KPiece.seg a' b' q' :: ms', x, y, hA, h => by
      obtain ⟨rfl, rfl, hq, hA'⟩ := hA
      obtain ⟨p, hab, hp, hpa, hag, hR⟩ := h
      exact ⟨p, hab, hp, hpa, fun t h1 h2 => (hag t h1 h2).trans (hq t h1 h2),
        realizes_congr ms ms' _ y hA' hR⟩
  | KPiece.evt a k l :: ms, KPiece.evt a' k' l' :: ms', x, y, hA, h => by
      obtain ⟨rfl, rfl, rfl, hA'⟩ := hA
      obtain ⟨z, hE, hk, hl, hR⟩ := h
      exact ⟨z, hE, hk, hl, realizes_congr ms ms' z y hA' hR⟩
  | [], _ :: _, _, _, hA, _ => hA.elim
  | KPiece.seg _ _ _ :: _, [], _, _, hA, _ => hA.elim
  | KPiece.evt _ _ _ :: _, [], _, _, hA, _ => hA.elim
  | KPiece.seg _ _ _ :: _, KPiece.evt _ _ _ :: _, _, _, hA, _ => hA.elim
  | KPiece.evt _ _ _ :: _, KPiece.seg _ _ _ :: _, _, _, hA, _ => hA.elim

theorem kchain_congr :
    ∀ (ms ms' : List (KPiece ℝ K)) (a c : ℝ), PAgree ms ms' → KChain a ms c → KChain a ms' c
  | [], [], _, _, _, h => h
  | KPiece.seg _ b _ :: ms, KPiece.seg _ _ _ :: ms', _, c, hA, h => by
      obtain ⟨rfl, rfl, -, hA'⟩ := hA
      exact ⟨h.1, kchain_congr ms ms' b c hA' h.2⟩
  | KPiece.evt _ _ _ :: ms, KPiece.evt _ _ _ :: ms', a, c, hA, h => by
      obtain ⟨rfl, -, -, hA'⟩ := hA
      exact ⟨h.1, kchain_congr ms ms' a c hA' h.2⟩
  | [], _ :: _, _, _, hA, _ => hA.elim
  | KPiece.seg _ _ _ :: _, [], _, _, hA, _ => hA.elim
  | KPiece.evt _ _ _ :: _, [], _, _, hA, _ => hA.elim
  | KPiece.seg _ _ _ :: _, KPiece.evt _ _ _ :: _, _, _, hA, _ => hA.elim
  | KPiece.evt _ _ _ :: _, KPiece.seg _ _ _ :: _, _, _, hA, _ => hA.elim

theorem kchain_map {K' : Type} (g : K → K') :
    ∀ (ms : List (KPiece ℝ K)) (a c : ℝ), KChain a ms c ↔ KChain a (ms.map (KPiece.map g)) c
  | [], _, _ => Iff.rfl
  | KPiece.seg _ b _ :: ms, _, c => and_congr Iff.rfl (kchain_map g ms b c)
  | KPiece.evt _ _ _ :: ms, a, c => and_congr Iff.rfl (kchain_map g ms a c)

end PAgree

/-! ## The contextual joint -/

section Ctx

variable {V₁ V₂ K₁ K₂ : Type} {D₁ : Dyn ℝ V₁} {D₂ : Dyn ℝ V₂} {π₁ : V₁ → K₁} {π₂ : V₂ → K₂}
  {C : K₁ → K₂ → Prop}

/-- **Realization inside a boundary-reading context** = realization of the bare joint whose pieces satisfy the
context. -/
theorem ctxC_realizes_iff (B : BCtx K₁ K₂) (ms : List (KPiece ℝ (K₁ × K₂))) (x y : V₁ × V₂) :
    Realizes (ctxC D₁ D₂ π₁ π₂ C B) (pairKey π₁ π₂) ms x y ↔
      Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) ms x y ∧ PieceCtx B.κ B.J (pairKey π₁ π₂ x) ms :=
  realizes_within_iff (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) B.κ B.J _ ms x y

/-- **Chosen-start lifting inside the context, environment kept.**  The context conditions are read from the
pieces, which lifting keeps. -/
theorem ctx_lift_left (hs₁ : SegFit D₁ π₁) (he₁ : EvFit D₁ π₁) (B : BCtx K₁ K₂)
    {m : List (KPiece ℝ (K₁ × K₂))} {x y : V₁ × V₂}
    (h : Realizes (ctxC D₁ D₂ π₁ π₂ C B) (pairKey π₁ π₂) m x y) (x₁' : V₁) (hx' : D₁.Φ x₁')
    (hπ : π₁ x₁' = π₁ x.1) :
    ∃ y₁' : V₁, Realizes (ctxC D₁ D₂ π₁ π₂ C B) (pairKey π₁ π₂) m (x₁', x.2) (y₁', y.2) ∧ π₁ y₁' = π₁ y.1 := by
  obtain ⟨hJ, hc⟩ := (ctxC_realizes_iff B m x y).1 h
  obtain ⟨y₁', hJ', hy⟩ := realizes_lift_left hs₁ he₁ m x y hJ x₁' hx' hπ
  have hk : pairKey π₁ π₂ (x₁', x.2) = pairKey π₁ π₂ x := Prod.ext hπ rfl
  exact ⟨y₁', (ctxC_realizes_iff B m _ _).2 ⟨hJ', by rw [hk]; exact hc⟩, hy⟩

variable {X₁ Y₁ X₂ Y₂ : Type} {A₁ : RMoore X₁ Y₁} {A₂ : RMoore X₂ Y₂}

/-- **The contextual word connection (C-join).**  From an actual aligned realization INSIDE a boundary-reading
context and another formed first-component start with the same retained value:

1. the SAME supplied joint pieces are realized inside the SAME context from the new start (the pieces carry the
   clock, the interval profiles and the ordered event readouts), and this is an actual run of the contextual joint
   over the declared span `[t, t + Σ ds₁]`;
2. the substituted first component realizes its ORIGINAL word and schedule (`TReal P₁`);
3. the environment's start and end presents are the original ones, the environment realizes its own word and
   schedule between them, and the first component ends at the original retained value.

Premises consumed: the component histories and schedules, the supplied `Align` of their pieces and `JEvChange`
(both used by `pair_unalign`), and the equal span. -/
theorem ctx_lift_words (P₁ : Plan A₁ D₁ π₁) (P₂ : Plan A₂ D₂ π₂) (hs₁ : SegFit D₁ π₁) (he₁ : EvFit D₁ π₁)
    (B : BCtx K₁ K₂) {r₁ : List (X₁ × A₁.S)} {r₂ : List (X₂ × A₂.S)} {ds₁ ds₂ : List ℝ} {t : ℝ}
    {s₁ : A₁.S} {s₂ : A₂.S} (hh₁ : Hist A₁ s₁ r₁) (hh₂ : Hist A₂ s₂ r₂) (hsch₁ : Sched P₁ t s₁ r₁ ds₁)
    (hsch₂ : Sched P₂ t s₂ r₂ ds₂) (hspan : ds₁.sum = ds₂.sum) {m : List (KPiece ℝ (K₁ × K₂))}
    (hal : Align (P₁.enc s₁) (P₂.enc s₂) (P₁.enc (endOf s₁ r₁)) (P₂.enc (endOf s₂ r₂))
      (flat P₁ t s₁ r₁ ds₁) (flat P₂ t s₂ r₂ ds₂) m) (hev : JEvChange m) {x y : V₁ × V₂}
    (hJ : Realizes (ctxC D₁ D₂ π₁ π₂ C B) (pairKey π₁ π₂) m x y) (hk₁ : π₁ x.1 = P₁.enc s₁)
    (hk₂ : π₂ x.2 = P₂.enc s₂) (x₁' : V₁) (hx' : D₁.Φ x₁') (hk' : π₁ x₁' = P₁.enc s₁) :
    ∃ y₁' : V₁, Realizes (ctxC D₁ D₂ π₁ π₂ C B) (pairKey π₁ π₂) m (x₁', x.2) (y₁', y.2) ∧
      Run (ctxC D₁ D₂ π₁ π₂ C B) t (t + ds₁.sum) (x₁', x.2) (y₁', y.2) ∧
      TReal P₁ t s₁ r₁ ds₁ x₁' y₁' ∧ TReal P₂ t s₂ r₂ ds₂ x.2 y.2 ∧ π₁ y₁' = π₁ y.1 := by
  obtain ⟨y₁', hC', hy⟩ := ctx_lift_left hs₁ he₁ B hJ x₁' hx' (hk'.trans hk₁.symm)
  have hJ' := ((ctxC_realizes_iff B m _ _).1 hC').1
  obtain ⟨u₁, u₂⟩ := pair_unalign hal hev hJ' hk' hk₂
  have hch : KChain t m (t + ds₁.sum) :=
    align_chain hal (flat_chain P₁ hsch₁) (by rw [hspan]; exact flat_chain P₂ hsch₂)
  exact ⟨y₁', hC', realizes_run m t (t + ds₁.sum) _ _ hch hC',
    treal_of_flat P₁ r₁ ds₁ t s₁ x₁' y₁' hh₁ hsch₁ u₁ hk',
    treal_of_flat P₂ r₂ ds₂ t s₂ x.2 y.2 hh₂ hsch₂ u₂ hk₂, hy⟩

/-- **Forward direction: joint timed histories inside the context.**  Admissible component histories with `Ok`
schedules whose aligned joint pieces are compatible throughout and satisfy the context are realized from a formed
compatible start as ONE realization inside the context and one run of the contextual joint. -/
theorem ctx_joint_of_hists (P₁ : Plan A₁ D₁ π₁) (P₂ : Plan A₂ D₂ π₂) (hs₁ : SegFit D₁ π₁) (he₁ : EvFit D₁ π₁)
    (hs₂ : SegFit D₂ π₂) (he₂ : EvFit D₂ π₂) (B : BCtx K₁ K₂)
    {r₁ : List (X₁ × A₁.S)} {r₂ : List (X₂ × A₂.S)} {ds₁ ds₂ : List ℝ} {t : ℝ} {s₁ : A₁.S} {s₂ : A₂.S}
    (hh₁ : Hist A₁ s₁ r₁) (hh₂ : Hist A₂ s₂ r₂) (hsch₁ : Sched P₁ t s₁ r₁ ds₁)
    (hsch₂ : Sched P₂ t s₂ r₂ ds₂) (hspan : ds₁.sum = ds₂.sum) {m : List (KPiece ℝ (K₁ × K₂))}
    (hal : Align (P₁.enc s₁) (P₂.enc s₂) (P₁.enc (endOf s₁ r₁)) (P₂.enc (endOf s₂ r₂))
      (flat P₁ t s₁ r₁ ds₁) (flat P₂ t s₂ r₂ ds₂) m) (hc : JCompat C m)
    (hpc : PieceCtx B.κ B.J (P₁.enc s₁, P₂.enc s₂) m) (x : V₁ × V₂) (hx : (pairDyn D₁ D₂ π₁ π₂ C).Φ x)
    (hk₁ : π₁ x.1 = P₁.enc s₁) (hk₂ : π₂ x.2 = P₂.enc s₂) :
    ∃ y : V₁ × V₂, TReal P₁ t s₁ r₁ ds₁ x.1 y.1 ∧ TReal P₂ t s₂ r₂ ds₂ x.2 y.2 ∧
      Realizes (ctxC D₁ D₂ π₁ π₂ C B) (pairKey π₁ π₂) m x y ∧
      Run (ctxC D₁ D₂ π₁ π₂ C B) t (t + ds₁.sum) x y := by
  obtain ⟨y, h1, h2, hJ, -, -⟩ := joint_of_hists P₁ P₂ hs₁ he₁ hs₂ he₂ hh₁ hh₂ hsch₁ hsch₂ hspan hal hc x hx hk₁ hk₂
  have hk : pairKey π₁ π₂ x = (P₁.enc s₁, P₂.enc s₂) := Prod.ext hk₁ hk₂
  have hC := (ctxC_realizes_iff (C := C) B m x y).2 ⟨hJ, by rw [hk]; exact hpc⟩
  have hch : KChain t m (t + ds₁.sum) :=
    align_chain hal (flat_chain P₁ hsch₁) (by rw [hspan]; exact flat_chain P₂ hsch₂)
  exact ⟨y, h1, h2, hC, realizes_run m t (t + ds₁.sum) x y hch hC⟩

/-- **Identity environment key: the environment present is pinned at every instant.**  At any instant `τ` of a
common segment, the cut present's environment component IS the supplied value. -/
theorem pair_seg_cut_env_id {D₂ : Dyn ℝ K₂} {a b : ℝ} {q : ℝ → K₁ × K₂} {ms : List (KPiece ℝ (K₁ × K₂))}
    {x y : V₁ × K₂} (h : Realizes (pairDyn D₁ D₂ π₁ id C) (pairKey π₁ id) (KPiece.seg a b q :: ms) x y) {τ : ℝ}
    (h1 : a ≤ τ) (h2 : τ ≤ b) :
    ∃ w : V₁ × K₂, w.2 = (q τ).2 ∧ π₁ w.1 = (q τ).1 ∧ Run (pairDyn D₁ D₂ π₁ id C) a τ x w ∧
      Realizes (pairDyn D₁ D₂ π₁ id C) (pairKey π₁ id) (KPiece.seg τ b q :: ms) w y := by
  obtain ⟨w, hw1, hw2, hr, hR⟩ := pair_seg_cut h h1 h2
  exact ⟨w, hw2, hw1, hr, hR⟩

end Ctx

/-! ## The refined form: the context reads a finer first-component key than the words -/

section Refined

variable {V₁ V₂ K₁ K₁' K₂ : Type} {D₁ : Dyn ℝ V₁} {D₂ : Dyn ℝ V₂} {π₁ : V₁ → K₁} {ρ₁ : V₁ → K₁'}
  {π₂ : V₂ → K₂} {C : K₁ → K₂ → Prop}

/-- **Forgetting the context and coarsening the key.**  A realization inside a context of the refined joint (key
`ρ₁`, coupling read through `g`) projects, along `g`, to a realization of the bare coarse joint. -/
theorem ctx_refined_coarsen (g : K₁' → K₁) (hg : ∀ v, π₁ v = g (ρ₁ v)) (B : BCtx K₁' K₂)
    {mρ : List (KPiece ℝ (K₁' × K₂))} {x y : V₁ × V₂}
    (h : Realizes (ctxC D₁ D₂ ρ₁ π₂ (fun k e => C (g k) e) B) (pairKey ρ₁ π₂) mρ x y) :
    Realizes (pairDyn D₁ D₂ π₁ π₂ C) (pairKey π₁ π₂) (mρ.map (KPiece.map (Prod.map g id))) x y := by
  have hJ := ((ctxC_realizes_iff B mρ x y).1 h).1
  refine realizes_map (D := pairDyn D₁ D₂ ρ₁ π₂ (fun k e => C (g k) e)) (D' := pairDyn D₁ D₂ π₁ π₂ C)
    (π := pairKey ρ₁ π₂) (π' := pairKey π₁ π₂) id (Prod.map g id) (fun v => ?_) (fun hp => ?_) (fun hE => ?_)
    (fun hΦ => ?_) mρ x y hJ
  · show (π₁ v.1, π₂ v.2) = (g (ρ₁ v.1), π₂ v.2)
    rw [hg]
  · exact ⟨hp.1, hp.2.1, fun t h1 h2 => by
      show C (π₁ (_ : V₁ × V₂).1) _
      rw [hg]; exact hp.2.2 t h1 h2⟩
  · obtain ⟨hc, hx, hy⟩ := hE
    exact ⟨hc, ⟨hx.1, hx.2.1, by show C (π₁ _) _; rw [hg]; exact hx.2.2⟩,
      ⟨hy.1, hy.2.1, by show C (π₁ _) _; rw [hg]; exact hy.2.2⟩⟩
  · exact ⟨hΦ.1, hΦ.2.1, by show C (π₁ _) _; rw [hg]; exact hΦ.2.2⟩

variable {X₁ Y₁ X₂ Y₂ : Type} {A₁ : RMoore X₁ Y₁} {A₂ : RMoore X₂ Y₂}

/-- **The C-join at a refined key.**  The context reads the refined joint boundary `(ρ₁, π₂)`; the first
component's word is recovered at the coarse key `π₁ = g ∘ ρ₁` from the projected pieces.  From an actual
realization inside the context and another formed first-component start with the same REFINED value: the same
refined pieces are realized inside the same context from the new start (an actual contextual run over the span),
the substituted component realizes its original word and schedule, the environment keeps its start and end
presents and realizes its own word, and the refined end value is kept. -/
theorem ctx_lift_words_refined (P₁ : Plan A₁ D₁ π₁) (P₂ : Plan A₂ D₂ π₂) (g : K₁' → K₁)
    (hg : ∀ v, π₁ v = g (ρ₁ v)) (hs₁ : SegFit D₁ ρ₁) (he₁ : EvFit D₁ ρ₁) (B : BCtx K₁' K₂)
    {r₁ : List (X₁ × A₁.S)} {r₂ : List (X₂ × A₂.S)} {ds₁ ds₂ : List ℝ} {t : ℝ}
    {s₁ : A₁.S} {s₂ : A₂.S} (hh₁ : Hist A₁ s₁ r₁) (hh₂ : Hist A₂ s₂ r₂) (hsch₁ : Sched P₁ t s₁ r₁ ds₁)
    (hsch₂ : Sched P₂ t s₂ r₂ ds₂) (hspan : ds₁.sum = ds₂.sum)
    {mρ : List (KPiece ℝ (K₁' × K₂))} {m : List (KPiece ℝ (K₁ × K₂))}
    (hmap : PAgree (mρ.map (KPiece.map (Prod.map g id))) m)
    (hal : Align (P₁.enc s₁) (P₂.enc s₂) (P₁.enc (endOf s₁ r₁)) (P₂.enc (endOf s₂ r₂))
      (flat P₁ t s₁ r₁ ds₁) (flat P₂ t s₂ r₂ ds₂) m) (hev : JEvChange m) {x y : V₁ × V₂}
    (hJ : Realizes (ctxC D₁ D₂ ρ₁ π₂ (fun k e => C (g k) e) B) (pairKey ρ₁ π₂) mρ x y)
    (hk₁ : π₁ x.1 = P₁.enc s₁) (hk₂ : π₂ x.2 = P₂.enc s₂) (x₁' : V₁) (hx' : D₁.Φ x₁')
    (hρ : ρ₁ x₁' = ρ₁ x.1) :
    ∃ y₁' : V₁, Realizes (ctxC D₁ D₂ ρ₁ π₂ (fun k e => C (g k) e) B) (pairKey ρ₁ π₂) mρ (x₁', x.2) (y₁', y.2) ∧
      Run (ctxC D₁ D₂ ρ₁ π₂ (fun k e => C (g k) e) B) t (t + ds₁.sum) (x₁', x.2) (y₁', y.2) ∧
      TReal P₁ t s₁ r₁ ds₁ x₁' y₁' ∧ TReal P₂ t s₂ r₂ ds₂ x.2 y.2 ∧ ρ₁ y₁' = ρ₁ y.1 := by
  obtain ⟨y₁', hC', hy⟩ := ctx_lift_left hs₁ he₁ B hJ x₁' hx' hρ
  have hco := realizes_congr _ _ _ _ hmap (ctx_refined_coarsen g hg B hC')
  have hk' : π₁ x₁' = P₁.enc s₁ := by rw [hg, hρ, ← hg]; exact hk₁
  obtain ⟨u₁, u₂⟩ := pair_unalign hal hev hco hk' hk₂
  have hch : KChain t m (t + ds₁.sum) :=
    align_chain hal (flat_chain P₁ hsch₁) (by rw [hspan]; exact flat_chain P₂ hsch₂)
  have hchρ : KChain t mρ (t + ds₁.sum) :=
    (kchain_map (Prod.map g id) mρ t _).2 (kchain_congr _ _ _ _ (pagree_symm _ _ hmap) hch)
  exact ⟨y₁', hC', realizes_run mρ t (t + ds₁.sum) _ _ hchρ hC',
    treal_of_flat P₁ r₁ ds₁ t s₁ x₁' y₁' hh₁ hsch₁ u₁ hk',
    treal_of_flat P₂ r₂ ds₂ t s₂ x.2 y.2 hh₂ hsch₂ u₂ hk₂, hy⟩

end Refined

end

end ASIMath.TimedInput
