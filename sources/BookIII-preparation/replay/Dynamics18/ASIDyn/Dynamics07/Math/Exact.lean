import ASIDyn.Dynamics07.Math.OneEvent

/-!
# ASIDyn.Dynamics07.Math.Exact — the premises of the bridge are necessary for the class of all words

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics07 construction.  Generic.

`attain_determines` (file `Record`) shows that segment fitting and replay of the operations of a class are
SUFFICIENT for the retained start key to determine the attainable retained futures.  This file shows how far they
are necessary.

* `attain_subclass`, `attain_determines_subclass`: the question for a smaller class is a function of the question
  for a larger one, so determination passes to sub-classes.
* `opFitAt_of_attain_determines`: if a class contains the one-event words of `o` at a stamp and the key determines
  its question at that stamp on the full family of formed starts, then `o` replays at the key.
* `seg_mem_attain_iff`, `segFit_of_attain_determines`, `segClass_determines_iff`: the one-segment counterpart.  If
  for all bounds `a ≤ c` the class contains the one-segment words over `[a, c]` and the key determines its question
  on the full family, then `SegFit` holds; for the one-segment classes themselves this is an equivalence.
* `determines_allWords_iff` (**exact characterization**): with event inclusion, the key determines the attainable
  retained futures for the class of ALL words and all bounds, on the full family of formed starts, exactly when
  `SegFit D π` holds and every operation replays at the key.  `determines_every_class_iff`: the same with "for
  every class".

Scope.  Necessity is for the full family of formed starts and for classes that contain the one-piece words.  For a
smaller class the verdict can be positive with `ClassFit` false (`FeasibilityGap.smaller_class`: a one-word class
on the full family); for a smaller family it can be positive with replay false
(`FeasibilityGap.singleton_family_determined`: the one-case family).  A time `a₀` is supplied for the event side:
with no time at all there is no question to ask.  `segClass_determines_iff` uses no event inclusion;
`determines_allWords_iff` uses it in both directions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.RecordBridge

open ASIMath ASIMath.Dynamics

universe u v w z i

section Exact
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop} {π : V → K}

/-! ## Sub-classes -/

/-- The question for a sub-class is the question for the class, restricted to the sub-class. -/
theorem attain_subclass {W W' : List (OpPiece T K O) → Prop} (hsub : ∀ ms, W' ms → W ms) (a c : T) (x : V) :
    attain D Ev π a c W' x = {m | W' m.1 ∧ m ∈ attain D Ev π a c W x} := by
  refine Set.ext fun m => ?_
  constructor
  · rintro ⟨hW, hc, he⟩
    exact ⟨hW, mem_attain.2 ⟨hsub m.1 hW, hc, he⟩⟩
  · rintro ⟨hW, -, hc, he⟩
    exact mem_attain.2 ⟨hW, hc, he⟩

/-- **Determination passes to sub-classes.** -/
theorem attain_determines_subclass {I : Type i} (ι : I → V) {W W' : List (OpPiece T K O) → Prop}
    (hsub : ∀ ms, W' ms → W ms) (a c : T)
    (h : Cascade.Determination.Determines ι π (attain D Ev π a c W)) :
    Cascade.Determination.Determines ι π (attain D Ev π a c W') := by
  intro j j' e
  have e' : attain D Ev π a c W (ι j) = attain D Ev π a c W (ι j') := h e
  show attain D Ev π a c W' (ι j) = attain D Ev π a c W' (ι j')
  rw [attain_subclass hsub a c (ι j), attain_subclass hsub a c (ι j'), e']

/-! ## Necessity of replay of an operation -/

/-- **Replay is necessary** for any class that contains the one-event words of the operation at a stamp. -/
theorem opFitAt_of_attain_determines {o : O} (hsrc : ∀ x y, Ev o x y → D.Φ x)
    (htgt : ∀ x y, Ev o x y → D.Φ y) {a : T} {W : List (OpPiece T K O) → Prop}
    (hsub : ∀ ms : List (OpPiece T K O), evtClass a o ms → W ms)
    (h : Cascade.Determination.Determines (formedStarts D) π (attain D Ev π a a W)) : OpFitAt D Ev π o :=
  (evtClass_determines_iff hsrc htgt a).1 (attain_determines_subclass _ hsub a a h)

/-! ## The one-segment class -/

/-- **The one-segment words over `[a, c]`**, with any profile. -/
def segClass (a c : T) : List (OpPiece T K O) → Prop := fun ms => ∃ q : T → K, ms = [OpPiece.seg a c q]

/-- A one-segment word has no operation: the class fits with no premise. -/
theorem classFit_segClass (a c : T) : ClassFit D Ev π (segClass a c) := by
  rintro ms ⟨q, rfl⟩ a' o k l hm
  rcases List.mem_cons.1 hm with e | e
  · cases e
  · cases e

/-- **A one-segment word.**  It is attained exactly when it is in the class, its interval is the supplied bounds,
and some admissible segment from the start has the supplied retained profile; the retained end is the key of the
segment's end. -/
theorem seg_mem_attain_iff {a c : T} {W : List (OpPiece T K O) → Prop} {x : V} {a' b' : T} {q : T → K}
    {l : K} :
    ([OpPiece.seg a' b' q], l) ∈ attain D Ev π a c W x ↔
      W [OpPiece.seg a' b' q] ∧ (a = a' ∧ b' = c) ∧
        ∃ p : T → V, a' ≤ b' ∧ D.L.Adm a' b' p ∧ p a' = x ∧ Agree a' b' (fun t => π (p t)) q ∧
          π (p b') = l := by
  constructor
  · rintro ⟨hW, hc, y, ⟨p, hab, hp, hpa, hag, hpy, -⟩, hy⟩
    refine ⟨hW, hc, p, hab, hp, hpa, hag, ?_⟩
    have hy' : π y = l := hy
    rw [hpy]
    exact hy'
  · rintro ⟨hW, hc, p, hab, hp, hpa, hag, hl⟩
    exact mem_attain.2 ⟨hW, hc, p b', ⟨p, hab, hp, hpa, hag, rfl, D.formed hp b' hab (tle_refl b')⟩, hl⟩

/-- **Segment fitting is necessary** for any family of classes that contains the one-segment words: if for all
bounds `a ≤ c` the key determines the question of a class containing them, on the full family of formed starts,
then `SegFit D π`. -/
theorem segFit_of_attain_determines {W : T → T → List (OpPiece T K O) → Prop}
    (hsub : ∀ (a c : T) (ms : List (OpPiece T K O)), segClass a c ms → W a c ms)
    (h : ∀ a c : T, a ≤ c →
      Cascade.Determination.Determines (formedStarts D) π (attain D Ev π a c (W a c))) : SegFit D π := by
  intro a c p hac hp x' hx' hπ
  have hm : ([OpPiece.seg a c (fun t => π (p t))], π (p c)) ∈ attain D Ev π a c (W a c) (p a) :=
    seg_mem_attain_iff.2 ⟨hsub a c _ ⟨_, rfl⟩, ⟨rfl, rfl⟩, p, hac, hp, rfl, fun _ _ _ => rfl, rfl⟩
  have e := (determines_formed_iff D π _).1 (h a c hac) x' (p a) hx' (D.formed hp a (tle_refl a) hac) hπ
  rw [← e] at hm
  obtain ⟨-, -, p', -, hp', hpa', hag', -⟩ := seg_mem_attain_iff.1 hm
  exact ⟨p', hp', hpa', hag'⟩

/-- Under segment fitting, a one-segment member transfers to any formed start with the same key.  No event
inclusion is used: the words have no event.  (Adopted from the separated review of v1,
`REVIEW_DYN07_A` in the Dynamics07 return, probe `P04`.) -/
theorem segClass_attain_subset (hs : SegFit D π) (a c : T) {x x' : V} (hx' : D.Φ x') (e : π x' = π x) :
    attain D Ev π a c (segClass a c) x ⊆ attain D Ev π a c (segClass a c) x' := by
  intro m hm
  obtain ⟨w, l⟩ := m
  obtain ⟨⟨q, hw⟩, hc, he⟩ := hm
  have hw' : w = [OpPiece.seg a c q] := hw
  subst hw'
  obtain ⟨hW, hcc, p, hab, hp, hpa, hag, hl⟩ :=
    (seg_mem_attain_iff (W := segClass a c)).1 (mem_attain.2 ⟨⟨q, rfl⟩, hc, he⟩)
  obtain ⟨p', hp', hpa', hag'⟩ := hs hab hp x' hx' (by rw [hpa]; exact e)
  exact seg_mem_attain_iff.2 ⟨hW, hcc, p', hab, hp', hpa',
    fun t h1 h2 => (hag' t h1 h2).trans (hag t h1 h2), (hag' c hab (tle_refl c)).trans hl⟩

/-- Segment fitting determines the one-segment question, for any bounds. -/
theorem segClass_determines_of_segFit (hs : SegFit D π) (a c : T) :
    Cascade.Determination.Determines (formedStarts D) π (attain D Ev π a c (segClass a c)) := by
  refine (determines_formed_iff D π _).2 ?_
  intro x x' hx hx' e
  exact Set.Subset.antisymm (segClass_attain_subset hs a c hx' e.symm) (segClass_attain_subset hs a c hx e)

/-- **The exact one-segment boundary.**  The key determines the one-segment questions for all bounds on the full
family exactly when segments fit.  No event inclusion is assumed. -/
theorem segClass_determines_iff :
    (∀ a c : T, a ≤ c →
      Cascade.Determination.Determines (formedStarts D) π (attain D Ev π a c (segClass a c))) ↔
      SegFit D π :=
  ⟨segFit_of_attain_determines (W := fun a c => segClass a c) (fun _ _ _ hm => hm),
    fun hs a c _ => segClass_determines_of_segFit hs a c⟩

/-! ## The exact characterization -/

/-- **The retained key determines every attainable typed retained future exactly when segments fit and every
operation replays.**  The class is that of all words; the family is the full family of formed starts. -/
theorem determines_allWords_iff (hEv : ∀ o x y, Ev o x y → D.E x y) (a₀ : T) :
    (∀ a c : T,
      Cascade.Determination.Determines (formedStarts D) π (attain D Ev π a c (fun _ => True))) ↔
      SegFit D π ∧ ∀ o, OpFitAt D Ev π o := by
  constructor
  · intro h
    refine ⟨segFit_of_attain_determines (W := fun _ _ _ => True) (fun _ _ _ _ => trivial)
      (fun a c _ => h a c), fun o => ?_⟩
    exact opFitAt_of_attain_determines (fun x y hE => (D.ev_valid (hEv o x y hE)).1)
      (fun x y hE => (D.ev_valid (hEv o x y hE)).2) (a := a₀) (W := fun _ => True) (fun _ _ => trivial)
      (h a₀ a₀)
  · rintro ⟨hs, hop⟩ a c
    exact attain_determines_formed hEv hs (fun ms _ => wordFit_of_opFit hop ms) a c

/-- The same with "for every class". -/
theorem determines_every_class_iff (hEv : ∀ o x y, Ev o x y → D.E x y) (a₀ : T) :
    (∀ (a c : T) (W : List (OpPiece T K O) → Prop),
      Cascade.Determination.Determines (formedStarts D) π (attain D Ev π a c W)) ↔
      SegFit D π ∧ ∀ o, OpFitAt D Ev π o := by
  constructor
  · intro h
    exact (determines_allWords_iff hEv a₀).1 (fun a c => h a c _)
  · rintro ⟨hs, hop⟩ a c W
    exact attain_determines_formed hEv hs (fun ms _ => wordFit_of_opFit hop ms) a c

end Exact

end ASIMath.Dynamics.RecordBridge
