import ASIMath.TimedInput.ContextWords

/-!
# ASIMath.ResponseBoundary.Refine — a finer retained boundary under the same input words

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev18, Section C (generic layer).  Real time; generic over any dynamics; no physics.

## The question

The MathDev17 word/schedule account is stated at a coarse key `π` (for the profile commands: organization and
driver).  A response interface is a FINER key `ρ` with `π = g ∘ ρ`.  The command semantics should not change: a
word is still a sequence of driver commands and admissions, and its supplied pieces are still `flat P …` at `π`.
What changes is what a realization is required to KEEP from a chosen start.

## Results

* `realizes_refine`: every realization of coarse pieces carries refined pieces (its own `ρ`-trace) that project to
  the coarse pieces where they are read (`PAgree`).  Nothing is assumed: the refined pieces are read off the
  realization.
* `refine_lift`: under `SegFit D ρ` and `EvFit D ρ`, a realization of refined pieces transfers to every formed start
  with the same refined value, keeping every refined segment profile and event readout (`krun_lift`).
* `treal_refine_lift` (**word-preserving refined replacement**): for a timed realization of an admissible scheduled
  word and every formed start with the same REFINED value, there is a timed realization of the SAME word and schedule
  from that start which realizes the SAME refined pieces as the original (the whole refined trace, through every
  segment and on both sides of every event), with the same refined end value, as an actual run over the span.
* `treal_refine_sound`: the projection is sound — a refined realization IS a coarse timed realization of the word
  when its projection agrees with the word's pieces.

The coarse account is a projection: `g` maps refined pieces to coarse pieces; a command is not redefined as the
run it generates.  The refined statement keeps MORE (the whole `ρ`-trace) from FEWER starts (those with equal `ρ`); it is
not claimed to be stronger than, or comparable with, the coarse chosen-start replacement.  `SegFit`/`EvFit` at `ρ` are
SUFFICIENT premises (supplied here, derived in `ASIMath.ResponseBoundary.Summary` for the selected class); necessity is
not claimed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.ResponseBoundary

open ASIMath ASIMath.RMoore ASIMath.TimedInput

noncomputable section

section Refine

variable {V K K' : Type} {D : Dyn ℝ V} {ρ : V → K'} {π : V → K}

/-- **Refined pieces are read off a realization.** -/
theorem realizes_refine (g : K' → K) (hg : ∀ v, π v = g (ρ v)) :
    ∀ (ms : List (KPiece ℝ K)) (x y : V), Realizes D π ms x y →
      ∃ ms' : List (KPiece ℝ K'), PAgree (ms'.map (KPiece.map g)) ms ∧ Realizes D ρ ms' x y
  | [], x, y, h => ⟨[], trivial, h⟩
  | KPiece.seg a b q :: ms, x, y, h => by
      obtain ⟨p, hab, hp, hpa, hag, hR⟩ := h
      obtain ⟨ms', hA, hR'⟩ := realizes_refine g hg ms (p b) y hR
      refine ⟨KPiece.seg a b (fun t => ρ (p t)) :: ms', ⟨rfl, rfl, fun t h1 h2 => ?_, hA⟩,
        ⟨p, hab, hp, hpa, fun _ _ _ => rfl, hR'⟩⟩
      show g (ρ (p t)) = q t
      rw [← hg]
      exact hag t h1 h2
  | KPiece.evt a k l :: ms, x, y, h => by
      obtain ⟨z, hE, hk, hl, hR⟩ := h
      obtain ⟨ms', hA, hR'⟩ := realizes_refine g hg ms z y hR
      refine ⟨KPiece.evt a (ρ x) (ρ z) :: ms', ⟨rfl, ?_, ?_, hA⟩, ⟨z, hE, rfl, rfl, hR'⟩⟩
      · show g (ρ x) = k
        rw [← hg]; exact hk
      · show g (ρ z) = l
        rw [← hg]; exact hl

/-- **Refined pieces transfer to every formed start with the same refined value.** -/
theorem refine_lift (hs : SegFit D ρ) (he : EvFit D ρ) {ms' : List (KPiece ℝ K')} {x y : V}
    (h : Realizes D ρ ms' x y) (x' : V) (hx' : D.Φ x') (hρ : ρ x' = ρ x) :
    ∃ y', Realizes D ρ ms' x' y' ∧ ρ y' = ρ y :=
  krun_lift hs he ms' (ρ x) (ρ y) x' (realizes_krun ms' x y h) hx' hρ

/-- A refined realization projects to the coarse key. -/
theorem realizes_coarsen (g : K' → K) (hg : ∀ v, π v = g (ρ v)) {ms' : List (KPiece ℝ K')} {x y : V}
    (h : Realizes D ρ ms' x y) : Realizes D π (ms'.map (KPiece.map g)) x y :=
  realizes_map (D := D) (D' := D) (π := ρ) (π' := π) id g hg (fun hp => hp) (fun hE => hE) (fun hΦ => hΦ) ms' x y h

variable {X Y : Type} {A : RMoore X Y}

/-- **Soundness of the projection**: a refined realization whose projected pieces agree with the pieces of a
scheduled word is a coarse timed realization of that word. -/
theorem treal_refine_sound (P : Plan A D π) (g : K' → K) (hg : ∀ v, π v = g (ρ v))
    {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} (hh : Hist A s r) (hsch : Sched P t s r ds)
    {ms' : List (KPiece ℝ K')} (hA : PAgree (ms'.map (KPiece.map g)) (flat P t s r ds)) {x y : V}
    (h : Realizes D ρ ms' x y) (hk : π x = P.enc s) : TReal P t s r ds x y :=
  treal_of_flat P r ds t s x y hh hsch (realizes_congr _ _ x y hA (realizes_coarsen g hg h)) hk

/-- **Word-preserving refined replacement.**  For a timed realization of an admissible scheduled word and every
formed start with the same refined value: a timed realization of the SAME word and schedule from it that realizes
the SAME refined pieces as the original (read off the original realization), ends at the same refined value, and is
an actual run over the declared span. -/
theorem treal_refine_lift (P : Plan A D π) (g : K' → K) (hg : ∀ v, π v = g (ρ v)) (hs : SegFit D ρ)
    (he : EvFit D ρ) {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} (hh : Hist A s r)
    (hsch : Sched P t s r ds) {x y : V} (hR : TReal P t s r ds x y) (x' : V) (hx' : D.Φ x')
    (hρ : ρ x' = ρ x) :
    ∃ (ms' : List (KPiece ℝ K')) (y' : V), PAgree (ms'.map (KPiece.map g)) (flat P t s r ds) ∧
      Realizes D ρ ms' x y ∧ Realizes D ρ ms' x' y' ∧ TReal P t s r ds x' y' ∧ ρ y' = ρ y ∧
      Run D t (t + ds.sum) x' y' := by
  obtain ⟨ms', hA, hR'⟩ := realizes_refine g hg _ x y (TReal.realizes_flat P hR)
  obtain ⟨y', hR'', hy⟩ := refine_lift hs he hR' x' hx' hρ
  obtain ⟨-, -, hkx, -⟩ := TReal.ends P hR
  have hk' : π x' = P.enc s := by rw [hg, hρ, ← hg]; exact hkx
  have ht := treal_refine_sound P g hg hh hsch hA hR'' hk'
  exact ⟨ms', y', hA, hR', hR'', ht, hy, TReal.run P hsch ht⟩

end Refine

end

end ASIMath.ResponseBoundary
