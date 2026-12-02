import ASIDyn.Dynamics04.Math.EventWord

/-!
# ASIDyn.Dynamics04.Math.Recut — recutting either block, and replay from a chosen start

STATUS: Private candidate of the isolated ASI extension (Dynamics04; not accepted, not promoted; Cascade
unchanged).  Real time; generic over `D : Dyn ℝ V`, `Ev : O → V → V → Prop`, `π : V → K`.
Namespace `ASIMath.Dynamics.EventAssembly`.

Two different comparisons are proved here.  They must not be confused.

## 1. Recutting: an equivalence at FIXED presents, and transport of the SAME witness

`w'` subdivides `w` and `v'` subdivides `v` (Dynamics02 `Refines`, one relation per block).

* `evJoin_recut`: `EvJoin` through the four presents `x y z u` for `(w', v')` ⟺ for `(w, v)`.  The outer
  endpoints AND the two event presents are the same on both sides; the middle component, the step
  `Ev o y z`, is the same proposition on both sides, so the event witness is carried over unchanged.
* `evCarry_recut`: the SAME two behaviours carry both presentations (Dynamics02 `carries_refines_iff`):
  transport of one chosen witness, nothing refitted.
* `blockWord_recut`: the labelled realizations of the two words between fixed outer endpoints coincide,
  for the same recorded time, operation and readouts.
* `recut_time`, `recut_cell`: the block ends are the same, and every refined cell lies in an original cell
  whose profile it has on the closed refined cell (the profiles are related by on-cell agreement, not equal
  as functions).  `recut_event`: the two words have the same single recorded event — time, operation,
  readouts.  This last fact needs no subdivision hypothesis (it holds for any blocks around the same
  recorded event); that the event WITNESS survives recutting is `evJoin_recut`.

Premises: the two `Refines` relations; `hEv` (labelled steps are events of `D`) only where a labelled
realization is unpacked.  No fitting, no strictness of cuts.

## 2. Replay: a NEW witness from another start, under fitting

* `evJoin_replay`: under `SegFit D π` and `OpFitAt D Ev π o` for the ONE operation of the word, from every
  formed `x'` with `π x' = π x` there are presents `y' z' u'` with `EvJoin … x' y' z' u'` for the SAME
  words — hence the same operation, time and every interval profile — and `π y' = π y`, `π z' = π z`,
  `π u' = π u`.  The replay has its OWN event presents `y'`, `z'`.  Nothing is claimed about their
  unretained content: they need not equal `y`, `z`, and no equality is asserted.
* `evJoin_replay_recut`: the replay's own presents are kept by recutting either block.
* `blockWord_replay_iff`: at the retained level it IS an equivalence: two formed starts with the same
  retained value realize the same labelled word to the same retained ends.

Premises of replay: `hEv`; `SegFit D π`; `OpFitAt D Ev π o`; `D.Φ x'`; `π x' = π x`.  The original
`EvJoin` supplies the witnessed history.  No converse (replay ⇒ fitting) is claimed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.EventAssembly

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision

noncomputable section

variable {V K O : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop} {π : V → K}
variable {a b : ℝ} {w w' v v' : SegWord K} {o : O}

/-! ## Recutting -/

section Recut

/-- **Recutting either block keeps the actual event junction.**  For subdivisions `w'` of `w` and `v'` of
`v`, the four presents `x`, `y`, `z`, `u` join the refined blocks exactly when they join the original
ones.  The step `Ev o y z` is literally the same component on both sides. -/
theorem evJoin_recut (hr₁ : Refines a w' w) (hr₂ : Refines b v' v) {x y z u : V} :
    EvJoin D Ev π a w' b o v' x y z u ↔ EvJoin D Ev π a w b o v x y z u :=
  ⟨fun h => ⟨(realizes_refines_iff hr₁).1 h.pre, h.ev, (realizes_refines_iff hr₂).1 h.post⟩,
    fun h => ⟨(realizes_refines_iff hr₁).2 h.pre, h.ev, (realizes_refines_iff hr₂).2 h.post⟩⟩

/-- **The same two behaviours carry both presentations** (transport of one chosen witness). -/
theorem evCarry_recut (hr₁ : Refines a w' w) (hr₂ : Refines b v' v) {g g' : ℝ → V} :
    EvCarry D Ev π a w' b o v' g g' ↔ EvCarry D Ev π a w b o v g g' :=
  ⟨fun h => ⟨carries_rejoin hr₁ h.pre, h.ev, carries_rejoin hr₂ h.post⟩,
    fun h => ⟨carries_restrict hr₁ h.pre, h.ev, carries_restrict hr₂ h.post⟩⟩

/-- **The whole labelled realizations coincide** at fixed outer endpoints, for the same recorded time,
operation and readouts. -/
theorem blockWord_recut (hEv : ∀ o x y, Ev o x y → D.E x y) (hr₁ : Refines a w' w)
    (hr₂ : Refines b v' v) {k l : K} {x u : V} :
    OpRealizes D Ev π (blockWord a w' b o k l v') x u ↔
      OpRealizes D Ev π (blockWord a w b o k l v) x u := by
  rw [realizes_blockWord_iff hEv, realizes_blockWord_iff hEv]
  constructor
  · rintro ⟨y, z, h, hk, hl⟩
    exact ⟨y, z, (evJoin_recut hr₁ hr₂).1 h, hk, hl⟩
  · rintro ⟨y, z, h, hk, hl⟩
    exact ⟨y, z, (evJoin_recut hr₁ hr₂).2 h, hk, hl⟩

/-- Two words around the same recorded event have the same single event: time, operation, both readouts.
No subdivision hypothesis is needed for this; the preservation of the event witness is `evJoin_recut`. -/
theorem recut_event (k l : K) :
    evtsOf (blockWord a w' b o k l v') = evtsOf (blockWord a w b o k l v) ∧
      opsOf (blockWord a w' b o k l v') = opsOf (blockWord a w b o k l v) := by
  rw [evtsOf_blockWord, evtsOf_blockWord, opsOf_blockWord, opsOf_blockWord]
  exact ⟨rfl, rfl⟩

/-- The blocks end at the same times before and after recutting. -/
theorem recut_time (hr₁ : Refines a w' w) (hr₂ : Refines b v' v) :
    endT a w' = endT a w ∧ endT b v' = endT b v :=
  ⟨refines_endT hr₁, refines_endT hr₂⟩

/-- **Profiles are related by on-cell agreement.**  Every cell of a recut block lies in a cell of the
original block and has that cell's profile on the closed refined cell. -/
theorem recut_cell (hr₁ : Refines a w' w) (hr₂ : Refines b v' v) :
    (∀ {s e : ℝ} {r : ℝ → K}, Cell a w' s e r →
        ∃ s₀ e₀ q₀, Cell a w s₀ e₀ q₀ ∧ s₀ ≤ s ∧ e ≤ e₀ ∧ Agree s e r q₀) ∧
      (∀ {s e : ℝ} {r : ℝ → K}, Cell b v' s e r →
        ∃ s₀ e₀ q₀, Cell b v s₀ e₀ q₀ ∧ s₀ ≤ s ∧ e ≤ e₀ ∧ Agree s e r q₀) :=
  ⟨fun hc => refines_cell_within hr₁ hc, fun hc => refines_cell_within hr₂ hc⟩

/-- Recutting keeps the event time outside every cell: for strictly increasing ORIGINAL cuts, each cell
of the recut first block ends by `b` and each cell of the recut second block starts at or after `b`. -/
theorem recut_cells_separated (hw : Asc a w) (hb : endT a w = b) (hv : Asc b v)
    (hr₁ : Refines a w' w) (hr₂ : Refines b v' v) :
    (∀ {s e : ℝ} {r : ℝ → K}, Cell a w' s e r → e ≤ b) ∧
      (∀ {s e : ℝ} {r : ℝ → K}, Cell b v' s e r → b ≤ s) := by
  obtain ⟨h₁, h₂⟩ := block_cells_separated (K := K) hw hb hv
  constructor
  · intro s e r hc
    obtain ⟨s₀, e₀, q₀, hc₀, -, he, -⟩ := refines_cell_within hr₁ hc
    exact le_trans he (h₁ hc₀).2
  · intro s e r hc
    obtain ⟨s₀, e₀, q₀, hc₀, hs, -, -⟩ := refines_cell_within hr₂ hc
    exact le_trans (h₂ hc₀).1 hs

/-- The timed run of either presentation, over the same span, through the same event. -/
theorem evJoin_recut_run (hEv : ∀ o x y, Ev o x y → D.E x y) (hb : endT a w = b)
    (hr₁ : Refines a w' w) (hr₂ : Refines b v' v) {x y z u : V}
    (h : EvJoin D Ev π a w b o v x y z u) :
    EvJoin D Ev π a w' b o v' x y z u ∧ Run D a (endT b v) x u ∧ endT a w' = b ∧
      endT b v' = endT b v :=
  ⟨(evJoin_recut hr₁ hr₂).2 h, h.run hEv hb, (refines_endT hr₁).trans hb, refines_endT hr₂⟩

end Recut

/-! ## Replay from a chosen formed start -/

section Replay

/-- Only the one operation of the word has to replay. -/
theorem wordFit_blockWord (he : OpFitAt D Ev π o) (k l : K) :
    WordFit D Ev π (blockWord a w b o k l v) := by
  intro t o' k' l' hm
  obtain ⟨-, rfl, -, -⟩ := evt_mem_blockWord hm
  exact he

/-- **Replay of the labelled history from a chosen formed start with the same retained value.**  The same
words — the same operation at the same time, every interval profile — are realized from `x'`, through the
replay's own event presents `y'`, `z'`, whose retained values are those of the witnessed `y`, `z`; the
retained end is kept too. -/
theorem evJoin_replay (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    (he : OpFitAt D Ev π o) {x y z u : V} (h : EvJoin D Ev π a w b o v x y z u) {x' : V}
    (hx' : D.Φ x') (hπ : π x' = π x) :
    ∃ y' z' u' : V, EvJoin D Ev π a w b o v x' y' z' u' ∧ π y' = π y ∧ π z' = π z ∧ π u' = π u := by
  obtain ⟨u', hR, hu'⟩ := opRealizes_lift hEv hs (wordFit_blockWord he (π y) (π z)) h.realizes hx' hπ
  obtain ⟨y', z', hJ, hy', hz'⟩ := evJoin_of_realizes hEv hR
  exact ⟨y', z', u', hJ, hy', hz', hu'⟩

/-- **Recutting the replay keeps the replay's own event presents.**  The replay of `evJoin_replay`
joins, through the same `y'`, `z'`, every pair of subdivisions of the two blocks. -/
theorem evJoin_replay_recut (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    (he : OpFitAt D Ev π o) {x y z u : V} (h : EvJoin D Ev π a w b o v x y z u) {x' : V}
    (hx' : D.Φ x') (hπ : π x' = π x) :
    ∃ y' z' u' : V, EvJoin D Ev π a w b o v x' y' z' u' ∧ π y' = π y ∧ π z' = π z ∧ π u' = π u ∧
      ∀ {w' v' : SegWord K}, Refines a w' w → Refines b v' v →
        EvJoin D Ev π a w' b o v' x' y' z' u' := by
  obtain ⟨y', z', u', hJ, hy', hz', hu'⟩ := evJoin_replay hEv hs he h hx' hπ
  exact ⟨y', z', u', hJ, hy', hz', hu', fun hr₁ hr₂ => (evJoin_recut hr₁ hr₂).2 hJ⟩

/-- **At the retained level replay is an equivalence.**  Two formed presents with the same retained
value realize the same labelled word to the same retained ends. -/
theorem blockWord_replay_iff (hEv : ∀ o x y, Ev o x y → D.E x y) (hs : SegFit D π)
    (he : OpFitAt D Ev π o) {k l : K} {x x' : V} (hx : D.Φ x) (hx' : D.Φ x') (hπ : π x' = π x)
    (m : K) :
    (∃ u, OpRealizes D Ev π (blockWord a w b o k l v) x u ∧ π u = m) ↔
      (∃ u', OpRealizes D Ev π (blockWord a w b o k l v) x' u' ∧ π u' = m) := by
  constructor
  · rintro ⟨u, hR, hm⟩
    obtain ⟨u', hR', hu'⟩ := opRealizes_lift hEv hs (wordFit_blockWord he k l) hR hx' hπ
    exact ⟨u', hR', hu'.trans hm⟩
  · rintro ⟨u', hR', hm⟩
    obtain ⟨u, hR, hu⟩ := opRealizes_lift hEv hs (wordFit_blockWord he k l) hR' hx hπ.symm
    exact ⟨u, hR, hu.trans hm⟩

end Replay

end

end ASIMath.Dynamics.EventAssembly
