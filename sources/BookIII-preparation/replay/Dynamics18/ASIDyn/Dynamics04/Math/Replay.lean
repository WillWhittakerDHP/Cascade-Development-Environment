import ASIDyn.Dynamics04.Math.Assemble

/-!
# ASIDyn.Dynamics04.Math.Replay — recut and replay of the assembled history, with the originals recovered

STATUS: Private candidate of the isolated ASI extension (Dynamics04; not accepted, not promoted; Cascade
unchanged).  Real time.  `S : Conn V₁ V₂ K₁ K₂ O`, and `W : OneWay …` for the component premises.
Namespace `ASIMath.Dynamics.EventAssembly`.

This file combines the generic `Recut` with the pair-level `Assemble`.

## Recut (no fitting; fixed presents)

* `recut_iff_parts`: for ANY subdivisions `J₁'`, `J₂'` of the two derived joint words, the joined recut
  blocks through `X Y Z U` exist exactly when the ORIGINAL component data and the typed event at `Y`, `Z`
  do.  So a further cut of either common block changes neither the four presents, nor the event witness,
  nor the recoverable component presentations.
* `recut_word_iff`: the same for the labelled words between fixed outer endpoints.
* `parts_recut_iff`, `component_recut_iff`: recutting at the COMPONENT level.  Subdivide any of the four
  component words: the component data hold through the same four presents (only the subdivision relations
  are used).  Derive the common cells again: the joined history on the newly derived cells exists through
  the same four presents as before (both families of words under `Frame`).  This does not use, and does
  not claim, that the newly derived joint word subdivides the old one (monotonicity of `common` is not
  proved here).

## Replay (under fitting; a new witness with its own presents)

* `replay`: under segment fitting of each part (`SegFit`) and replay of the ONE shared operation at the
  joint key (`OpFitAt`), from every formed joint `X'` with the joint retained value of `X` there are
  presents `Y' Z' U'` such that: the SAME two derived joint words are joined by the SAME operation at the
  same time through `X' Y' Z' U'`; the retained values at `Y'`, `Z'`, `U'` are those at `Y`, `Z`, `U`;
  the four ORIGINAL component words are realized between the components of `X' Y' Z' U'`; the typed event
  holds at `Y'`, `Z'`; and every recut of either block is joined through the SAME `X' Y' Z' U'`.
* `assemble_replay`: the same starting from the component data and the typed event.
* `replay_of_parts` (one-way pair): the fitting premise of the operation discharged from Dynamics01's
  component premises (`PFit` of the initiator's operation, existence and readout fitting of the passive
  law on supplied values); additionally the passive bearer is kept across the replayed event and the
  initiator's operation relates the replay's own presents.
* `replay_run`: the replay is a timed joint run over the same span.

Kind of comparison.  Recut: an equivalence of realizations at fixed presents, and (carrier form, generic
`evCarry_recut`) transport of the same witness.  Replay: existence of a witness from the chosen start;
at the retained level an equivalence (`replay_word_iff`, from `blockWord_replay_iff`); NOT a transport: `Y'`, `Z'` are the
replay's own presents and nothing is asserted about their unretained content.

Exact premises of replay: `Frame`; the witnessed joined history (or `Parts` and the typed event);
`SegFit S.D₁ S.π₁`, `SegFit S.D₂ S.π₂`; `OpFitAt S.dyn S.SEv S.key o`; `S.Φ X'`; `S.key X' = S.key X`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.EventAssembly

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision

noncomputable section

section Pair

variable {V₁ V₂ K₁ K₂ O : Type} {S : Conn V₁ V₂ K₁ K₂ O}
variable {a b : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} {v₁ : SegWord K₁} {v₂ : SegWord K₂} {o : O}
variable {X Y Z U : V₁ × V₂}

/-! ## Recut -/

/-- **A further cut of either common block keeps the junction and the originals.**  For subdivisions
`J₁'`, `J₂'` of the two derived joint words, the joined recut blocks through `X Y Z U` exist exactly when
the original component data and the typed event at the SAME `Y`, `Z` do. -/
theorem recut_iff_parts (F : Frame a b w₁ w₂ v₁ v₂) {J₁' J₂' : SegWord (K₁ × K₂)}
    (hr₁ : Refines a J₁' (cPair (common w₁ w₂))) (hr₂ : Refines b J₂' (cPair (common v₁ v₂))) :
    EvJoin S.dyn S.SEv S.key a J₁' b o J₂' X Y Z U ↔
      Parts S a b w₁ w₂ v₁ v₂ X Y Z U ∧ S.SEv o Y Z :=
  (evJoin_recut hr₁ hr₂).trans (assemble_iff F)

/-- The labelled realizations of the recut word and of the derived word coincide between fixed outer
endpoints, with the same recorded time, operation and readouts. -/
theorem recut_word_iff {J₁' J₂' : SegWord (K₁ × K₂)}
    (hr₁ : Refines a J₁' (cPair (common w₁ w₂))) (hr₂ : Refines b J₂' (cPair (common v₁ v₂)))
    {k l : K₁ × K₂} {X U : V₁ × V₂} :
    OpRealizes S.dyn S.SEv S.key (blockWord a J₁' b o k l J₂') X U ↔
      OpRealizes S.dyn S.SEv S.key
        (blockWord a (cPair (common w₁ w₂)) b o k l (cPair (common v₁ v₂))) X U :=
  blockWord_recut S.labels hr₁ hr₂

/-! ## Recut of the component presentations -/

/-- **The component data are the same for a presentation and for its subdivisions.**  Subdivide any of the
four component words.  At fixed four presents the component data hold for the subdivided words exactly
when they hold for the coarser ones.  Only the four subdivision relations are used. -/
theorem parts_recut_iff {w₁' : SegWord K₁} {w₂' : SegWord K₂} {v₁' : SegWord K₁} {v₂' : SegWord K₂}
    (r₁ : Refines a w₁' w₁) (r₂ : Refines a w₂' w₂) (s₁ : Refines b v₁' v₁) (s₂ : Refines b v₂' v₂) :
    Parts S a b w₁' w₂' v₁' v₂' X Y Z U ↔ Parts S a b w₁ w₂ v₁ v₂ X Y Z U := by
  constructor
  · intro P
    exact ⟨(realizes_refines_iff r₁).1 P.pre₁, (realizes_refines_iff r₂).1 P.pre₂,
      (realizes_refines_iff s₁).1 P.post₁, (realizes_refines_iff s₂).1 P.post₂,
      pcompat_coarsen r₁ r₂ P.compat_pre, pcompat_coarsen s₁ s₂ P.compat_post, P.start⟩
  · intro P
    exact ⟨(realizes_refines_iff r₁).2 P.pre₁, (realizes_refines_iff r₂).2 P.pre₂,
      (realizes_refines_iff s₁).2 P.post₁, (realizes_refines_iff s₂).2 P.post₂,
      pcompat_refines P.compat_pre r₁ r₂, pcompat_refines P.compat_post s₁ s₂, P.start⟩

/-- **Recutting a component presentation keeps the junction.**  Subdivide any of the four component
words and derive the common cells again.  The joined history on the newly derived cells and the joined
history on the originally derived cells exist through the SAME four presents, with the same typed event.
Both families of words need the cut hypotheses of `Frame` (each derivation of common cells does).  No
relation between the two derived joint words is used or claimed. -/
theorem component_recut_iff {w₁' : SegWord K₁} {w₂' : SegWord K₂} {v₁' : SegWord K₁}
    {v₂' : SegWord K₂} (F : Frame a b w₁ w₂ v₁ v₂) (F' : Frame a b w₁' w₂' v₁' v₂')
    (r₁ : Refines a w₁' w₁) (r₂ : Refines a w₂' w₂) (s₁ : Refines b v₁' v₁) (s₂ : Refines b v₂' v₂) :
    EvJoin S.dyn S.SEv S.key a (cPair (common w₁' w₂')) b o (cPair (common v₁' v₂')) X Y Z U ↔
      EvJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o (cPair (common v₁ v₂)) X Y Z U := by
  rw [assemble_iff F', assemble_iff F]
  exact ⟨fun h => ⟨(parts_recut_iff r₁ r₂ s₁ s₂).1 h.1, h.2⟩,
    fun h => ⟨(parts_recut_iff r₁ r₂ s₁ s₂).2 h.1, h.2⟩⟩

/-! ## Replay -/

/-- **Replay of the assembled history from a chosen formed joint start with the same joint key.** -/
theorem replay (F : Frame a b w₁ w₂ v₁ v₂) (hs₁ : SegFit S.D₁ S.π₁) (hs₂ : SegFit S.D₂ S.π₂)
    (he : OpFitAt S.dyn S.SEv S.key o)
    (h : EvJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o (cPair (common v₁ v₂)) X Y Z U)
    {X' : V₁ × V₂} (hX' : S.Φ X') (hπ : S.key X' = S.key X) :
    ∃ Y' Z' U' : V₁ × V₂,
      EvJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o (cPair (common v₁ v₂)) X' Y' Z' U' ∧
      (S.key Y' = S.key Y ∧ S.key Z' = S.key Z ∧ S.key U' = S.key U) ∧
      (Parts S a b w₁ w₂ v₁ v₂ X' Y' Z' U' ∧ S.SEv o Y' Z') ∧
      ∀ {J₁' J₂' : SegWord (K₁ × K₂)}, Refines a J₁' (cPair (common w₁ w₂)) →
        Refines b J₂' (cPair (common v₁ v₂)) →
          EvJoin S.dyn S.SEv S.key a J₁' b o J₂' X' Y' Z' U' := by
  obtain ⟨Y', Z', U', hJ, hy, hz, hu, hrec⟩ :=
    evJoin_replay_recut S.labels (Conn.segFit (S := S) hs₁ hs₂) he h hX' hπ
  exact ⟨Y', Z', U', hJ, ⟨hy, hz, hu⟩, recover F hJ, fun hr₁ hr₂ => hrec hr₁ hr₂⟩

/-- **From the component data: assemble, then replay from the chosen start.** -/
theorem assemble_replay (F : Frame a b w₁ w₂ v₁ v₂) (P : Parts S a b w₁ w₂ v₁ v₂ X Y Z U)
    (hE : S.SEv o Y Z) (hs₁ : SegFit S.D₁ S.π₁) (hs₂ : SegFit S.D₂ S.π₂)
    (he : OpFitAt S.dyn S.SEv S.key o) {X' : V₁ × V₂} (hX' : S.Φ X') (hπ : S.key X' = S.key X) :
    ∃ Y' Z' U' : V₁ × V₂,
      EvJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o (cPair (common v₁ v₂)) X' Y' Z' U' ∧
      (S.key Y' = S.key Y ∧ S.key Z' = S.key Z ∧ S.key U' = S.key U) ∧
      (Parts S a b w₁ w₂ v₁ v₂ X' Y' Z' U' ∧ S.SEv o Y' Z') ∧
      ∀ {J₁' J₂' : SegWord (K₁ × K₂)}, Refines a J₁' (cPair (common w₁ w₂)) →
        Refines b J₂' (cPair (common v₁ v₂)) →
          EvJoin S.dyn S.SEv S.key a J₁' b o J₂' X' Y' Z' U' :=
  replay F hs₁ hs₂ he (assemble F P hE) hX' hπ

/-- **At the joint key replay is an equivalence of what can be realized.**  Under the same fitting
premises, two formed joint presents with the same joint key realize the same labelled word — any two
blocks around the recorded event — to the same joint retained ends.  (Pair-level form of the generic
`blockWord_replay_iff`.) -/
theorem replay_word_iff (hs₁ : SegFit S.D₁ S.π₁) (hs₂ : SegFit S.D₂ S.π₂)
    (he : OpFitAt S.dyn S.SEv S.key o) {J₁ J₂ : SegWord (K₁ × K₂)} {k l : K₁ × K₂}
    {X X' : V₁ × V₂} (hX : S.Φ X) (hX' : S.Φ X') (hπ : S.key X' = S.key X) (m : K₁ × K₂) :
    (∃ U, OpRealizes S.dyn S.SEv S.key (blockWord a J₁ b o k l J₂) X U ∧ S.key U = m) ↔
      (∃ U', OpRealizes S.dyn S.SEv S.key (blockWord a J₁ b o k l J₂) X' U' ∧ S.key U' = m) :=
  blockWord_replay_iff S.labels (Conn.segFit (S := S) hs₁ hs₂) he hX hX' hπ m

/-- A replayed (or any) joined history on the derived cells is a timed joint run over the whole span. -/
theorem replay_run (F : Frame a b w₁ w₂ v₁ v₂) {X' Y' Z' U' : V₁ × V₂}
    (h : EvJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o (cPair (common v₁ v₂)) X' Y' Z' U') :
    Run S.dyn a (endT b v₁) X' U' := by
  have r := h.run S.labels F.end_joint_pre
  rw [F.end_joint_post] at r
  exact r

end Pair

/-! ## The one-way pair: fitting from the component premises -/

section OneWayReplay

variable {V₁ V₂ K₁ K₂ O B R : Type} (W : OneWay V₁ V₂ K₁ K₂ O B R)
variable {a b : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} {v₁ : SegWord K₁} {v₂ : SegWord K₂} {o : O}
variable {X Y Z U : V₁ × V₂}

/-- **Replay from the component premises of a one-way pair.**  Segment fitting of each part; replay of
the initiator's operation at its key; existence and readout fitting of the passive law for the values the
operation supplies.  From every formed joint `X'` with the joint key of `X`: the replay of `replay`, and
in addition the initiator's operation relates the replay's own initiator presents and the passive bearer
is kept between the replay's own passive presents. -/
theorem replay_of_parts (F : Frame a b w₁ w₂ v₁ v₂) (P : Parts W.conn a b w₁ w₂ v₁ v₂ X Y Z U)
    (hE : W.conn.SEv o Y Z) (hs₁ : SegFit W.D₁ W.π₁) (hs₂ : SegFit W.D₂ W.π₂)
    (h₁ : PFit W.D₁.Φ W.Op W.π₁ o)
    (hex : ∀ x y x' : V₂, W.F.Re W.D₂.Φ x y → W.Supplies o (W.F.ref x) (W.F.ref y) → W.D₂.Φ x' →
      W.π₂ x' = W.π₂ x → W.F.Solv W.D₂.Φ (W.F.bearer x') (W.F.ref y))
    (hread : ∀ x y x' y' : V₂, W.F.Re W.D₂.Φ x y → W.Supplies o (W.F.ref x) (W.F.ref y) →
      W.F.Re W.D₂.Φ x' y' → W.π₂ x' = W.π₂ x → W.F.ref y' = W.F.ref y → W.π₂ y' = W.π₂ y)
    {X' : V₁ × V₂} (hX' : W.conn.Φ X') (hπ : W.conn.key X' = W.conn.key X) :
    ∃ Y' Z' U' : V₁ × V₂,
      EvJoin W.conn.dyn W.conn.SEv W.conn.key a (cPair (common w₁ w₂)) b o (cPair (common v₁ v₂))
        X' Y' Z' U' ∧
      (W.conn.key Y' = W.conn.key Y ∧ W.conn.key Z' = W.conn.key Z ∧ W.conn.key U' = W.conn.key U) ∧
      (Parts W.conn a b w₁ w₂ v₁ v₂ X' Y' Z' U' ∧ W.conn.SEv o Y' Z') ∧
      (W.Op o Y'.1 Z'.1 ∧ W.F.bearer Z'.2 = W.F.bearer Y'.2) ∧
      ∀ {J₁' J₂' : SegWord (K₁ × K₂)}, Refines a J₁' (cPair (common w₁ w₂)) →
        Refines b J₂' (cPair (common v₁ v₂)) →
          EvJoin W.conn.dyn W.conn.SEv W.conn.key a J₁' b o J₂' X' Y' Z' U' := by
  obtain ⟨Y', Z', U', hJ, hk, hP, hrec⟩ :=
    assemble_replay (S := W.conn) F P hE hs₁ hs₂ (W.opFitAt_of_supplied h₁ hex hread) hX' hπ
  exact ⟨Y', Z', U', hJ, hk, hP, ⟨hP.2.1, W.sev_bearer hP.2⟩, fun hr₁ hr₂ => hrec hr₁ hr₂⟩

end OneWayReplay

end

end ASIMath.Dynamics.EventAssembly
