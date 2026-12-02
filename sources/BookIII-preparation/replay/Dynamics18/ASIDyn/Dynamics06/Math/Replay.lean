import ASIDyn.Dynamics06.Math.Exchange

/-!
# ASIDyn.Dynamics06.Math.Replay — chosen-start replay of a fixed two-event word, with its own intermediate

STATUS: Private candidate of the isolated ASI extension (Dynamics06; not accepted, not promoted; Cascade
unchanged).  Real time.  Namespace `ASIMath.Dynamics.TwoEvent`.

## What replay is here, and what it is not

Replay takes ONE supplied two-event word — its two operations in their supplied order, its recorded time,
its three readouts and every interval profile — and realizes that same word from another formed joint
start with the same joint key.  It is a NEW existential witness with its own event presents `Y'`, `N'`,
`Z'`.  It is not an exchange and not a transport of presents.

* `replay2` (any connected pair, any two operations).  Premises: `Frame`; the witnessed joined history on
  the derived cells; `SegFit` of each part; `OpFitAt` at the joint key for EACH of the two recorded
  operations; the new start formed; equal joint keys.  Conclusion: the joined history from `X'` through
  the replay's own `Y'`, `N'`, `Z'`, `U'`; their joint keys are those of `Y`, `N`, `Z`, `U`; the four
  ORIGINAL component words are realized between the components of the replay's presents with both
  connector premises, and both typed events hold there through the replay's ONE intermediate `N'`; and
  every recut of either derived block is joined through those same five presents.
* `assemble_replay2`: the same from the component data and the two typed events.
* `replay2_word_iff`: at the joint key replay is an equivalence of what can be realized.
* `replay2_run`: the timed run of a replay.
* `replay_idleFirst`, `replay_sharedFirst` (mixed pair): the fitting premises in branch form — the shared
  operation replays in the shared-event dynamics of the one-way pair, the edit replays at the passive
  part's key.  The conclusion also places the replay's own intermediate (`Mixed.IdleFirst.mid`,
  `Mixed.SharedFirst.mid`).
* `replay_exchanged`: a replayed EXCHANGED word is a replay of its own supplied order and readouts: it is
  `replay_sharedFirst` applied to the exchanged history.  Its presents are its own; nothing relates them
  to the presents of a replay of the other order.
* `replay_exchange_iff`: `exchanged_join_exists_iff` restated for the reader of replay: for a joined
  edit-first history through ANY five presents, an exchanged history through the same outer and junction
  presents exists iff Dynamics03's two premises hold at those junction presents.  There is no replay among
  its hypotheses.  `replay_then_exchange` combines it with a replay and keeps the replay's readouts.
  Equality of retained keys with the witnessed history is not among the premises of the criterion and is
  not used by it.  Whether, in a given model, the premises happen to be decided by the retained key is a
  fact about that model (in the thermal test they are: `ThermalBlocked.exchange_premises_key_decided`).

Scope.  One fixed word.  Nothing is asserted about the unretained content of the replay's presents
RELATIVE TO THE WITNESSED presents; among the replay's own presents the route law places the intermediate
(edit first: `N'.1 = Y'.1`, the edited bearer, the original reference; shared operation first:
`N'.1 = Z'.1`, the original bearer, the newly supplied reference).  No converse (replay ⇒ fitting) is
claimed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.TwoEvent

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision
open ASIMath.Dynamics.EventAssembly

noncomputable section

/-! ## Any connected pair, any two operations -/

section Pair

variable {V₁ V₂ K₁ K₂ O : Type} {S : Conn V₁ V₂ K₁ K₂ O}
variable {a b : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} {v₁ : SegWord K₁} {v₂ : SegWord K₂}
variable {o₁ o₂ : O} {X Y N Z U : V₁ × V₂}

/-- **Replay of the assembled two-event history from a chosen formed joint start with the same joint
key.**  The replay has its own actual intermediate `N'`; both replayed events share it; the component
blocks are recovered at the replay's presents; and recutting keeps the replay's five presents. -/
theorem replay2 (F : Frame a b w₁ w₂ v₁ v₂) (hs₁ : SegFit S.D₁ S.π₁) (hs₂ : SegFit S.D₂ S.π₂)
    (he₁ : OpFitAt S.dyn S.SEv S.key o₁) (he₂ : OpFitAt S.dyn S.SEv S.key o₂)
    (h : Ev2Join S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o₁ o₂ (cPair (common v₁ v₂))
      X Y N Z U)
    {X' : V₁ × V₂} (hX' : S.Φ X') (hπ : S.key X' = S.key X) :
    ∃ Y' N' Z' U' : V₁ × V₂,
      Ev2Join S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o₁ o₂ (cPair (common v₁ v₂))
        X' Y' N' Z' U' ∧
      (S.key Y' = S.key Y ∧ S.key N' = S.key N ∧ S.key Z' = S.key Z ∧ S.key U' = S.key U) ∧
      (Parts S a b w₁ w₂ v₁ v₂ X' Y' Z' U' ∧ S.SEv o₁ Y' N' ∧ S.SEv o₂ N' Z') ∧
      ∀ {J₁' J₂' : SegWord (K₁ × K₂)}, Refines a J₁' (cPair (common w₁ w₂)) →
        Refines b J₂' (cPair (common v₁ v₂)) →
          Ev2Join S.dyn S.SEv S.key a J₁' b o₁ o₂ J₂' X' Y' N' Z' U' := by
  obtain ⟨Y', N', Z', U', hJ, hy, hn, hz, hu, hrec⟩ :=
    ev2Join_replay_recut S.labels (Conn.segFit (S := S) hs₁ hs₂) he₁ he₂ h hX' hπ
  exact ⟨Y', N', Z', U', hJ, ⟨hy, hn, hz, hu⟩, recover2 F hJ, fun hr₁ hr₂ => hrec hr₁ hr₂⟩

/-- **From the component data: assemble, then replay from the chosen start.** -/
theorem assemble_replay2 (F : Frame a b w₁ w₂ v₁ v₂) (P : Parts S a b w₁ w₂ v₁ v₂ X Y Z U)
    (h₁ : S.SEv o₁ Y N) (h₂ : S.SEv o₂ N Z) (hs₁ : SegFit S.D₁ S.π₁) (hs₂ : SegFit S.D₂ S.π₂)
    (he₁ : OpFitAt S.dyn S.SEv S.key o₁) (he₂ : OpFitAt S.dyn S.SEv S.key o₂)
    {X' : V₁ × V₂} (hX' : S.Φ X') (hπ : S.key X' = S.key X) :
    ∃ Y' N' Z' U' : V₁ × V₂,
      Ev2Join S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o₁ o₂ (cPair (common v₁ v₂))
        X' Y' N' Z' U' ∧
      (S.key Y' = S.key Y ∧ S.key N' = S.key N ∧ S.key Z' = S.key Z ∧ S.key U' = S.key U) ∧
      (Parts S a b w₁ w₂ v₁ v₂ X' Y' Z' U' ∧ S.SEv o₁ Y' N' ∧ S.SEv o₂ N' Z') ∧
      ∀ {J₁' J₂' : SegWord (K₁ × K₂)}, Refines a J₁' (cPair (common w₁ w₂)) →
        Refines b J₂' (cPair (common v₁ v₂)) →
          Ev2Join S.dyn S.SEv S.key a J₁' b o₁ o₂ J₂' X' Y' N' Z' U' :=
  replay2 F hs₁ hs₂ he₁ he₂ (assemble2 F P h₁ h₂) hX' hπ

/-- **At the joint key replay is an equivalence of what can be realized**: two formed joint presents
with the same joint key realize the same two-event word — any two blocks around the two recorded
events — to the same joint retained ends. -/
theorem replay2_word_iff (hs₁ : SegFit S.D₁ S.π₁) (hs₂ : SegFit S.D₂ S.π₂)
    (he₁ : OpFitAt S.dyn S.SEv S.key o₁) (he₂ : OpFitAt S.dyn S.SEv S.key o₂)
    {J₁ J₂ : SegWord (K₁ × K₂)} {k km l : K₁ × K₂} {X X' : V₁ × V₂} (hX : S.Φ X) (hX' : S.Φ X')
    (hπ : S.key X' = S.key X) (n : K₁ × K₂) :
    (∃ U, OpRealizes S.dyn S.SEv S.key (blockWord2 a J₁ b o₁ o₂ k km l J₂) X U ∧ S.key U = n) ↔
      (∃ U', OpRealizes S.dyn S.SEv S.key (blockWord2 a J₁ b o₁ o₂ k km l J₂) X' U' ∧
        S.key U' = n) :=
  blockWord2_replay_iff S.labels (Conn.segFit (S := S) hs₁ hs₂) he₁ he₂ hX hX' hπ n

/-- A replayed (or any) joined two-event history on the derived cells is a timed joint run over the
whole span. -/
theorem replay2_run (F : Frame a b w₁ w₂ v₁ v₂) {X' Y' N' Z' U' : V₁ × V₂}
    (h : Ev2Join S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o₁ o₂ (cPair (common v₁ v₂))
      X' Y' N' Z' U') : Run S.dyn a (endT b v₁) X' U' := by
  have r := h.run S.labels F.end_joint_pre
  rw [F.end_joint_post] at r
  exact r

end Pair

/-! ## The two fixed orders on a mixed pair -/

section MixedPair

variable {V₁ V₂ K₁ K₂ O I J B R : Type} {M : Mixed V₁ V₂ K₁ K₂ O I J B R} {E : BEdit B R J}
variable {a b : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} {v₁ : SegWord K₁} {v₂ : SegWord K₂}
variable {o : O} {j : J} {X Y N N' Z U : V₁ × V₂}

/-- **Replay of the edit-first history, from the branch fitting premises.**  Segment fitting of each
part; the shared operation replays in the shared-event dynamics of the one-way pair; the edit replays at
the passive part's key.  From every formed joint `X'` with the joint key of `X`: the replay of `replay2`
with its route at its own junction presents, and the replay's own intermediate has the initiating
present of ITS pre-event present. -/
theorem replay_idleFirst (hE : M.EditLaw E) (F : Frame a b w₁ w₂ v₁ v₂)
    (hs₁ : SegFit M.W.D₁ M.W.π₁) (hs₂ : SegFit M.W.D₂ M.W.π₂)
    (hfo : OpFitAt M.W.conn.dyn M.W.conn.SEv M.W.conn.key o) (hfj : PFit M.W.D₂.Φ M.L₂ M.W.π₂ j)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a (cPair (common w₁ w₂)) b (MOp.pass j)
      (MOp.shared o) (cPair (common v₁ v₂)) X Y N Z U)
    {X' : V₁ × V₂} (hX' : M.conn.Φ X') (hπ : M.conn.key X' = M.conn.key X) :
    ∃ Y' N' Z' U' : V₁ × V₂,
      Ev2Join M.conn.dyn M.conn.SEv M.conn.key a (cPair (common w₁ w₂)) b (MOp.pass j)
        (MOp.shared o) (cPair (common v₁ v₂)) X' Y' N' Z' U' ∧
      (M.conn.key Y' = M.conn.key Y ∧ M.conn.key N' = M.conn.key N ∧
        M.conn.key Z' = M.conn.key Z ∧ M.conn.key U' = M.conn.key U) ∧
      (Parts M.conn a b w₁ w₂ v₁ v₂ X' Y' Z' U' ∧ M.IdleFirst o j Y' Z' N') ∧
      (N'.1 = Y'.1 ∧ M.W.F.bearer N'.2 = E.upd j (M.W.F.bearer Y'.2) ∧
        M.W.F.ref N'.2 = M.W.F.ref Y'.2) ∧
      ∀ {J₁' J₂' : SegWord (K₁ × K₂)}, Refines a J₁' (cPair (common w₁ w₂)) →
        Refines b J₂' (cPair (common v₁ v₂)) →
          Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁' b (MOp.pass j) (MOp.shared o) J₂'
            X' Y' N' Z' U' := by
  obtain ⟨Y', N', Z', U', hJ, hk, ⟨P, e₁, e₂⟩, hrec⟩ :=
    replay2 (S := M.conn) F hs₁ hs₂ (M.opFitAt_pass hfj) (M.opFitAt_shared hfo) h hX' hπ
  have hI : M.IdleFirst o j Y' Z' N' := ⟨e₁, e₂⟩
  exact ⟨Y', N', Z', U', hJ, hk, ⟨P, hI⟩, hI.mid hE, fun hr₁ hr₂ => hrec hr₁ hr₂⟩

/-- **Replay of the shared-first history, from the branch fitting premises.**  The replay's own
intermediate has the initiating present of ITS post-event present and the passive bearer of its
pre-event present. -/
theorem replay_sharedFirst (F : Frame a b w₁ w₂ v₁ v₂)
    (hs₁ : SegFit M.W.D₁ M.W.π₁) (hs₂ : SegFit M.W.D₂ M.W.π₂)
    (hfo : OpFitAt M.W.conn.dyn M.W.conn.SEv M.W.conn.key o) (hfj : PFit M.W.D₂.Φ M.L₂ M.W.π₂ j)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a (cPair (common w₁ w₂)) b (MOp.shared o)
      (MOp.pass j) (cPair (common v₁ v₂)) X Y N Z U)
    {X' : V₁ × V₂} (hX' : M.conn.Φ X') (hπ : M.conn.key X' = M.conn.key X) :
    ∃ Y' N' Z' U' : V₁ × V₂,
      Ev2Join M.conn.dyn M.conn.SEv M.conn.key a (cPair (common w₁ w₂)) b (MOp.shared o)
        (MOp.pass j) (cPair (common v₁ v₂)) X' Y' N' Z' U' ∧
      (M.conn.key Y' = M.conn.key Y ∧ M.conn.key N' = M.conn.key N ∧
        M.conn.key Z' = M.conn.key Z ∧ M.conn.key U' = M.conn.key U) ∧
      (Parts M.conn a b w₁ w₂ v₁ v₂ X' Y' Z' U' ∧ M.SharedFirst o j Y' Z' N') ∧
      (N'.1 = Z'.1 ∧ M.W.F.bearer N'.2 = M.W.F.bearer Y'.2 ∧ M.W.F.ref N'.2 = M.W.sup Z'.1) ∧
      ∀ {J₁' J₂' : SegWord (K₁ × K₂)}, Refines a J₁' (cPair (common w₁ w₂)) →
        Refines b J₂' (cPair (common v₁ v₂)) →
          Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁' b (MOp.shared o) (MOp.pass j) J₂'
            X' Y' N' Z' U' := by
  obtain ⟨Y', N', Z', U', hJ, hk, ⟨P, e₁, e₂⟩, hrec⟩ :=
    replay2 (S := M.conn) F hs₁ hs₂ (M.opFitAt_shared hfo) (M.opFitAt_pass hfj) h hX' hπ
  have hS : M.SharedFirst o j Y' Z' N' := ⟨e₁, e₂⟩
  exact ⟨Y', N', Z', U', hJ, hk, ⟨P, hS⟩, hS.mid, fun hr₁ hr₂ => hrec hr₁ hr₂⟩

/-- **A replayed exchanged word is a replay of its own supplied order and readouts.**  Given the
EXCHANGED history at the witnessed presents (shared operation first, through `N'`), the exchanged word is
realized from the chosen start with the shared operation first, the readouts of `Y`, `N'`, `Z`, `U`, and
its own presents.  This is `replay_sharedFirst` applied to the exchanged history: the edit-first history
it was exchanged from is not a hypothesis, and no relation to a replay of the edit-first word from the
same start is asserted. -/
theorem replay_exchanged (F : Frame a b w₁ w₂ v₁ v₂)
    (hs₁ : SegFit M.W.D₁ M.W.π₁) (hs₂ : SegFit M.W.D₂ M.W.π₂)
    (hfo : OpFitAt M.W.conn.dyn M.W.conn.SEv M.W.conn.key o) (hfj : PFit M.W.D₂.Φ M.L₂ M.W.π₂ j)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a (cPair (common w₁ w₂)) b (MOp.shared o)
      (MOp.pass j) (cPair (common v₁ v₂)) X Y N' Z U)
    {X' : V₁ × V₂} (hX' : M.conn.Φ X') (hπ : M.conn.key X' = M.conn.key X) :
    ∃ Y'' N'' Z'' U'' : V₁ × V₂,
      Ev2Join M.conn.dyn M.conn.SEv M.conn.key a (cPair (common w₁ w₂)) b (MOp.shared o)
        (MOp.pass j) (cPair (common v₁ v₂)) X' Y'' N'' Z'' U'' ∧
      (M.conn.key Y'' = M.conn.key Y ∧ M.conn.key N'' = M.conn.key N' ∧
        M.conn.key Z'' = M.conn.key Z ∧ M.conn.key U'' = M.conn.key U) ∧
      (Parts M.conn a b w₁ w₂ v₁ v₂ X' Y'' Z'' U'' ∧ M.SharedFirst o j Y'' Z'' N'') ∧
      ∀ {J₁' J₂' : SegWord (K₁ × K₂)}, Refines a J₁' (cPair (common w₁ w₂)) →
        Refines b J₂' (cPair (common v₁ v₂)) →
          Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁' b (MOp.shared o) (MOp.pass j) J₂'
            X' Y'' N'' Z'' U'' := by
  obtain ⟨Y'', N'', Z'', U'', hJ, hk, hP, -, hrec⟩ :=
    replay_sharedFirst F hs₁ hs₂ hfo hfj h hX' hπ
  exact ⟨Y'', N'', Z'', U'', hJ, hk, hP, fun hr₁ hr₂ => hrec hr₁ hr₂⟩

/-- **The exchange criterion at given presents.**  For a joined edit-first history through ANY five
presents — in particular the presents of a replay — an exchanged history through the same outer and
junction presents exists iff Dynamics03's two premises hold at THOSE junction presents.  This is
`exchanged_join_exists_iff` with primed names; no replay is among its hypotheses.  The criterion is
stated on the presents; key equality is not a premise. -/
theorem replay_exchange_iff (hE : M.EditLaw E) {J₁ J₂ : SegWord (K₁ × K₂)}
    {X' Y' N₀ Z' U' : V₁ × V₂}
    (h' : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.pass j) (MOp.shared o) J₂
      X' Y' N₀ Z' U') :
    (∃ N'', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a J₁ b (MOp.shared o) (MOp.pass j) J₂
        X' Y' N'' Z' U') ↔
      (M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer Y'.2) (M.W.sup Z'.1) ∧
        E.guard j (M.W.F.bearer Y'.2) (M.W.sup Z'.1)) :=
  exchanged_join_exists_iff hE h'

/-- **Replay, then exchange at the replay's own presents.**  The replay of the edit-first history from
the chosen start — with the witnessed readouts at its own presents, which is what makes it a replay of
the supplied word — together with the exact criterion for exchanging THAT replay: the two premises read
at the replay's junction presents `Y'`, `Z'`.  (Strengthened after the separated review, finding F2.) -/
theorem replay_then_exchange (hE : M.EditLaw E) (F : Frame a b w₁ w₂ v₁ v₂)
    (hs₁ : SegFit M.W.D₁ M.W.π₁) (hs₂ : SegFit M.W.D₂ M.W.π₂)
    (hfo : OpFitAt M.W.conn.dyn M.W.conn.SEv M.W.conn.key o) (hfj : PFit M.W.D₂.Φ M.L₂ M.W.π₂ j)
    (h : Ev2Join M.conn.dyn M.conn.SEv M.conn.key a (cPair (common w₁ w₂)) b (MOp.pass j)
      (MOp.shared o) (cPair (common v₁ v₂)) X Y N Z U)
    {X' : V₁ × V₂} (hX' : M.conn.Φ X') (hπ : M.conn.key X' = M.conn.key X) :
    ∃ Y' N₀ Z' U' : V₁ × V₂,
      Ev2Join M.conn.dyn M.conn.SEv M.conn.key a (cPair (common w₁ w₂)) b (MOp.pass j)
        (MOp.shared o) (cPair (common v₁ v₂)) X' Y' N₀ Z' U' ∧
      (M.conn.key Y' = M.conn.key Y ∧ M.conn.key N₀ = M.conn.key N ∧
        M.conn.key Z' = M.conn.key Z ∧ M.conn.key U' = M.conn.key U) ∧
      ((∃ N'', Ev2Join M.conn.dyn M.conn.SEv M.conn.key a (cPair (common w₁ w₂)) b (MOp.shared o)
          (MOp.pass j) (cPair (common v₁ v₂)) X' Y' N'' Z' U') ↔
        (M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer Y'.2) (M.W.sup Z'.1) ∧
          E.guard j (M.W.F.bearer Y'.2) (M.W.sup Z'.1))) := by
  obtain ⟨Y', N₀, Z', U', hJ, hk, -⟩ := replay_idleFirst hE F hs₁ hs₂ hfo hfj h hX' hπ
  exact ⟨Y', N₀, Z', U', hJ, hk, replay_exchange_iff hE hJ⟩

end MixedPair

end

end ASIMath.Dynamics.TwoEvent
