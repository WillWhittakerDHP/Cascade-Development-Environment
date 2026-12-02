import ASIDyn.Dynamics03.Math.Exchange
import ASIDyn.Dynamics04.Math.Replay
import ASIDyn.Dynamics06.Math.TwoEventWord

/-!
# ASIDyn.Dynamics06.Math.Assemble — four independently cut component words around two ordered events

STATUS: Private candidate of the isolated ASI extension (Dynamics06; not accepted, not promoted; Cascade
unchanged).  Real time.  The general statements are for a connected pair `S : Conn V₁ V₂ K₁ K₂ O` of
Dynamics01; the fixed-order statements are for a mixed pair `M : Mixed …` of Dynamics03 (a one-way pair
with typed local operations) whose passive-alone operations are bearer edits (`Mixed.EditLaw`).
Namespace `ASIMath.Dynamics.TwoEvent`.

## Setting

Dynamics04's `Frame a b w₁ w₂ v₁ v₂` (strictly increasing cuts for all four words; both words before the
instant end at `b`; the words after it have a common end) and `Parts S a b w₁ w₂ v₁ v₂ X Y Z U` (each
component realizes its own word on each side; the pointwise connector premise `PCompat` on EACH block
separately; the start `X` connected) are reused unchanged.  `Parts` relates nothing at `Y` to anything at
`Z`.  The common cells are derived separately on each side: `cPair (common w₁ w₂)`, `cPair (common v₁ v₂)`.

The five actual joint presents of an assembled history:

* `X` — the joint start;
* `Y` — the last present before the first event (the actual end of the first block);
* `N` — the actual intermediate, between the two events;
* `Z` — the first present after the second event (the actual start of the second block);
* `U` — the final present.

## Results

* `assemble2`, `recover2`, `assemble2_iff` (**Target A**): `Frame`, `Parts` and the two typed events
  `S.SEv o₁ Y N`, `S.SEv o₂ N Z` — through ONE `N` — are equivalent, at the five fixed presents, to the
  `Ev2Join` of the two derived joint blocks.  The projection gives back the four ORIGINAL component
  realizations between the components of `X`, `Y` and of `Z`, `U`, both connector premises, the connected
  start and both event witnesses.
* `assemble2_word`, `assemble2_events`, `assemble2_chain`, `assemble2_run`, `assemble2_runs`: the labelled
  word with both operations and the before/intermediate/after readouts; the time chain placing both
  events at `b`; the timed joint run and its split at the instant.
* `recover2_word`: from a labelled realization (existential event presents with the recorded readouts).
* `assemble2_carriers`: one joint behaviour per block agreeing with every supplied component witness on
  that witness's own cell; the first event leaves the first behaviour at `b`, the second enters the
  second behaviour at `b`, through the one intermediate.
* `recut2_iff_parts`, `recut2_word_iff`, `component_recut2_iff`, `recut2_keeps`: recutting either derived
  block, or any of the four component presentations, keeps the five presents, both labels, the three
  readouts and the event time; profiles are related by on-cell agreement.
* Fixed orders on a mixed pair.  `idleFirst_join_iff`, `sharedFirst_join_iff`: the assembled history with
  the edit first (respectively the shared operation first) is `Parts` together with Dynamics03's route
  `Mixed.IdleFirst o j Y Z N` (respectively `Mixed.SharedFirst o j Y Z N`).
* Routes at a NAMED intermediate, from the constituent laws.  `idleFirst_at`, `idleFirst_at_iff`,
  `sharedFirst_at`, `sharedFirst_at_iff`: the intermediates of a route from `y` to `z` are exactly the
  presents with the forced initiating part and a formed passive completion of the forced bearer at the
  forced reference.  `assemble_idleFirst_of_law`, `assemble_sharedFirst_of_law`: the assembled history
  from the four component realizations, the connector premises, the initiator's local operation between
  ITS actual presents, the edit's guard, the named passive completion and the bearer equation.

Scope.  Two events, one fixed one-way connector, real time, strictly increasing cuts on each side.
`assemble2` is stated for any `Conn` and any two operations.  The typed events are premises or are
derived from the component laws at the actual presents; equal retained readouts never supply them.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.TwoEvent

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision
open ASIMath.Dynamics.EventAssembly

noncomputable section

/-! ## Target A: two events between the two derived blocks -/

section Pair

variable {V₁ V₂ K₁ K₂ O : Type} {S : Conn V₁ V₂ K₁ K₂ O}
variable {a b : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} {v₁ : SegWord K₁} {v₂ : SegWord K₂}
variable {o₁ o₂ : O} {X Y N Z U : V₁ × V₂}

/-- **Assembly across two ordered events at one instant.**  The four component presentations, the
connector premise on each block, a connected start and the two typed events `Y —o₁→ N —o₂→ Z` through
ONE actual intermediate give the two derived joint blocks joined through the same five presents. -/
theorem assemble2 (F : Frame a b w₁ w₂ v₁ v₂) (P : Parts S a b w₁ w₂ v₁ v₂ X Y Z U)
    (h₁ : S.SEv o₁ Y N) (h₂ : S.SEv o₂ N Z) :
    Ev2Join S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o₁ o₂ (cPair (common v₁ v₂)) X Y N Z U :=
  ⟨block_assemble S F.asc_pre₁ F.asc_pre₂ F.end_pre P.pre₁ P.pre₂ P.compat_pre P.start, h₁, h₂,
    block_assemble S F.asc_post₁ F.asc_post₂ F.end_post P.post₁ P.post₂ P.compat_post h₂.post.2.2⟩

/-- **The inverse projection.**  The joined derived blocks give back the four ORIGINAL component
presentations between the components of the same presents, both connector premises, the connected start,
and BOTH event witnesses at the same intermediate. -/
theorem recover2 (F : Frame a b w₁ w₂ v₁ v₂)
    (h : Ev2Join S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o₁ o₂ (cPair (common v₁ v₂))
      X Y N Z U) :
    Parts S a b w₁ w₂ v₁ v₂ X Y Z U ∧ S.SEv o₁ Y N ∧ S.SEv o₂ N Z := by
  obtain ⟨p₁, p₂, hP, hx⟩ := block_recover S F.asc_pre₁ F.asc_pre₂ F.end_pre h.pre
  obtain ⟨q₁, q₂, hQ, -⟩ := block_recover S F.asc_post₁ F.asc_post₂ F.end_post h.post
  exact ⟨⟨p₁, p₂, q₁, q₂, hP, hQ, hx⟩, h.ev₁, h.ev₂⟩

/-- **Assembly and projection are inverse** at the five fixed presents. -/
theorem assemble2_iff (F : Frame a b w₁ w₂ v₁ v₂) :
    Ev2Join S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o₁ o₂ (cPair (common v₁ v₂)) X Y N Z U ↔
      Parts S a b w₁ w₂ v₁ v₂ X Y Z U ∧ S.SEv o₁ Y N ∧ S.SEv o₂ N Z :=
  ⟨recover2 F, fun h => assemble2 F h.1 h.2.1 h.2.2⟩

/-- The participation of each part in each event, read off a joined history at the actual presents. -/
theorem recover2_participation
    (h : Ev2Join S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o₁ o₂ (cPair (common v₁ v₂))
      X Y N Z U) :
    (S.A₁ o₁ Y.1 N.1 ∧ S.A₂ o₁ Y.2 N.2) ∧ (S.A₁ o₂ N.1 Z.1 ∧ S.A₂ o₂ N.2 Z.2) ∧
      S.Φ Y ∧ S.Φ N ∧ S.Φ Z :=
  ⟨⟨h.ev₁.1, h.ev₁.2.1⟩, ⟨h.ev₂.1, h.ev₂.2.1⟩, h.ev₁.2.2.1, h.ev₁.2.2.2, h.ev₂.2.2.2⟩

/-- **The labelled history**: two `OpPiece.evt` at `b`, of `o₁` then `o₂`, recording the retained values
of the actual pre-event present, the actual intermediate and the actual post-event present. -/
theorem assemble2_word (F : Frame a b w₁ w₂ v₁ v₂) (P : Parts S a b w₁ w₂ v₁ v₂ X Y Z U)
    (h₁ : S.SEv o₁ Y N) (h₂ : S.SEv o₂ N Z) :
    OpRealizes S.dyn S.SEv S.key
      (blockWord2 a (cPair (common w₁ w₂)) b o₁ o₂ (S.key Y) (S.key N) (S.key Z)
        (cPair (common v₁ v₂))) X U :=
  (assemble2 F P h₁ h₂).realizes

/-- The events of a word on the derived cells: both stamped `b`, in the supplied order, with the three
readouts.  (Syntax of the word, for any readouts; the time statement is `assemble2_chain`.) -/
theorem assemble2_events (o₁ o₂ : O) (k km l : K₁ × K₂) :
    evtsOf (blockWord2 a (cPair (common w₁ w₂)) b o₁ o₂ k km l (cPair (common v₁ v₂))) =
      [(b, o₁, k, km), (b, o₂, km, l)] :=
  evtsOf_blockWord2 _ _ _ _ _ _ _ _ _

/-- **The time chain.**  The erased pieces of the word on the derived cells are chained in time from `a`
to the common end of `v₁`, `v₂`, both event pieces standing at `b`. -/
theorem assemble2_chain (F : Frame a b w₁ w₂ v₁ v₂) (o₁ o₂ : O) (k km l : K₁ × K₂) :
    KChain a
      ((blockWord2 a (cPair (common w₁ w₂)) b o₁ o₂ k km l (cPair (common v₁ v₂))).map
        OpPiece.forget) (endT b v₁) := by
  have h := blockWord2_chain F.end_joint_pre o₁ o₂ k km l (cPair (common v₁ v₂))
  rw [F.end_joint_post] at h
  exact h

/-- **The timed joint run** over the whole span. -/
theorem assemble2_run (F : Frame a b w₁ w₂ v₁ v₂) (P : Parts S a b w₁ w₂ v₁ v₂ X Y Z U)
    (h₁ : S.SEv o₁ Y N) (h₂ : S.SEv o₂ N Z) : Run S.dyn a (endT b v₁) X U := by
  have r := (assemble2 F P h₁ h₂).run S.labels F.end_joint_pre
  rw [F.end_joint_post] at r
  exact r

/-- **The run split at the instant**: a joint run over `[a, b]` to `Y`; the two events as zero-span runs
at `b` through `N`; a joint run from `Z` over `[b, end]`. -/
theorem assemble2_runs (F : Frame a b w₁ w₂ v₁ v₂)
    (h : Ev2Join S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o₁ o₂ (cPair (common v₁ v₂))
      X Y N Z U) :
    Run S.dyn a b X Y ∧ Run S.dyn b b Y N ∧ Run S.dyn b b N Z ∧ Run S.dyn b (endT b v₁) Z U := by
  have r := h.runs S.labels F.end_joint_pre
  rw [F.end_joint_post] at r
  exact r

/-- **Recovery from the labelled realization.**  A labelled realization of the two-event word on the
derived cells passes through event presents `Y`, `N`, `Z` with the recorded readouts, at which both typed
events hold and between whose components the four original words are realized.  The intermediate is
existential here; `assemble2_iff` is the form at a fixed intermediate. -/
theorem recover2_word (F : Frame a b w₁ w₂ v₁ v₂) {k km l : K₁ × K₂} {X U : V₁ × V₂}
    (h : OpRealizes S.dyn S.SEv S.key
      (blockWord2 a (cPair (common w₁ w₂)) b o₁ o₂ k km l (cPair (common v₁ v₂))) X U) :
    ∃ Y N Z : V₁ × V₂, Parts S a b w₁ w₂ v₁ v₂ X Y Z U ∧ S.SEv o₁ Y N ∧ S.SEv o₂ N Z ∧
      S.key Y = k ∧ S.key N = km ∧ S.key Z = l := by
  obtain ⟨Y, N, Z, hJ, hk, hm, hl⟩ := ev2Join_of_realizes S.labels h
  obtain ⟨P, hE₁, hE₂⟩ := recover2 F hJ
  exact ⟨Y, N, Z, P, hE₁, hE₂, hk, hm, hl⟩

/-- **The named-witness route.**  With named witnesses of the four component words there is one joint
behaviour per block, `t ↦ (g₁ t, g₂ t)` before and `t ↦ (k₁ t, k₂ t)` after, such that each component
agrees with every supplied witness on that witness's own original cell; the four outer and junction
presents are the supplied ones; and the first event relates the first behaviour at `b` to `N`, the second
relates `N` to the second behaviour at `b`. -/
theorem assemble2_carriers (F : Frame a b w₁ w₂ v₁ v₂) {ps₁ qs₁ : List (ℝ → V₁)}
    {ps₂ qs₂ : List (ℝ → V₂)}
    (r₁ : WReal S.D₁ S.π₁ a w₁ ps₁ X.1 Y.1) (r₂ : WReal S.D₂ S.π₂ a w₂ ps₂ X.2 Y.2)
    (s₁ : WReal S.D₁ S.π₁ b v₁ qs₁ Z.1 U.1) (s₂ : WReal S.D₂ S.π₂ b v₂ qs₂ Z.2 U.2)
    (hC : PCompat S.C a w₁ w₂) (hC' : PCompat S.C b v₁ v₂) (hx : S.C (S.π₁ X.1) (S.π₂ X.2))
    (h₁ : S.SEv o₁ Y N) (h₂ : S.SEv o₂ N Z) :
    ∃ (g₁ : ℝ → V₁) (g₂ : ℝ → V₂) (k₁ : ℝ → V₁) (k₂ : ℝ → V₂),
      (WAgree g₁ a w₁ ps₁ ∧ WAgree g₂ a w₂ ps₂ ∧ WAgree k₁ b v₁ qs₁ ∧ WAgree k₂ b v₂ qs₂) ∧
      ((g₁ a, g₂ a) = X ∧ (g₁ b, g₂ b) = Y ∧ (k₁ b, k₂ b) = Z ∧
        (k₁ (endT b v₁), k₂ (endT b v₁)) = U) ∧
      Ev2Carry S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o₁ o₂ (cPair (common v₁ v₂))
        (fun t => (g₁ t, g₂ t)) (fun t => (k₁ t, k₂ t)) N := by
  obtain ⟨g₁, g₂, wa₁, wa₂, e₁, e₂, f₁, f₂, -, -, cJ⟩ :=
    common_joint_carrier F.asc_pre₁ F.asc_pre₂ F.end_pre r₁ r₂ hC hx
  obtain ⟨k₁, k₂, wb₁, wb₂, e₁', e₂', f₁', f₂', -, -, cJ'⟩ :=
    common_joint_carrier F.asc_post₁ F.asc_post₂ F.end_post s₁ s₂ hC' h₂.post.2.2
  rw [F.end_pre₁] at f₁
  rw [F.end_pre₂] at f₂
  rw [← F.end_post] at f₂'
  have hY : (g₁ b, g₂ b) = Y := Prod.ext f₁ f₂
  have hZ : (k₁ b, k₂ b) = Z := Prod.ext e₁' e₂'
  refine ⟨g₁, g₂, k₁, k₂, ⟨wa₁, wa₂, wb₁, wb₂⟩, ⟨Prod.ext e₁ e₂, hY, hZ, Prod.ext f₁' f₂'⟩,
    ⟨(block_carries_iff_pair S _ _ a).2 cJ, ?_, ?_, (block_carries_iff_pair S _ _ b).2 cJ'⟩⟩
  · show S.SEv o₁ (g₁ b, g₂ b) N
    rw [hY]
    exact h₁
  · show S.SEv o₂ N (k₁ b, k₂ b)
    rw [hZ]
    exact h₂

/-! ### Recut -/

/-- **A further cut of either common block keeps the five presents and the originals.**  For
subdivisions `J₁'`, `J₂'` of the two derived joint words, the joined recut blocks through `X Y N Z U`
exist exactly when the original component data and both typed events at the SAME `Y`, `N`, `Z` do. -/
theorem recut2_iff_parts (F : Frame a b w₁ w₂ v₁ v₂) {J₁' J₂' : SegWord (K₁ × K₂)}
    (hr₁ : Refines a J₁' (cPair (common w₁ w₂))) (hr₂ : Refines b J₂' (cPair (common v₁ v₂))) :
    Ev2Join S.dyn S.SEv S.key a J₁' b o₁ o₂ J₂' X Y N Z U ↔
      Parts S a b w₁ w₂ v₁ v₂ X Y Z U ∧ S.SEv o₁ Y N ∧ S.SEv o₂ N Z :=
  (ev2Join_recut hr₁ hr₂).trans (assemble2_iff F)

/-- The labelled realizations of the recut word and of the derived word coincide between fixed outer
endpoints, with the same recorded time, operations, order and readouts. -/
theorem recut2_word_iff {J₁' J₂' : SegWord (K₁ × K₂)}
    (hr₁ : Refines a J₁' (cPair (common w₁ w₂))) (hr₂ : Refines b J₂' (cPair (common v₁ v₂)))
    {k km l : K₁ × K₂} {X U : V₁ × V₂} :
    OpRealizes S.dyn S.SEv S.key (blockWord2 a J₁' b o₁ o₂ k km l J₂') X U ↔
      OpRealizes S.dyn S.SEv S.key
        (blockWord2 a (cPair (common w₁ w₂)) b o₁ o₂ k km l (cPair (common v₁ v₂))) X U :=
  blockWord2_recut S.labels hr₁ hr₂

/-- **Recutting a component presentation keeps the five presents.**  Subdivide any of the four component
words and derive the common cells again.  The joined history on the newly derived cells and the joined
history on the originally derived cells exist through the SAME five presents, with the same two typed
events.  No relation between the two derived joint words is used or claimed. -/
theorem component_recut2_iff {w₁' : SegWord K₁} {w₂' : SegWord K₂} {v₁' : SegWord K₁}
    {v₂' : SegWord K₂} (F : Frame a b w₁ w₂ v₁ v₂) (F' : Frame a b w₁' w₂' v₁' v₂')
    (r₁ : Refines a w₁' w₁) (r₂ : Refines a w₂' w₂) (s₁ : Refines b v₁' v₁) (s₂ : Refines b v₂' v₂) :
    Ev2Join S.dyn S.SEv S.key a (cPair (common w₁' w₂')) b o₁ o₂ (cPair (common v₁' v₂'))
        X Y N Z U ↔
      Ev2Join S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o₁ o₂ (cPair (common v₁ v₂))
        X Y N Z U := by
  rw [assemble2_iff F', assemble2_iff F]
  exact ⟨fun h => ⟨(parts_recut_iff r₁ r₂ s₁ s₂).1 h.1, h.2⟩,
    fun h => ⟨(parts_recut_iff r₁ r₂ s₁ s₂).2 h.1, h.2⟩⟩

/-- **What a recut of the assembled history keeps**: the five presents; both events at `b` in the same
order with the readouts of the actual `Y`, `N`, `Z`; the time chain to the same end; on-cell agreement
of every recut cell with a derived cell; and no recut cell around the event time. -/
theorem recut2_keeps (F : Frame a b w₁ w₂ v₁ v₂) {J₁' J₂' : SegWord (K₁ × K₂)}
    (hr₁ : Refines a J₁' (cPair (common w₁ w₂))) (hr₂ : Refines b J₂' (cPair (common v₁ v₂)))
    (h : Ev2Join S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o₁ o₂ (cPair (common v₁ v₂))
      X Y N Z U) :
    Ev2Join S.dyn S.SEv S.key a J₁' b o₁ o₂ J₂' X Y N Z U ∧
      evtsOf (blockWord2 a J₁' b o₁ o₂ (S.key Y) (S.key N) (S.key Z) J₂') =
        [(b, o₁, S.key Y, S.key N), (b, o₂, S.key N, S.key Z)] ∧
      KChain a ((blockWord2 a J₁' b o₁ o₂ (S.key Y) (S.key N) (S.key Z) J₂').map OpPiece.forget)
        (endT b v₁) ∧
      (∀ {s e : ℝ} {r : ℝ → K₁ × K₂}, Cell a J₁' s e r →
        ∃ s₀ e₀ q₀, Cell a (cPair (common w₁ w₂)) s₀ e₀ q₀ ∧ s₀ ≤ s ∧ e ≤ e₀ ∧ Agree s e r q₀) ∧
      (∀ {s e : ℝ} {r : ℝ → K₁ × K₂}, Cell b J₂' s e r →
        ∃ s₀ e₀ q₀, Cell b (cPair (common v₁ v₂)) s₀ e₀ q₀ ∧ s₀ ≤ s ∧ e ≤ e₀ ∧ Agree s e r q₀) ∧
      (∀ {s e : ℝ} {r : ℝ → K₁ × K₂}, Cell a J₁' s e r → e ≤ b) ∧
      (∀ {s e : ℝ} {r : ℝ → K₁ × K₂}, Cell b J₂' s e r → b ≤ s) := by
  obtain ⟨hJ, hev, hch, c₁, c₂, s₁, s₂⟩ :=
    ev2Join_recut_keeps F.asc_joint.1 F.end_joint_pre F.asc_joint.2 hr₁ hr₂ h
  rw [F.end_joint_post] at hch
  exact ⟨hJ, hev, hch, fun hc => c₁ hc, fun hc => c₂ hc, fun hc => s₁ hc, fun hc => s₂ hc⟩

end Pair

/-! ## The two fixed orders on a mixed pair -/

section MixedPair

variable {V₁ V₂ K₁ K₂ O I J B R : Type} {M : Mixed V₁ V₂ K₁ K₂ O I J B R} {E : BEdit B R J}
variable {a b : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} {v₁ : SegWord K₁} {v₂ : SegWord K₂}
variable {o : O} {j : J} {X Y N Z U : V₁ × V₂}

/-- **The assembled history with the edit first** is the component data together with Dynamics03's
idle-first route between the actual junction presents, through the same intermediate. -/
theorem idleFirst_join_iff (F : Frame a b w₁ w₂ v₁ v₂) :
    Ev2Join M.conn.dyn M.conn.SEv M.conn.key a (cPair (common w₁ w₂)) b (MOp.pass j) (MOp.shared o)
        (cPair (common v₁ v₂)) X Y N Z U ↔
      Parts M.conn a b w₁ w₂ v₁ v₂ X Y Z U ∧ M.IdleFirst o j Y Z N :=
  (assemble2_iff F).trans ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **The assembled history with the shared operation first** is the component data together with
Dynamics03's shared-first route between the actual junction presents, through the same intermediate. -/
theorem sharedFirst_join_iff (F : Frame a b w₁ w₂ v₁ v₂) :
    Ev2Join M.conn.dyn M.conn.SEv M.conn.key a (cPair (common w₁ w₂)) b (MOp.shared o) (MOp.pass j)
        (cPair (common v₁ v₂)) X Y N Z U ↔
      Parts M.conn a b w₁ w₂ v₁ v₂ X Y Z U ∧ M.SharedFirst o j Y Z N :=
  (assemble2_iff F).trans ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- The junction presents of realized blocks are formed joint presents: `Y` because the first block is
realized up to it, `Z` from its two component realizations and the connector there. -/
theorem parts_junction_formed (F : Frame a b w₁ w₂ v₁ v₂) (P : Parts M.conn a b w₁ w₂ v₁ v₂ X Y Z U)
    (hz : M.W.rin (M.W.π₂ Z.2) = M.W.out (M.W.π₁ Z.1)) : M.conn.Φ Y ∧ M.conn.Φ Z :=
  ⟨Realizes.valid_end
      (block_assemble M.conn F.asc_pre₁ F.asc_pre₂ F.end_pre P.pre₁ P.pre₂ P.compat_pre P.start),
    Realizes.valid_start P.post₁, Realizes.valid_start P.post₂, hz⟩

/-! ### Routes at a named intermediate -/

/-- **An idle-first route through a NAMED intermediate, from the constituent laws.**  The initiating
part's local operation between its two presents; the two formed joint presents; the edit's guard at the
original reference; a formed passive present `m₂` with the edited bearer at the original reference; the
edited bearer at the end.  The intermediate is `(y.1, m₂)`: the initiating part has not yet moved. -/
theorem idleFirst_at (hE : M.EditLaw E) {y z : V₁ × V₂} {m₂ : V₂} (hop : M.W.Op o y.1 z.1)
    (hy : M.conn.Φ y) (hz : M.conn.Φ z) (hg : E.guard j (M.W.F.bearer y.2) (M.W.F.ref y.2))
    (hm : M.W.D₂.Φ m₂) (hb : M.W.F.bearer m₂ = E.upd j (M.W.F.bearer y.2))
    (hr : M.W.F.ref m₂ = M.W.F.ref y.2) (hbz : M.W.F.bearer z.2 = E.upd j (M.W.F.bearer y.2)) :
    M.IdleFirst o j y z (y.1, m₂) := by
  obtain ⟨hy1, hy2, hyc⟩ := (M.W.Φ_iff y).1 ((M.conn_Φ y).1 hy)
  obtain ⟨-, hz2, hzc⟩ := (M.W.Φ_iff z).1 ((M.conn_Φ z).1 hz)
  have hmΦ : M.conn.Φ (y.1, m₂) :=
    (M.conn_Φ (y.1, m₂)).2 ((M.W.Φ_iff (y.1, m₂)).2 ⟨hy1, hm, hr.trans hyc⟩)
  have hL : M.L₂ j y.2 m₂ := (hE j y.2 m₂).2 ⟨hy2, hm, hg, hb, hr⟩
  have hp : M.conn.SEv (MOp.pass j) y (y.1, m₂) :=
    (M.sev_pass_iff j y (y.1, m₂)).2 ⟨⟨hL, rfl⟩, hy, hmΦ⟩
  have hs : M.W.conn.SEv o (y.1, m₂) z :=
    (M.W.sev_iff o (y.1, m₂) z).2 ⟨hop, ⟨hm, hz2, hbz.trans hb.symm⟩, hr.trans hyc, hzc⟩
  exact ⟨hp, (M.sev_shared o (y.1, m₂) z).2 hs⟩

/-- **Exactly the intermediates of an idle-first route.**  `m` is the intermediate of an idle-first
route from `y` to `z` iff its initiating part is that of `y`, its passive part is a formed present with
the edited bearer at the original reference, and the remaining constituent conditions hold. -/
theorem idleFirst_at_iff (hE : M.EditLaw E) {y z m : V₁ × V₂} :
    M.IdleFirst o j y z m ↔
      m.1 = y.1 ∧ M.W.Op o y.1 z.1 ∧ M.conn.Φ y ∧ M.conn.Φ z ∧
        E.guard j (M.W.F.bearer y.2) (M.W.F.ref y.2) ∧ M.W.D₂.Φ m.2 ∧
        M.W.F.bearer m.2 = E.upd j (M.W.F.bearer y.2) ∧ M.W.F.ref m.2 = M.W.F.ref y.2 ∧
        M.W.F.bearer z.2 = E.upd j (M.W.F.bearer y.2) := by
  constructor
  · intro h
    obtain ⟨hm1, hmb, hmr⟩ := h.mid hE
    obtain ⟨hop, hy, hz, hg, -, hbz⟩ := (Mixed.idleFirst_iff hE o j y z).1 ⟨m, h⟩
    exact ⟨hm1, hop, hy, hz, hg, h.1.post.2.1, hmb, hmr, hbz⟩
  · rintro ⟨hm1, hop, hy, hz, hg, hm, hb, hr, hbz⟩
    have e : m = (y.1, m.2) := Prod.ext hm1 rfl
    rw [e]
    exact idleFirst_at hE hop hy hz hg hm hb hr hbz

/-- **A shared-first route through a NAMED intermediate, from the constituent laws.**  The same local
operation and formed joint presents; a formed passive present `n₂` with the ORIGINAL bearer at the newly
supplied reference; the edit's guard at that new reference; the edited bearer at the end.  The
intermediate is `(z.1, n₂)`: the initiating part has already moved. -/
theorem sharedFirst_at (hE : M.EditLaw E) {y z : V₁ × V₂} {n₂ : V₂} (hop : M.W.Op o y.1 z.1)
    (hy : M.conn.Φ y) (hz : M.conn.Φ z) (hn : M.W.D₂.Φ n₂)
    (hb : M.W.F.bearer n₂ = M.W.F.bearer y.2) (hr : M.W.F.ref n₂ = M.W.sup z.1)
    (hg : E.guard j (M.W.F.bearer y.2) (M.W.sup z.1))
    (hbz : M.W.F.bearer z.2 = E.upd j (M.W.F.bearer y.2)) :
    M.SharedFirst o j y z (z.1, n₂) := by
  obtain ⟨-, hy2, hyc⟩ := (M.W.Φ_iff y).1 ((M.conn_Φ y).1 hy)
  obtain ⟨hz1, hz2, hzc⟩ := (M.W.Φ_iff z).1 ((M.conn_Φ z).1 hz)
  have hnΦ : M.conn.Φ (z.1, n₂) := (M.conn_Φ (z.1, n₂)).2 ((M.W.Φ_iff (z.1, n₂)).2 ⟨hz1, hn, hr⟩)
  have hs : M.W.conn.SEv o y (z.1, n₂) :=
    (M.W.sev_iff o y (z.1, n₂)).2 ⟨hop, ⟨hy2, hn, hb⟩, hyc, hr⟩
  have hg' : E.guard j (M.W.F.bearer n₂) (M.W.F.ref n₂) := by
    rw [hb, hr]
    exact hg
  have hb' : M.W.F.bearer z.2 = E.upd j (M.W.F.bearer n₂) := by
    rw [hb]
    exact hbz
  have hr' : M.W.F.ref z.2 = M.W.F.ref n₂ := by
    rw [hr]
    exact hzc
  have hL : M.L₂ j n₂ z.2 := (hE j n₂ z.2).2 ⟨hn, hz2, hg', hb', hr'⟩
  have hp : M.conn.SEv (MOp.pass j) (z.1, n₂) z :=
    (M.sev_pass_iff j (z.1, n₂) z).2 ⟨⟨hL, rfl⟩, hnΦ, hz⟩
  exact ⟨(M.sev_shared o y (z.1, n₂)).2 hs, hp⟩

/-- **Exactly the intermediates of a shared-first route.** -/
theorem sharedFirst_at_iff (hE : M.EditLaw E) {y z n : V₁ × V₂} :
    M.SharedFirst o j y z n ↔
      n.1 = z.1 ∧ M.W.Op o y.1 z.1 ∧ M.conn.Φ y ∧ M.conn.Φ z ∧ M.W.D₂.Φ n.2 ∧
        M.W.F.bearer n.2 = M.W.F.bearer y.2 ∧ M.W.F.ref n.2 = M.W.sup z.1 ∧
        E.guard j (M.W.F.bearer y.2) (M.W.sup z.1) ∧
        M.W.F.bearer z.2 = E.upd j (M.W.F.bearer y.2) := by
  constructor
  · intro h
    obtain ⟨hn1, hnb, hnr⟩ := h.mid
    obtain ⟨hop, hy, hz, -, hg, hbz⟩ := (Mixed.sharedFirst_iff hE o j y z).1 ⟨n, h⟩
    exact ⟨hn1, hop, hy, hz, h.1.post.2.1, hnb, hnr, hg, hbz⟩
  · rintro ⟨hn1, hop, hy, hz, hn, hb, hr, hg, hbz⟩
    have e : n = (z.1, n.2) := Prod.ext hn1 rfl
    rw [e]
    exact sharedFirst_at hE hop hy hz hn hb hr hg hbz

/-! ### The assembled history from the component laws, at a named intermediate -/

/-- **Edit first, end-to-end from the component laws.**  The four component realizations with both
connector premises and a connected start (`Parts`); the connector at the post-event start; the
initiator's local operation between ITS actual presents `Y.1`, `Z.1`; the edit's guard at the actual
pre-event passive present; a NAMED formed passive present `m₂` carrying the edited bearer at the
original reference; and the edited bearer at the actual post-event passive present.  The assembled
history passes through the intermediate `(Y.1, m₂)`. -/
theorem assemble_idleFirst_of_law (hE : M.EditLaw E) (F : Frame a b w₁ w₂ v₁ v₂)
    (P : Parts M.conn a b w₁ w₂ v₁ v₂ X Y Z U)
    (hz : M.W.rin (M.W.π₂ Z.2) = M.W.out (M.W.π₁ Z.1)) (hop : M.W.Op o Y.1 Z.1)
    (hg : E.guard j (M.W.F.bearer Y.2) (M.W.F.ref Y.2)) {m₂ : V₂} (hm : M.W.D₂.Φ m₂)
    (hb : M.W.F.bearer m₂ = E.upd j (M.W.F.bearer Y.2)) (hr : M.W.F.ref m₂ = M.W.F.ref Y.2)
    (hbz : M.W.F.bearer Z.2 = E.upd j (M.W.F.bearer Y.2)) :
    Ev2Join M.conn.dyn M.conn.SEv M.conn.key a (cPair (common w₁ w₂)) b (MOp.pass j) (MOp.shared o)
      (cPair (common v₁ v₂)) X Y (Y.1, m₂) Z U := by
  obtain ⟨hY, hZ⟩ := parts_junction_formed F P hz
  exact (idleFirst_join_iff F).2 ⟨P, idleFirst_at hE hop hY hZ hg hm hb hr hbz⟩

/-- **Shared operation first, end-to-end from the component laws.**  As above, with a NAMED formed
passive present `n₂` carrying the ORIGINAL bearer at the newly supplied reference and the edit's guard
read at that reference.  The assembled history passes through the intermediate `(Z.1, n₂)`. -/
theorem assemble_sharedFirst_of_law (hE : M.EditLaw E) (F : Frame a b w₁ w₂ v₁ v₂)
    (P : Parts M.conn a b w₁ w₂ v₁ v₂ X Y Z U)
    (hz : M.W.rin (M.W.π₂ Z.2) = M.W.out (M.W.π₁ Z.1)) (hop : M.W.Op o Y.1 Z.1) {n₂ : V₂}
    (hn : M.W.D₂.Φ n₂) (hb : M.W.F.bearer n₂ = M.W.F.bearer Y.2)
    (hr : M.W.F.ref n₂ = M.W.sup Z.1) (hg : E.guard j (M.W.F.bearer Y.2) (M.W.sup Z.1))
    (hbz : M.W.F.bearer Z.2 = E.upd j (M.W.F.bearer Y.2)) :
    Ev2Join M.conn.dyn M.conn.SEv M.conn.key a (cPair (common w₁ w₂)) b (MOp.shared o) (MOp.pass j)
      (cPair (common v₁ v₂)) X Y (Z.1, n₂) Z U := by
  obtain ⟨hY, hZ⟩ := parts_junction_formed F P hz
  exact (sharedFirst_join_iff F).2 ⟨P, sharedFirst_at hE hop hY hZ hn hb hr hg hbz⟩

/-- With positive spans on both sides the two start conditions follow from the connector premises:
the component data from the four realizations and the two connector premises alone. -/
theorem parts_of_pos (F : Frame a b w₁ w₂ v₁ v₂) (hab : a < b) (hbc : b < endT b v₁)
    (r₁ : Realizes M.W.D₁ M.W.π₁ (pieces a w₁) X.1 Y.1)
    (r₂ : Realizes M.W.D₂ M.W.π₂ (pieces a w₂) X.2 Y.2)
    (s₁ : Realizes M.W.D₁ M.W.π₁ (pieces b v₁) Z.1 U.1)
    (s₂ : Realizes M.W.D₂ M.W.π₂ (pieces b v₂) Z.2 U.2)
    (hC : PCompat M.conn.C a w₁ w₂) (hC' : PCompat M.conn.C b v₁ v₂) :
    Parts M.conn a b w₁ w₂ v₁ v₂ X Y Z U ∧ M.W.rin (M.W.π₂ Z.2) = M.W.out (M.W.π₁ Z.1) := by
  have hx : M.conn.C (M.W.π₁ X.1) (M.W.π₂ X.2) :=
    start_compat_of_pos hC (by rw [F.end_pre₁]; exact hab) (by rw [F.end_pre₂]; exact hab) r₁ r₂
  have hz : M.conn.C (M.W.π₁ Z.1) (M.W.π₂ Z.2) :=
    start_compat_of_pos hC' hbc (by rw [← F.end_post]; exact hbc) s₁ s₂
  exact ⟨⟨r₁, r₂, s₁, s₂, hC, hC', hx⟩, hz⟩

end MixedPair

end

end ASIMath.Dynamics.TwoEvent
