import ASIDyn.Dynamics01.Math.SharedEvent
import ASIDyn.Dynamics02.Math.Assemble
import ASIDyn.Dynamics04.Math.Recut

/-!
# ASIDyn.Dynamics04.Math.Assemble — four independently cut component words around one shared event

STATUS: Private candidate of the isolated ASI extension (Dynamics04; not accepted, not promoted; Cascade
unchanged).  Real time.  A connected pair `S : Conn V₁ V₂ K₁ K₂ O` of Dynamics01 (two dynamics, two keys,
a connector read on the keys, typed participation) and, for the component-law corollary, a one-way pair
`W : OneWay …`.  Namespace `ASIMath.Dynamics.EventAssembly`.

## Setting

Four event-free component words: `w₁`, `w₂` read from `a` (before the event) and `v₁`, `v₂` read from `b`
(after it).  `Frame a b w₁ w₂ v₁ v₂` collects the cut hypotheses: on each side both words have strictly
increasing cuts and the same end; the first block ends at `b`.  The two sides are cut independently of
each other and the two components independently on each side.  The common cells are derived separately on
each side by Dynamics02's `common`: `cPair (common w₁ w₂)` and `cPair (common v₁ v₂)`.

`Parts S a b w₁ w₂ v₁ v₂ X Y Z U` collects the component data at four joint presents: each component
realizes its word before the event from its part of `X` to its part of `Y`, and after the event from its
part of `Z` to its part of `U`; the pointwise connector premise `PCompat` holds on EACH block separately;
the start `X` is connected.  `Parts` says nothing relating `Y` to `Z`.

## Results

* `block_iff_pair`, `carries_withEv`, `realizes_pieces_withEv` (**bridge at the event-free layer**): an
  event-free presentation does not read the event relation, so a block is realized in the shared-event
  dynamics `S.dyn` exactly when it is in the inherited `pairDyn`.  This is what lets Dynamics02's
  unlabelled `common_assemble` / `common_recover` be used inside a labelled history.
* `block_assemble`, `block_recover`, `block_iff`: one block, both directions.
* `refines_cover`, `pcompat_coarsen`, `pcompat_refines_iff`: the connector premise is a property of the two
  words alone and is invariant under subdivision of either, in both directions.
* `assemble` (**Target A, typed-witness interface**): `Frame`, `Parts` and ONE typed shared event
  `S.SEv o Y Z` at the actual pre- and post-event presents give the `EvJoin` of the two derived joint
  words through the same four presents.  `assemble_word`, `assemble_run`: the labelled realization with one
  `OpPiece.evt` at `b`, and the timed joint run over the whole span.
* `recover`, `assemble_iff` (**inverse projection**): the `EvJoin` of the derived joint words gives back
  the four ORIGINAL component realizations between the components of the same four presents, both
  connector premises, the connected start and the typed event.  Together: an equivalence.
  `recover_word` starts from the labelled realization.
* `assemble_carriers` (**named-witness route**): with named witnesses of the four words, one joint
  behaviour per block, whose components agree with every supplied witness on that witness's own original
  cell; the event relates the first behaviour at `b` — the actual end of the first block — to the second
  behaviour at `b` — the actual start of the second.
* `sev_of_op`, `assemble_of_op`, `assemble_of_op_iff` (**end-to-end from the component law**, one-way
  pair): the typed event is obtained from the initiator's local operation between ITS actual presents,
  the passive bearer kept between the passive part's actual presents, and the connector at the
  post-event start.  `assemble_of_op_pos`: with positive spans on both sides the two start conditions
  follow from the connector premises.

What is NOT available without the typed event: `Parts` relates nothing at `Y` to anything at `Z`, so it
does not in general give `S.SEv o Y Z`.  One checked instance, at a key that hides the passive range, where the
component data hold, the readings match the witnessed ones and no typed event exists from the actual
pre-event present at all: `ASIDyn.Dynamics04.Interp.HiddenGuard`.  No equality of the readouts before and
after the event is required or implied, and the two blocks are never glued into one event-free segment.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.EventAssembly

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision

noncomputable section

/-! ## Event-free presentations do not read the event relation -/

section WithEv

variable {V K : Type} {D : Dyn ℝ V} {π : V → K} {E : V → V → Prop}
  {hE : ∀ x y, E x y → D.Φ x ∧ D.Φ y}

/-- A realization of event-free pieces is the same in `D` and in `D` with another event relation. -/
theorem realizes_pieces_withEv : ∀ (w : SegWord K) (a : ℝ) (x y : V),
    Realizes (withEv D E hE) π (pieces a w) x y ↔ Realizes D π (pieces a w) x y
  | [], _, _, _ => Iff.rfl
  | (b, q) :: w, a, x, y => by
      constructor
      · intro h
        have h' : Realizes (withEv D E hE) π (KPiece.seg a b q :: pieces b w) x y := h
        obtain ⟨p, hab, hp, hpa, hag, hR⟩ := h'
        exact ⟨p, hab, hp, hpa, hag, (realizes_pieces_withEv w b (p b) y).1 hR⟩
      · intro h
        have h' : Realizes D π (KPiece.seg a b q :: pieces b w) x y := h
        obtain ⟨p, hab, hp, hpa, hag, hR⟩ := h'
        exact ⟨p, hab, hp, hpa, hag, (realizes_pieces_withEv w b (p b) y).2 hR⟩

/-- A carrier of an event-free word is the same in `D` and in `D` with another event relation. -/
theorem carries_withEv {g : ℝ → V} : ∀ (w : SegWord K) (a : ℝ),
    Carries (withEv D E hE) π g a w ↔ Carries D π g a w
  | [], _ => Iff.rfl
  | (_, _) :: w, _ =>
      ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, (carries_withEv w _).1 h.2.2.2⟩,
        fun h => ⟨h.1, h.2.1, h.2.2.1, (carries_withEv w _).2 h.2.2.2⟩⟩

end WithEv

/-! ## The cut frame and the component data -/

section Data

variable {V₁ V₂ K₁ K₂ O : Type}

/-- **The cut hypotheses.**  Before the event both component words have strictly increasing cuts from `a`
and end at `b`; after it both have strictly increasing cuts from `b` and a common end. -/
structure Frame (a b : ℝ) (w₁ : SegWord K₁) (w₂ : SegWord K₂) (v₁ : SegWord K₁) (v₂ : SegWord K₂) :
    Prop where
  asc_pre₁ : Asc a w₁
  asc_pre₂ : Asc a w₂
  end_pre₁ : endT a w₁ = b
  end_pre₂ : endT a w₂ = b
  asc_post₁ : Asc b v₁
  asc_post₂ : Asc b v₂
  end_post : endT b v₁ = endT b v₂

namespace Frame

variable {a b : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} {v₁ : SegWord K₁} {v₂ : SegWord K₂}

theorem end_pre (F : Frame a b w₁ w₂ v₁ v₂) : endT a w₁ = endT a w₂ :=
  F.end_pre₁.trans F.end_pre₂.symm

/-- The derived joint word before the event ends at the event time. -/
theorem end_joint_pre (F : Frame a b w₁ w₂ v₁ v₂) : endT a (cPair (common w₁ w₂)) = b :=
  (common_endT F.asc_pre₁ F.asc_pre₂ F.end_pre).2.2.trans F.end_pre₁

/-- The derived joint word after the event ends where the component words end. -/
theorem end_joint_post (F : Frame a b w₁ w₂ v₁ v₂) :
    endT b (cPair (common v₁ v₂)) = endT b v₁ :=
  (common_endT F.asc_post₁ F.asc_post₂ F.end_post).2.2

/-- The derived joint words have strictly increasing cuts. -/
theorem asc_joint (F : Frame a b w₁ w₂ v₁ v₂) :
    Asc a (cPair (common w₁ w₂)) ∧ Asc b (cPair (common v₁ v₂)) :=
  ⟨(common_asc F.asc_pre₁ F.asc_pre₂).2.2, (common_asc F.asc_post₁ F.asc_post₂).2.2⟩

end Frame

/-- **The component data at four joint presents.**  Each component realizes its own word on each side;
the connector premise holds on each block separately; the start is connected.  Nothing relates `Y` to
`Z`. -/
structure Parts (S : Conn V₁ V₂ K₁ K₂ O) (a b : ℝ) (w₁ : SegWord K₁) (w₂ : SegWord K₂)
    (v₁ : SegWord K₁) (v₂ : SegWord K₂) (X Y Z U : V₁ × V₂) : Prop where
  pre₁ : Realizes S.D₁ S.π₁ (pieces a w₁) X.1 Y.1
  pre₂ : Realizes S.D₂ S.π₂ (pieces a w₂) X.2 Y.2
  post₁ : Realizes S.D₁ S.π₁ (pieces b v₁) Z.1 U.1
  post₂ : Realizes S.D₂ S.π₂ (pieces b v₂) Z.2 U.2
  compat_pre : PCompat S.C a w₁ w₂
  compat_post : PCompat S.C b v₁ v₂
  start : S.C (S.π₁ X.1) (S.π₂ X.2)

/-- With positive span, two realized words satisfying the connector premise start connected. -/
theorem start_compat_of_pos {C : K₁ → K₂ → Prop} {D₁ : Dyn ℝ V₁} {D₂ : Dyn ℝ V₂} {π₁ : V₁ → K₁}
    {π₂ : V₂ → K₂} {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} (hC : PCompat C a w₁ w₂)
    (hpos₁ : a < endT a w₁) (hpos₂ : a < endT a w₂) {x₁ y₁ : V₁} {x₂ y₂ : V₂}
    (r₁ : Realizes D₁ π₁ (pieces a w₁) x₁ y₁) (r₂ : Realizes D₂ π₂ (pieces a w₂) x₂ y₂) :
    C (π₁ x₁) (π₂ x₂) := by
  cases w₁ with
  | nil => exact absurd hpos₁ (lt_irrefl a)
  | cons c₁ w₁ =>
    cases w₂ with
    | nil => exact absurd hpos₂ (lt_irrefl a)
    | cons c₂ w₂ =>
      obtain ⟨b₁, q₁⟩ := c₁
      obtain ⟨b₂, q₂⟩ := c₂
      exact pcompat_start hC r₁ r₂

/-- Every instant of a cell of a word lies in a cell of each of its subdivisions, with the same profile
value there.  (Combinatorics of `Refines` alone; adapted from the reviewer's probe `P03`.) -/
theorem refines_cover {K : Type} {a : ℝ} {w' w : SegWord K} (h : Refines a w' w) :
    ∀ {s e : ℝ} {q : ℝ → K} {t : ℝ}, Cell a w s e q → s ≤ t → t ≤ e →
      ∃ s' e' q', Cell a w' s' e' q' ∧ s' ≤ t ∧ t ≤ e' ∧ q' t = q t := by
  induction h with
  | nil a => exact fun hc => False.elim hc
  | @last a b q q' w' w hq _ ih =>
      intro s e r t hc h1 h2
      rcases hc with ⟨rfl, rfl, rfl⟩ | hc
      · exact ⟨_, _, q', Or.inl ⟨rfl, rfl, rfl⟩, h1, h2, hq t h1 h2⟩
      · obtain ⟨s', e', r', hc', k1, k2, k3⟩ := ih hc h1 h2
        exact ⟨s', e', r', Or.inr hc', k1, k2, k3⟩
  | @cut a c b q q' w' w hac hcb hq _ ih =>
      intro s e r t hc h1 h2
      rcases hc with ⟨rfl, rfl, rfl⟩ | hc
      · by_cases ht : t ≤ c
        · exact ⟨_, _, q', Or.inl ⟨rfl, rfl, rfl⟩, h1, ht, hq t h1 ht⟩
        · obtain ⟨s', e', r', hc', k1, k2, k3⟩ :=
            ih (s := c) (e := e) (q := r) (t := t) (Or.inl ⟨rfl, rfl, rfl⟩)
              (le_of_lt (not_le.mp ht)) h2
          exact ⟨s', e', r', Or.inr hc', k1, k2, k3⟩
      · obtain ⟨s', e', r', hc', k1, k2, k3⟩ := ih (Or.inr hc) h1 h2
        exact ⟨s', e', r', Or.inr hc', k1, k2, k3⟩

/-- **The connector premise passes back from subdivisions.**  It is a property of the two words alone: no
realization, no strictness of cuts and no end hypothesis is used.  (The other direction is Dynamics02's
`pcompat_refines`.) -/
theorem pcompat_coarsen {C : K₁ → K₂ → Prop} {a : ℝ} {w₁' w₁ : SegWord K₁} {w₂' w₂ : SegWord K₂}
    (r₁ : Refines a w₁' w₁) (r₂ : Refines a w₂' w₂) (hC : PCompat C a w₁' w₂') :
    PCompat C a w₁ w₂ := by
  intro s₁ e₁ q₁ s₂ e₂ q₂ c₁ c₂ t h1 h2 h3 h4
  obtain ⟨s₁', e₁', q₁', c₁', l1, l2, g1⟩ := refines_cover r₁ c₁ h1 h2
  obtain ⟨s₂', e₂', q₂', c₂', m1, m2, g2⟩ := refines_cover r₂ c₂ h3 h4
  rw [← g1, ← g2]
  exact hC c₁' c₂' t l1 l2 m1 m2

/-- **The connector premise is invariant under subdivision of either word.** -/
theorem pcompat_refines_iff {C : K₁ → K₂ → Prop} {a : ℝ} {w₁' w₁ : SegWord K₁} {w₂' w₂ : SegWord K₂}
    (r₁ : Refines a w₁' w₁) (r₂ : Refines a w₂' w₂) :
    PCompat C a w₁' w₂' ↔ PCompat C a w₁ w₂ :=
  ⟨pcompat_coarsen r₁ r₂, fun h => pcompat_refines h r₁ r₂⟩

end Data

/-! ## One block -/

section Block

variable {V₁ V₂ K₁ K₂ O : Type} (S : Conn V₁ V₂ K₁ K₂ O)

/-- **The bridge at the event-free layer.**  A block is realized in the shared-event dynamics exactly
when it is realized in the inherited idle-partner `pairDyn`: neither reads an event. -/
theorem block_iff_pair (w : SegWord (K₁ × K₂)) (a : ℝ) (X Y : V₁ × V₂) :
    Realizes S.dyn S.key (pieces a w) X Y ↔
      Realizes (pairDyn S.D₁ S.D₂ S.π₁ S.π₂ S.C) (pairKey S.π₁ S.π₂) (pieces a w) X Y :=
  realizes_pieces_withEv (D := S.pair) w a X Y

/-- The same for carriers. -/
theorem block_carries_iff_pair (g : ℝ → V₁ × V₂) (w : SegWord (K₁ × K₂)) (a : ℝ) :
    Carries S.dyn S.key g a w ↔
      Carries (pairDyn S.D₁ S.D₂ S.π₁ S.π₂ S.C) (pairKey S.π₁ S.π₂) g a w :=
  carries_withEv (D := S.pair) w a

variable {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} {X Y : V₁ × V₂}

/-- **One block assembled** on its derived common cells, between the supplied presents. -/
theorem block_assemble (h₁ : Asc a w₁) (h₂ : Asc a w₂) (he : endT a w₁ = endT a w₂)
    (r₁ : Realizes S.D₁ S.π₁ (pieces a w₁) X.1 Y.1) (r₂ : Realizes S.D₂ S.π₂ (pieces a w₂) X.2 Y.2)
    (hC : PCompat S.C a w₁ w₂) (hx : S.C (S.π₁ X.1) (S.π₂ X.2)) :
    Realizes S.dyn S.key (pieces a (cPair (common w₁ w₂))) X Y :=
  (block_iff_pair S _ a X Y).2 (common_assemble h₁ h₂ he r₁ r₂ hC hx).2.2.2.2.1

/-- **One block recovered**: the two original component presentations between the components of the
same presents, the connector premise, and the connected start. -/
theorem block_recover (h₁ : Asc a w₁) (h₂ : Asc a w₂) (he : endT a w₁ = endT a w₂)
    (h : Realizes S.dyn S.key (pieces a (cPair (common w₁ w₂))) X Y) :
    Realizes S.D₁ S.π₁ (pieces a w₁) X.1 Y.1 ∧ Realizes S.D₂ S.π₂ (pieces a w₂) X.2 Y.2 ∧
      PCompat S.C a w₁ w₂ ∧ S.C (S.π₁ X.1) (S.π₂ X.2) := by
  have h' := (block_iff_pair S _ a X Y).1 h
  have hP : PCompat S.C a w₁ w₂ := pcompat_of_joint h₁ h₂ he h'
  have hX : S.C (S.π₁ X.1) (S.π₂ X.2) := (Realizes.valid_start h').2.2
  obtain ⟨g, hc, rfl, rfl⟩ := realizes_carrier h'
  obtain ⟨-, -, k₁, k₂⟩ := common_recover h₁ h₂ he hc
  exact ⟨k₁, k₂, hP, hX⟩

/-- **One block, both directions.** -/
theorem block_iff (h₁ : Asc a w₁) (h₂ : Asc a w₂) (he : endT a w₁ = endT a w₂) :
    Realizes S.dyn S.key (pieces a (cPair (common w₁ w₂))) X Y ↔
      Realizes S.D₁ S.π₁ (pieces a w₁) X.1 Y.1 ∧ Realizes S.D₂ S.π₂ (pieces a w₂) X.2 Y.2 ∧
        PCompat S.C a w₁ w₂ ∧ S.C (S.π₁ X.1) (S.π₂ X.2) :=
  ⟨block_recover S h₁ h₂ he, fun h => block_assemble S h₁ h₂ he h.1 h.2.1 h.2.2.1 h.2.2.2⟩

end Block

/-! ## Target A: the event between the two derived blocks -/

section Event

variable {V₁ V₂ K₁ K₂ O : Type} {S : Conn V₁ V₂ K₁ K₂ O}
variable {a b : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} {v₁ : SegWord K₁} {v₂ : SegWord K₂} {o : O}
variable {X Y Z U : V₁ × V₂}

/-- **Assembly across one shared event.**  The four component presentations, the connector premise on
each block, a connected start and ONE typed shared event at the actual pre- and post-event presents `Y`,
`Z` give the two derived joint blocks joined by that event, through the same four presents. -/
theorem assemble (F : Frame a b w₁ w₂ v₁ v₂) (P : Parts S a b w₁ w₂ v₁ v₂ X Y Z U)
    (hE : S.SEv o Y Z) :
    EvJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o (cPair (common v₁ v₂)) X Y Z U :=
  ⟨block_assemble S F.asc_pre₁ F.asc_pre₂ F.end_pre P.pre₁ P.pre₂ P.compat_pre P.start, hE,
    block_assemble S F.asc_post₁ F.asc_post₂ F.end_post P.post₁ P.post₂ P.compat_post hE.post.2.2⟩

/-- **The inverse projection.**  The joined derived blocks give back the four ORIGINAL component
presentations between the components of the same four presents, both connector premises, the connected
start, and the typed event. -/
theorem recover (F : Frame a b w₁ w₂ v₁ v₂)
    (h : EvJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o (cPair (common v₁ v₂)) X Y Z U) :
    Parts S a b w₁ w₂ v₁ v₂ X Y Z U ∧ S.SEv o Y Z := by
  obtain ⟨p₁, p₂, hP, hx⟩ := block_recover S F.asc_pre₁ F.asc_pre₂ F.end_pre h.pre
  obtain ⟨q₁, q₂, hQ, -⟩ := block_recover S F.asc_post₁ F.asc_post₂ F.end_post h.post
  exact ⟨⟨p₁, p₂, q₁, q₂, hP, hQ, hx⟩, h.ev⟩

/-- **Assembly and projection are inverse**: at fixed four presents, the joined derived blocks exist
exactly when the component data and the typed event do. -/
theorem assemble_iff (F : Frame a b w₁ w₂ v₁ v₂) :
    EvJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o (cPair (common v₁ v₂)) X Y Z U ↔
      Parts S a b w₁ w₂ v₁ v₂ X Y Z U ∧ S.SEv o Y Z :=
  ⟨recover F, fun h => assemble F h.1 h.2⟩

/-- The participation of each part at the actual event presents, read off a joined history. -/
theorem recover_participation
    (h : EvJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o (cPair (common v₁ v₂)) X Y Z U) :
    S.A₁ o Y.1 Z.1 ∧ S.A₂ o Y.2 Z.2 ∧ S.Φ Y ∧ S.Φ Z :=
  h.ev

/-- **The labelled history**: one `OpPiece.evt` at `b` of the operation `o`, recording the retained
values of the actual event presents, between the derived cells of the two blocks. -/
theorem assemble_word (F : Frame a b w₁ w₂ v₁ v₂) (P : Parts S a b w₁ w₂ v₁ v₂ X Y Z U)
    (hE : S.SEv o Y Z) :
    OpRealizes S.dyn S.SEv S.key
      (blockWord a (cPair (common w₁ w₂)) b o (S.key Y) (S.key Z) (cPair (common v₁ v₂))) X U :=
  (assemble F P hE).realizes

/-- The erased pieces of that word are chained in time from `a` to the common end of `v₁`, `v₂`. -/
theorem assemble_chain (F : Frame a b w₁ w₂ v₁ v₂) (o : O) (k l : K₁ × K₂) :
    KChain a ((blockWord a (cPair (common w₁ w₂)) b o k l (cPair (common v₁ v₂))).map OpPiece.forget)
      (endT b v₁) := by
  have h := blockWord_chain F.end_joint_pre o k l (cPair (common v₁ v₂))
  rw [F.end_joint_post] at h
  exact h

/-- **The timed joint run** over the whole span, by erasure and the time chain. -/
theorem assemble_run (F : Frame a b w₁ w₂ v₁ v₂) (P : Parts S a b w₁ w₂ v₁ v₂ X Y Z U)
    (hE : S.SEv o Y Z) : Run S.dyn a (endT b v₁) X U := by
  have r := (assemble F P hE).run S.labels F.end_joint_pre
  rw [F.end_joint_post] at r
  exact r

/-- **Recovery from the labelled realization.**  A labelled realization of the word on the derived cells
passes through event presents `Y`, `Z` with the recorded readouts, at which the typed event holds and
between whose components the four original words are realized. -/
theorem recover_word (F : Frame a b w₁ w₂ v₁ v₂) {k l : K₁ × K₂} {X U : V₁ × V₂}
    (h : OpRealizes S.dyn S.SEv S.key
      (blockWord a (cPair (common w₁ w₂)) b o k l (cPair (common v₁ v₂))) X U) :
    ∃ Y Z : V₁ × V₂, Parts S a b w₁ w₂ v₁ v₂ X Y Z U ∧ S.SEv o Y Z ∧ S.key Y = k ∧ S.key Z = l := by
  obtain ⟨Y, Z, hJ, hk, hl⟩ := evJoin_of_realizes S.labels h
  obtain ⟨P, hE⟩ := recover F hJ
  exact ⟨Y, Z, P, hE, hk, hl⟩

/-- **The named-witness route.**  With named witnesses of the four component words there is one joint
behaviour per block, `t ↦ (g₁ t, g₂ t)` before and `t ↦ (k₁ t, k₂ t)` after, such that each component
agrees with every supplied witness on that witness's own original cell (`WAgree`); the four presents are
the supplied ones; and the typed event relates the first behaviour at `b` — the actual end of the first
block, because the first derived word ends at `b` (`Frame.end_joint_pre`) — to the second behaviour at
`b` — the actual start of the second. -/
theorem assemble_carriers (F : Frame a b w₁ w₂ v₁ v₂) {ps₁ qs₁ : List (ℝ → V₁)}
    {ps₂ qs₂ : List (ℝ → V₂)}
    (r₁ : WReal S.D₁ S.π₁ a w₁ ps₁ X.1 Y.1) (r₂ : WReal S.D₂ S.π₂ a w₂ ps₂ X.2 Y.2)
    (s₁ : WReal S.D₁ S.π₁ b v₁ qs₁ Z.1 U.1) (s₂ : WReal S.D₂ S.π₂ b v₂ qs₂ Z.2 U.2)
    (hC : PCompat S.C a w₁ w₂) (hC' : PCompat S.C b v₁ v₂) (hx : S.C (S.π₁ X.1) (S.π₂ X.2))
    (hE : S.SEv o Y Z) :
    ∃ (g₁ : ℝ → V₁) (g₂ : ℝ → V₂) (k₁ : ℝ → V₁) (k₂ : ℝ → V₂),
      (WAgree g₁ a w₁ ps₁ ∧ WAgree g₂ a w₂ ps₂ ∧ WAgree k₁ b v₁ qs₁ ∧ WAgree k₂ b v₂ qs₂) ∧
      ((g₁ a, g₂ a) = X ∧ (g₁ b, g₂ b) = Y ∧ (k₁ b, k₂ b) = Z ∧
        (k₁ (endT b v₁), k₂ (endT b v₁)) = U) ∧
      EvCarry S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o (cPair (common v₁ v₂))
        (fun t => (g₁ t, g₂ t)) (fun t => (k₁ t, k₂ t)) := by
  obtain ⟨g₁, g₂, wa₁, wa₂, e₁, e₂, f₁, f₂, -, -, cJ⟩ :=
    common_joint_carrier F.asc_pre₁ F.asc_pre₂ F.end_pre r₁ r₂ hC hx
  obtain ⟨k₁, k₂, wb₁, wb₂, e₁', e₂', f₁', f₂', -, -, cJ'⟩ :=
    common_joint_carrier F.asc_post₁ F.asc_post₂ F.end_post s₁ s₂ hC' hE.post.2.2
  rw [F.end_pre₁] at f₁
  rw [F.end_pre₂] at f₂
  rw [← F.end_post] at f₂'
  have hY : (g₁ b, g₂ b) = Y := Prod.ext f₁ f₂
  have hZ : (k₁ b, k₂ b) = Z := Prod.ext e₁' e₂'
  refine ⟨g₁, g₂, k₁, k₂, ⟨wa₁, wa₂, wb₁, wb₂⟩, ⟨Prod.ext e₁ e₂, hY, hZ, Prod.ext f₁' f₂'⟩,
    ⟨(block_carries_iff_pair S _ _ a).2 cJ, ?_, (block_carries_iff_pair S _ _ b).2 cJ'⟩⟩
  show S.SEv o (g₁ b, g₂ b) (k₁ b, k₂ b)
  rw [hY, hZ]
  exact hE

end Event

/-! ## End-to-end from the component law of a one-way pair -/

section OneWayLaw

variable {V₁ V₂ K₁ K₂ O B R : Type} (W : OneWay V₁ V₂ K₁ K₂ O B R)
variable {a b : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} {v₁ : SegWord K₁} {v₂ : SegWord K₂} {o : O}
variable {X Y Z U : V₁ × V₂}

/-- **The typed event from the component law.**  The initiator's local operation between ITS actual
pre- and post-event presents, the passive bearer kept between the passive part's actual presents, and the
connector at the post-event start give the shared event at `Y`, `Z`.  The passive formation before and
after and the connector before come from the realized blocks. -/
theorem sev_of_op (F : Frame a b w₁ w₂ v₁ v₂) (P : Parts W.conn a b w₁ w₂ v₁ v₂ X Y Z U)
    (hz : W.rin (W.π₂ Z.2) = W.out (W.π₁ Z.1)) (hop : W.Op o Y.1 Z.1)
    (hbear : W.F.bearer Z.2 = W.F.bearer Y.2) : W.conn.SEv o Y Z := by
  have hpre : Realizes W.conn.dyn W.conn.key (pieces a (cPair (common w₁ w₂))) X Y :=
    block_assemble W.conn F.asc_pre₁ F.asc_pre₂ F.end_pre P.pre₁ P.pre₂ P.compat_pre P.start
  have hY : W.conn.Φ Y := Realizes.valid_end hpre
  have hZ₂ : W.D₂.Φ Z.2 := Realizes.valid_start P.post₂
  exact (W.sev_iff o Y Z).2
    ⟨hop, ⟨hY.2.1, hZ₂, hbear⟩, W.Φ_ref hY, (W.rin_ref Z.2).symm.trans hz⟩

/-- **Assembly from the component law.** -/
theorem assemble_of_op (F : Frame a b w₁ w₂ v₁ v₂) (P : Parts W.conn a b w₁ w₂ v₁ v₂ X Y Z U)
    (hz : W.rin (W.π₂ Z.2) = W.out (W.π₁ Z.1)) (hop : W.Op o Y.1 Z.1)
    (hbear : W.F.bearer Z.2 = W.F.bearer Y.2) :
    EvJoin W.conn.dyn W.conn.SEv W.conn.key a (cPair (common w₁ w₂)) b o (cPair (common v₁ v₂))
      X Y Z U :=
  assemble F P (sev_of_op W F P hz hop hbear)

/-- **The joined history in component terms, both directions.**  At fixed four presents the joined
derived blocks exist exactly when: the four component presentations and both connector premises hold with
a connected start; the post-event start is connected; the initiator's operation relates its actual
presents; and the passive bearer is kept. -/
theorem assemble_of_op_iff (F : Frame a b w₁ w₂ v₁ v₂) :
    EvJoin W.conn.dyn W.conn.SEv W.conn.key a (cPair (common w₁ w₂)) b o (cPair (common v₁ v₂))
        X Y Z U ↔
      Parts W.conn a b w₁ w₂ v₁ v₂ X Y Z U ∧ W.rin (W.π₂ Z.2) = W.out (W.π₁ Z.1) ∧
        W.Op o Y.1 Z.1 ∧ W.F.bearer Z.2 = W.F.bearer Y.2 := by
  constructor
  · intro h
    obtain ⟨P, hE⟩ := recover F h
    exact ⟨P, hE.post.2.2, hE.1, W.sev_bearer hE⟩
  · rintro ⟨P, hz, hop, hbear⟩
    exact assemble_of_op W F P hz hop hbear

/-- **Positive spans on both sides: the start conditions follow from the connector premises.**  From the
four component realizations, the connector premise on each block, the initiator's operation and the kept
passive bearer: the component data, the typed event, and the joined derived blocks. -/
theorem assemble_of_op_pos (F : Frame a b w₁ w₂ v₁ v₂) (hab : a < b) (hbc : b < endT b v₁)
    (r₁ : Realizes W.D₁ W.π₁ (pieces a w₁) X.1 Y.1) (r₂ : Realizes W.D₂ W.π₂ (pieces a w₂) X.2 Y.2)
    (s₁ : Realizes W.D₁ W.π₁ (pieces b v₁) Z.1 U.1) (s₂ : Realizes W.D₂ W.π₂ (pieces b v₂) Z.2 U.2)
    (hC : PCompat W.conn.C a w₁ w₂) (hC' : PCompat W.conn.C b v₁ v₂) (hop : W.Op o Y.1 Z.1)
    (hbear : W.F.bearer Z.2 = W.F.bearer Y.2) :
    Parts W.conn a b w₁ w₂ v₁ v₂ X Y Z U ∧ W.conn.SEv o Y Z ∧
      EvJoin W.conn.dyn W.conn.SEv W.conn.key a (cPair (common w₁ w₂)) b o (cPair (common v₁ v₂))
        X Y Z U := by
  have hx : W.conn.C (W.π₁ X.1) (W.π₂ X.2) :=
    start_compat_of_pos hC (by rw [F.end_pre₁]; exact hab) (by rw [F.end_pre₂]; exact hab) r₁ r₂
  have hz : W.conn.C (W.π₁ Z.1) (W.π₂ Z.2) :=
    start_compat_of_pos hC' hbc (by rw [← F.end_post]; exact hbc) s₁ s₂
  have P : Parts W.conn a b w₁ w₂ v₁ v₂ X Y Z U := ⟨r₁, r₂, s₁, s₂, hC, hC', hx⟩
  have hE := sev_of_op W F P hz hop hbear
  exact ⟨P, hE, assemble F P hE⟩

end OneWayLaw

end

end ASIMath.Dynamics.EventAssembly
