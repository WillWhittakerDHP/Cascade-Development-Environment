import ASIDyn.Dynamics01.Math.SharedEvent
import ASIDyn.Dynamics03.Math.Relabel

/-!
# ASIDyn.Dynamics03.Math.Mixed — shared operations and idle-partner operations on one connected pair

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics03 construction.  Real time.  Generic over an initiating part, a passive part, their retained keys, a
one-way connector and three operation types.  No physics.  Depends on the layout-corrected Dynamics01 leaves.

## The gap this file addresses

Dynamics01 gave two separate dynamics on the same formed joint presents and the same joint interval law:

* `OneWay.conn.dyn` — ONLY shared events: the initiator's typed operation with the passive part re-formed on its
  kept bearer (`OneWay.event_has_op`);
* `pairDyn` (`idleConn`, `idle_dyn_eq`) — ONLY idle-partner events: one part makes an event of its own and the other
  keeps its ENTIRE present.

A history in which a part is edited on its own and, at another event, both parts take part, is a history of
neither.  Dynamics01's account named this as work not done.

## The construction

* `MOp O I J` — one operation type with three kinds of operation: `shared o`, `init i` (the initiating part acts
  alone), `pass j` (the passive part acts alone).  `MOp.who : MOp → Who` is the participation datum: `both`,
  `initOnly`, `passOnly`.
* `Mixed` — a `OneWay` (`W`) together with typed local operations `L₁ i` of the initiating part and `L₂ j` of the
  passive part, each an event of that part's own dynamics.
* `Mixed.conn : Conn … (MOp O I J)` — ONE connected pair on `W`'s members, keys and connector.  Participation by
  kind: `shared o` — `W.Op o` and passive re-formation; `init i` — `L₁ i` and the passive present kept (`idle`);
  `pass j` — the initiating present kept and `L₂ j`.  Its event relation `M.conn.SEv` is the typed joint event
  relation, and `M.conn.dyn` the mixed dynamics.

## Results

Same presents, same interval law.
* `conn_Φ`, `dyn_L`, `dyn_L_pair`: formation and the segment law of the mixed dynamics are those of
  `W.conn.dyn`, hence literally `pairL` (by `rfl`).

Branch recovery, by checked maps.
* `sev_shared` : the `shared o` branch IS `W.conn.SEv o` (`Iff.rfl`).
* `sev_init_iff`, `sev_pass_iff` : the idle branches unfolded.  `sev_init_idle`, `sev_pass_idle` map them to
  Dynamics01's `idleConn` branches `Side.left`, `Side.right`; `idle_left_sev`, `idle_right_sev` map back when the
  typed local operations cover the member's events.
* `E_iff`, `E_sub`, `E_of_shared`, `E_of_pair`; `OneWay.unionDyn`, **`dyn_eq_union`**: under coverage the mixed
  dynamics IS the union of the shared-event dynamics and the inherited `pairDyn` (equal as dynamics).
* `alone`, `aloneOp`, `toSide`: the idle-partner family as a `Conn` of its own with typed labels; `alone_sev_iff`,
  `alone_sev_idle`.
* Histories: `realizes_of_shared` / `shared_of_realizes` (a shared word of Dynamics01 is a mixed word and back, through
  the same presents); `realizes_of_alone` / `alone_of_realizes`; `alone_realizes_pair` (an idle-partner word erases to
  an inherited `Realizes` of `pairDyn`); `run_of_shared`, `run_of_pair`.

Participation.
* `sev_init_keeps`, `sev_pass_keeps`: an idle-partner step keeps the other part's ENTIRE present.
  `sev_shared_bearer`: a shared step keeps the passive bearer.  `sev_pass_sup`, `not_pass_of_sup_ne`,
  `shared_not_init`: a shared step that changes the supplied value is not an idle-partner step of either kind
  between the same presents.
* `shared_as_init`: a shared step that leaves the supplied value unchanged can, under determinate passive formation,
  be the same pair of presents as an `init` step.  So the participation datum is RECORDED by the label; it is not
  in general a function of the two presents.
* `who_passOnly_keeps`, `who_initOnly_keeps`, `who_both_shared`: the participation datum `MOp.who` read against
  the event law.  `who` is a function of the label; these lemmas are what ties it to what the step does.
* `realized_pass_on_chain`, `realized_init_on_chain`, `realized_shared_on_chain` (positional): a recorded piece of a
  realized mixed word is carried by a step ON THE REALIZING CHAIN with the recorded participation and readouts.
  `realized_pass_keeps`, `realized_init_keeps`, `realized_shared` are the weaker existence forms.

Replay at a chosen start.
* `opFitAt_shared` (the accepted Dynamics01 shared fitting, transferred), `opFitAt_shared_of_supplied` (from the
  component premises of `OneWay.opFitAt_of_supplied`), `opFitAt_init`, `opFitAt_pass` (from the local `PFit` of the
  selected operation; the other part idles, `pfit_idle`).  `pass_replay`, `init_replay`: the replayed idle step with
  the connector at BOTH of its endpoints made explicit.
* `BranchFit`, `wordFit_of_branch`, **`replay`**, `replay_run`: a mixed history supplied piecewise at the joint key
  is realized from every formed joint start with the supplied retained start — every profile, operation (hence
  operands and participation), readout and the ORDER of the pieces kept.  The recorded event times are enforced by
  the time chain `KChain`: with it (`replay_run`) the replay is a timed `Run` of `M.conn.dyn`.
* `sees_replay`: the two-event case unpacked.

Scope.  One initiating part, one passive part, a fixed one-way connector read on the retained keys.  All fitting
premises are hypotheses.  Replay keeps the ORDER of the supplied word.  Nothing here exchanges two events; see
`ASIDyn.Dynamics03.Math.Exchange`.  No two-way coupling, no subdivision of supplied schedules (Dynamics02's subject).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics

open ASIMath ASIMath.TimedInput

noncomputable section

/-! ## Mixed operations and participation -/

/-- **A mixed operation**: a shared operation, an operation of the initiating part alone, or an operation of the
passive part alone. -/
inductive MOp (O I J : Type)
  | shared (o : O)
  | init (i : I)
  | pass (j : J)

/-- Who takes part in an operation. -/
inductive Who
  | both
  | initOnly
  | passOnly

/-- The participation datum of a mixed operation. -/
def MOp.who {O I J : Type} : MOp O I J → Who
  | MOp.shared _ => Who.both
  | MOp.init _ => Who.initOnly
  | MOp.pass _ => Who.passOnly

theorem Who.both_ne_initOnly : Who.both ≠ Who.initOnly := fun h => by cases h

theorem Who.both_ne_passOnly : Who.both ≠ Who.passOnly := fun h => by cases h

theorem Who.initOnly_ne_passOnly : Who.initOnly ≠ Who.passOnly := fun h => by cases h

/-- The union of the shared-event dynamics and the inherited idle-partner dynamics on the same pair. -/
def OneWay.unionDyn {V₁ V₂ K₁ K₂ O B R : Type} (W : OneWay V₁ V₂ K₁ K₂ O B R) : Dyn ℝ (V₁ × V₂) :=
  withEv W.conn.pair (fun x y => W.conn.dyn.E x y ∨ W.conn.pair.E x y) (fun _ _ h => by
    rcases h with h | h
    · exact W.conn.dyn.ev_valid h
    · exact W.conn.pair.ev_valid h)

/-- **A one-way pair with typed local operations of each part.**  `L₁ i` is a typed operation of the initiating part
on its own, `L₂ j` one of the passive part on its own; each is an event of that part's dynamics. -/
structure Mixed (V₁ V₂ K₁ K₂ O I J B R : Type) where
  W : OneWay V₁ V₂ K₁ K₂ O B R
  L₁ : I → V₁ → V₁ → Prop
  l₁_ev : ∀ i x y, L₁ i x y → W.D₁.E x y
  L₂ : J → V₂ → V₂ → Prop
  l₂_ev : ∀ j x y, L₂ j x y → W.D₂.E x y

namespace Mixed

variable {V₁ V₂ K₁ K₂ O I J B R : Type} (M : Mixed V₁ V₂ K₁ K₂ O I J B R)

/-- **The connected pair with both event families.**  Same members, keys and connector as `W.conn`; participation
by kind of operation. -/
def conn : Conn V₁ V₂ K₁ K₂ (MOp O I J) where
  D₁ := M.W.D₁
  D₂ := M.W.D₂
  π₁ := M.W.π₁
  π₂ := M.W.π₂
  C := M.W.conn.C
  A₁ := fun m x y => match m with
    | MOp.shared o => M.W.Op o x y
    | MOp.init i => M.L₁ i x y
    | MOp.pass _ => idle x y
  A₂ := fun m x y => match m with
    | MOp.shared _ => M.W.F.Re M.W.D₂.Φ x y
    | MOp.init _ => idle x y
    | MOp.pass j => M.L₂ j x y

/-! ### The same formed joint presents and the same joint interval law -/

/-- Joint formation of the mixed pair is joint formation of the one-way pair. -/
theorem conn_Φ (x : V₁ × V₂) : M.conn.Φ x ↔ M.W.conn.Φ x := Iff.rfl

/-- The segment law of the mixed dynamics is the segment law of the shared-event dynamics. -/
theorem dyn_L : M.conn.dyn.L = M.W.conn.dyn.L := rfl

/-- It is the inherited joint interval law: member laws and connector at every instant. -/
theorem dyn_L_pair :
    M.conn.dyn.L = pairL M.W.D₁.L M.W.D₂.L (fun x => M.W.conn.C (M.W.π₁ x.1) (M.W.π₂ x.2)) := rfl

/-- The joint key is the same. -/
theorem conn_key (x : V₁ × V₂) : M.conn.key x = M.W.conn.key x := rfl

theorem Φ_ref {x : V₁ × V₂} (h : M.conn.Φ x) : M.W.F.ref x.2 = M.W.sup x.1 := M.W.Φ_ref h

/-! ### Branch recovery -/

/-- **The shared branch is exactly the shared event of the one-way pair.** -/
theorem sev_shared (o : O) (x y : V₁ × V₂) : M.conn.SEv (MOp.shared o) x y ↔ M.W.conn.SEv o x y := Iff.rfl

/-- **The initiator-alone branch**: the typed local operation, the passive present kept, formed before and after. -/
theorem sev_init_iff (i : I) (x y : V₁ × V₂) :
    M.conn.SEv (MOp.init i) x y ↔ (M.L₁ i x.1 y.1 ∧ y.2 = x.2) ∧ M.conn.Φ x ∧ M.conn.Φ y :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩

/-- **The passive-alone branch**: the typed local operation, the initiating present kept, formed before and
after. -/
theorem sev_pass_iff (j : J) (x y : V₁ × V₂) :
    M.conn.SEv (MOp.pass j) x y ↔ (M.L₂ j x.2 y.2 ∧ y.1 = x.1) ∧ M.conn.Φ x ∧ M.conn.Φ y :=
  ⟨fun h => ⟨⟨h.2.1, h.1⟩, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1.2, h.1.1, h.2.1, h.2.2⟩⟩

/-- An initiator-alone step is Dynamics01's left idle-partner branch on the same endpoints. -/
theorem sev_init_idle {i : I} {x y : V₁ × V₂} (h : M.conn.SEv (MOp.init i) x y) :
    (idleConn M.W.D₁ M.W.D₂ M.W.π₁ M.W.π₂ M.W.conn.C).SEv Side.left x y := by
  obtain ⟨⟨h1, h2⟩, hx, hy⟩ := (M.sev_init_iff i x y).1 h
  exact ⟨M.l₁_ev i _ _ h1, h2, hx, hy⟩

/-- A passive-alone step is Dynamics01's right idle-partner branch on the same endpoints. -/
theorem sev_pass_idle {j : J} {x y : V₁ × V₂} (h : M.conn.SEv (MOp.pass j) x y) :
    (idleConn M.W.D₁ M.W.D₂ M.W.π₁ M.W.π₂ M.W.conn.C).SEv Side.right x y := by
  obtain ⟨⟨h1, h2⟩, hx, hy⟩ := (M.sev_pass_iff j x y).1 h
  exact ⟨h2, M.l₂_ev j _ _ h1, hx, hy⟩

/-- Back from the left idle-partner branch, when the typed operations cover the initiating part's events. -/
theorem idle_left_sev (hc₁ : ∀ x y, M.W.D₁.E x y → ∃ i, M.L₁ i x y) {x y : V₁ × V₂}
    (h : (idleConn M.W.D₁ M.W.D₂ M.W.π₁ M.W.π₂ M.W.conn.C).SEv Side.left x y) :
    ∃ i, M.conn.SEv (MOp.init i) x y := by
  obtain ⟨⟨h1, h2⟩, hx, hy⟩ := (idle_left_iff M.W.D₁ M.W.D₂ M.W.π₁ M.W.π₂ M.W.conn.C x y).1 h
  obtain ⟨i, hi⟩ := hc₁ _ _ h1
  exact ⟨i, (M.sev_init_iff i x y).2 ⟨⟨hi, h2⟩, hx, hy⟩⟩

/-- Back from the right idle-partner branch, when the typed operations cover the passive part's events. -/
theorem idle_right_sev (hc₂ : ∀ x y, M.W.D₂.E x y → ∃ j, M.L₂ j x y) {x y : V₁ × V₂}
    (h : (idleConn M.W.D₁ M.W.D₂ M.W.π₁ M.W.π₂ M.W.conn.C).SEv Side.right x y) :
    ∃ j, M.conn.SEv (MOp.pass j) x y := by
  obtain ⟨⟨h1, h2⟩, hx, hy⟩ := (idle_right_iff M.W.D₁ M.W.D₂ M.W.π₁ M.W.π₂ M.W.conn.C x y).1 h
  obtain ⟨j, hj⟩ := hc₂ _ _ h1
  exact ⟨j, (M.sev_pass_iff j x y).2 ⟨⟨hj, h2⟩, hx, hy⟩⟩

/-- The events of the mixed dynamics, by kind. -/
theorem E_iff (x y : V₁ × V₂) :
    M.conn.dyn.E x y ↔
      (∃ o, M.W.conn.SEv o x y) ∨ (∃ i, M.conn.SEv (MOp.init i) x y) ∨ ∃ j, M.conn.SEv (MOp.pass j) x y := by
  constructor
  · rintro ⟨m, hm⟩
    cases m with
    | shared o => exact Or.inl ⟨o, hm⟩
    | init i => exact Or.inr (Or.inl ⟨i, hm⟩)
    | pass j => exact Or.inr (Or.inr ⟨j, hm⟩)
  · rintro (⟨o, h⟩ | ⟨i, h⟩ | ⟨j, h⟩)
    · exact ⟨MOp.shared o, h⟩
    · exact ⟨MOp.init i, h⟩
    · exact ⟨MOp.pass j, h⟩

/-- Every event of the shared-event dynamics is an event of the mixed dynamics. -/
theorem E_of_shared {x y : V₁ × V₂} (h : M.W.conn.dyn.E x y) : M.conn.dyn.E x y := by
  obtain ⟨o, ho⟩ := h
  exact ⟨MOp.shared o, ho⟩

/-- Every event of the mixed dynamics is a shared event or an event of the inherited `pairDyn`. -/
theorem E_sub {x y : V₁ × V₂} (h : M.conn.dyn.E x y) : M.W.conn.dyn.E x y ∨ M.W.conn.pair.E x y := by
  rcases (M.E_iff x y).1 h with ⟨o, ho⟩ | ⟨i, hi⟩ | ⟨j, hj⟩
  · exact Or.inl ⟨o, ho⟩
  · obtain ⟨⟨h1, h2⟩, hx, hy⟩ := (M.sev_init_iff i x y).1 hi
    exact Or.inr ⟨Or.inl ⟨M.l₁_ev i _ _ h1, h2⟩, hx, hy⟩
  · obtain ⟨⟨h1, h2⟩, hx, hy⟩ := (M.sev_pass_iff j x y).1 hj
    exact Or.inr ⟨Or.inr ⟨M.l₂_ev j _ _ h1, h2⟩, hx, hy⟩

/-- Under coverage every event of the inherited `pairDyn` is an event of the mixed dynamics. -/
theorem E_of_pair (hc₁ : ∀ x y, M.W.D₁.E x y → ∃ i, M.L₁ i x y) (hc₂ : ∀ x y, M.W.D₂.E x y → ∃ j, M.L₂ j x y)
    {x y : V₁ × V₂} (h : M.W.conn.pair.E x y) : M.conn.dyn.E x y := by
  obtain ⟨hcase, hx, hy⟩ := h
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨i, hi⟩ := hc₁ _ _ h1
    exact ⟨MOp.init i, (M.sev_init_iff i x y).2 ⟨⟨hi, h2⟩, hx, hy⟩⟩
  · obtain ⟨j, hj⟩ := hc₂ _ _ h1
    exact ⟨MOp.pass j, (M.sev_pass_iff j x y).2 ⟨⟨hj, h2⟩, hx, hy⟩⟩

/-- **Recovery.**  When the typed local operations cover the members' events, the mixed dynamics IS the union of
Dynamics01's shared-event dynamics and the inherited idle-partner `pairDyn`: the same segment law, the same
formation, and exactly the events of either. -/
theorem dyn_eq_union (hc₁ : ∀ x y, M.W.D₁.E x y → ∃ i, M.L₁ i x y)
    (hc₂ : ∀ x y, M.W.D₂.E x y → ∃ j, M.L₂ j x y) : M.conn.dyn = M.W.unionDyn :=
  dyn_ext rfl rfl (funext fun _ => funext fun _ => propext
    ⟨fun h => M.E_sub h, fun h => h.elim (fun h => M.E_of_shared h) (fun h => M.E_of_pair hc₁ hc₂ h)⟩)

/-- A run of the shared-event dynamics is a run of the mixed dynamics. -/
theorem run_of_shared {a c : ℝ} {x y : V₁ × V₂} (r : Run M.W.conn.dyn a c x y) : Run M.conn.dyn a c x y :=
  Run.map_dyn (D := M.W.conn.dyn) (D' := M.conn.dyn) (fun h => h) (fun h => M.E_of_shared h) r

/-- Under coverage a run of the inherited idle-partner `pairDyn` is a run of the mixed dynamics. -/
theorem run_of_pair (hc₁ : ∀ x y, M.W.D₁.E x y → ∃ i, M.L₁ i x y) (hc₂ : ∀ x y, M.W.D₂.E x y → ∃ j, M.L₂ j x y)
    {a c : ℝ} {x y : V₁ × V₂} (r : Run M.W.conn.pair a c x y) : Run M.conn.dyn a c x y :=
  Run.map_dyn (D := M.W.conn.pair) (D' := M.conn.dyn) (fun h => h) (fun h => M.E_of_pair hc₁ hc₂ h) r

/-- A run of the mixed dynamics is a run of the union dynamics. -/
theorem run_union {a c : ℝ} {x y : V₁ × V₂} (r : Run M.conn.dyn a c x y) : Run M.W.unionDyn a c x y :=
  Run.map_dyn (D := M.conn.dyn) (D' := M.W.unionDyn) (fun h => h) (fun h => M.E_sub h) r

/-! ### The idle-partner family as a connected pair of its own -/

/-- The idle-partner operations with their typed labels: `inl i` — the initiating part acts alone; `inr j` — the
passive part acts alone. -/
def alone : Conn V₁ V₂ K₁ K₂ (I ⊕ J) where
  D₁ := M.W.D₁
  D₂ := M.W.D₂
  π₁ := M.W.π₁
  π₂ := M.W.π₂
  C := M.W.conn.C
  A₁ := fun s x y => match s with
    | Sum.inl i => M.L₁ i x y
    | Sum.inr _ => idle x y
  A₂ := fun s x y => match s with
    | Sum.inl _ => idle x y
    | Sum.inr j => M.L₂ j x y

/-- The label map of the idle-partner family into the mixed operations. -/
def aloneOp : I ⊕ J → MOp O I J
  | Sum.inl i => MOp.init i
  | Sum.inr j => MOp.pass j

/-- Which side acts: the map to Dynamics01's untyped idle-partner labels. -/
def toSide : I ⊕ J → Side
  | Sum.inl _ => Side.left
  | Sum.inr _ => Side.right

/-- **The idle branches of the mixed pair are exactly the typed idle-partner events.** -/
theorem alone_sev_iff (s : I ⊕ J) (x y : V₁ × V₂) :
    M.alone.SEv s x y ↔ M.conn.SEv (aloneOp (O := O) s) x y := by
  cases s with
  | inl i => exact Iff.rfl
  | inr j => exact Iff.rfl

/-- A typed idle-partner event is Dynamics01's idle-partner event of its side. -/
theorem alone_sev_idle {s : I ⊕ J} {x y : V₁ × V₂} (h : M.alone.SEv s x y) :
    (idleConn M.W.D₁ M.W.D₂ M.W.π₁ M.W.π₂ M.W.conn.C).SEv (toSide s) x y := by
  cases s with
  | inl i => exact M.sev_init_idle ((M.alone_sev_iff (Sum.inl i) x y).1 h)
  | inr j => exact M.sev_pass_idle ((M.alone_sev_iff (Sum.inr j) x y).1 h)

/-! ### Histories of one family inside the mixed dynamics -/

/-- **A shared history of Dynamics01 is a mixed history**, through the same presents. -/
theorem realizes_of_shared {ms : List (OpPiece ℝ (K₁ × K₂) O)} {x y : V₁ × V₂}
    (h : OpRealizes M.W.conn.dyn M.W.conn.SEv M.W.conn.key ms x y) :
    OpRealizes M.conn.dyn M.conn.SEv M.conn.key (ms.map (OpPiece.mapOp MOp.shared)) x y :=
  opRealizes_mapOp (D := M.W.conn.dyn) (D' := M.conn.dyn) (Ev := M.W.conn.SEv) (Ev' := M.conn.SEv)
    (π := M.conn.key) MOp.shared (fun h => h) (fun _ h => h) (fun _ _ _ h => h) ms x y h

/-- **A mixed history whose events are all shared is a shared history of Dynamics01**, through the same presents. -/
theorem shared_of_realizes {ms : List (OpPiece ℝ (K₁ × K₂) O)} {x y : V₁ × V₂}
    (h : OpRealizes M.conn.dyn M.conn.SEv M.conn.key (ms.map (OpPiece.mapOp MOp.shared)) x y) :
    OpRealizes M.W.conn.dyn M.W.conn.SEv M.W.conn.key ms x y :=
  opRealizes_of_mapOp (D := M.W.conn.dyn) (D' := M.conn.dyn) (Ev := M.W.conn.SEv) (Ev' := M.conn.SEv)
    (π := M.conn.key) MOp.shared (fun h => h) (fun _ h => h) (fun _ _ _ h => h) ms x y h

/-- **A typed idle-partner history is a mixed history**, through the same presents. -/
theorem realizes_of_alone {ms : List (OpPiece ℝ (K₁ × K₂) (I ⊕ J))} {x y : V₁ × V₂}
    (h : OpRealizes M.alone.dyn M.alone.SEv M.alone.key ms x y) :
    OpRealizes M.conn.dyn M.conn.SEv M.conn.key (ms.map (OpPiece.mapOp (aloneOp (O := O)))) x y :=
  opRealizes_mapOp (D := M.alone.dyn) (D' := M.conn.dyn) (Ev := M.alone.SEv) (Ev' := M.conn.SEv)
    (π := M.conn.key) aloneOp (fun h => h) (fun _ h => h) (fun s x y h => (M.alone_sev_iff s x y).1 h) ms x y h

/-- **A mixed history whose events are all idle-partner events is a typed idle-partner history.** -/
theorem alone_of_realizes {ms : List (OpPiece ℝ (K₁ × K₂) (I ⊕ J))} {x y : V₁ × V₂}
    (h : OpRealizes M.conn.dyn M.conn.SEv M.conn.key (ms.map (OpPiece.mapOp (aloneOp (O := O)))) x y) :
    OpRealizes M.alone.dyn M.alone.SEv M.alone.key ms x y :=
  opRealizes_of_mapOp (D := M.alone.dyn) (D' := M.conn.dyn) (Ev := M.alone.SEv) (Ev' := M.conn.SEv)
    (π := M.conn.key) aloneOp (fun h => h) (fun _ h => h) (fun s x y h => (M.alone_sev_iff s x y).2 h) ms x y h

/-- **A typed idle-partner history erases to the inherited `pairDyn`**: relabel by side (`toSide`), then
Dynamics01's `idle_realizes`.  Same presents, the forgotten pieces of the same word. -/
theorem alone_realizes_pair {ms : List (OpPiece ℝ (K₁ × K₂) (I ⊕ J))} {x y : V₁ × V₂}
    (h : OpRealizes M.alone.dyn M.alone.SEv M.alone.key ms x y) :
    Realizes (pairDyn M.W.D₁ M.W.D₂ M.W.π₁ M.W.π₂ M.W.conn.C) (pairKey M.W.π₁ M.W.π₂)
      (ms.map OpPiece.forget) x y := by
  have h' := opRealizes_mapOp (D := M.alone.dyn)
    (D' := (idleConn M.W.D₁ M.W.D₂ M.W.π₁ M.W.π₂ M.W.conn.C).dyn) (Ev := M.alone.SEv)
    (Ev' := (idleConn M.W.D₁ M.W.D₂ M.W.π₁ M.W.π₂ M.W.conn.C).SEv) (π := M.alone.key) toSide
    (fun h => h) (fun _ h => h) (fun _ _ _ h => M.alone_sev_idle h) ms x y h
  have h'' := idle_realizes h'
  rw [forget_map_mapOp] at h''
  exact h''

/-! ### Participation -/

/-- An initiator-alone step keeps the passive part's ENTIRE present. -/
theorem sev_init_keeps {i : I} {x y : V₁ × V₂} (h : M.conn.SEv (MOp.init i) x y) : y.2 = x.2 := h.2.1

/-- A passive-alone step keeps the initiating part's ENTIRE present. -/
theorem sev_pass_keeps {j : J} {x y : V₁ × V₂} (h : M.conn.SEv (MOp.pass j) x y) : y.1 = x.1 := h.1

/-- A passive-alone step does not change the supplied value, hence not the passive reference. -/
theorem sev_pass_ref {j : J} {x y : V₁ × V₂} (h : M.conn.SEv (MOp.pass j) x y) :
    M.W.F.ref y.2 = M.W.F.ref x.2 := by
  rw [M.Φ_ref h.post, M.Φ_ref h.pre, M.sev_pass_keeps h]

/-- A shared step keeps the passive bearer. -/
theorem sev_shared_bearer {o : O} {x y : V₁ × V₂} (h : M.conn.SEv (MOp.shared o) x y) :
    M.W.F.bearer y.2 = M.W.F.bearer x.2 := M.W.sev_bearer h

/-- A passive-alone step does not change the supplied value. -/
theorem sev_pass_sup {j : J} {x y : V₁ × V₂} (h : M.conn.SEv (MOp.pass j) x y) :
    M.W.sup y.1 = M.W.sup x.1 := by
  rw [M.sev_pass_keeps h]

/-- No passive-alone step joins two presents whose supplied values differ.  In particular a shared step that
changes the supplied value is not a passive-alone step between the same presents. -/
theorem not_pass_of_sup_ne {j : J} {x y : V₁ × V₂} (hne : M.W.sup y.1 ≠ M.W.sup x.1) :
    ¬ M.conn.SEv (MOp.pass j) x y :=
  fun hp => hne (M.sev_pass_sup hp)

/-- A shared step that changes the supplied value is not an initiator-alone step between the same presents: the
passive present moved. -/
theorem shared_not_init {o : O} {i : I} {x y : V₁ × V₂} (h : M.conn.SEv (MOp.shared o) x y)
    (hne : M.W.sup y.1 ≠ M.W.sup x.1) : ¬ M.conn.SEv (MOp.init i) x y :=
  fun hi => M.W.sev_passive_moves h hne (M.sev_init_keeps hi)

/-- **The participation datum is recorded, not derived.**  Under determinate passive formation, a shared step that
leaves the supplied value unchanged relates the same two presents as an initiator-alone step of any local operation
making the same initiator change. -/
theorem shared_as_init (hdet : M.W.F.Det M.W.D₂.Φ) {o : O} {i : I} {x y : V₁ × V₂}
    (h : M.conn.SEv (MOp.shared o) x y) (hsame : M.W.sup y.1 = M.W.sup x.1) (hL : M.L₁ i x.1 y.1) :
    M.conn.SEv (MOp.init i) x y :=
  (M.sev_init_iff i x y).2 ⟨⟨hL, M.W.sev_idle_of_same hdet h hsame⟩, h.pre, h.post⟩

/-- **`passOnly` read against the event law**: a step of an operation whose participation datum is `passOnly` keeps
the initiating part's entire present.  (Adopted from the separated review, probe P3.) -/
theorem who_passOnly_keeps {m : MOp O I J} {x y : V₁ × V₂} (hw : m.who = Who.passOnly)
    (h : M.conn.SEv m x y) : y.1 = x.1 := by
  cases m with
  | shared o => cases hw
  | init i => cases hw
  | pass j => exact h.1

/-- **`initOnly` read against the event law**: such a step keeps the passive part's entire present. -/
theorem who_initOnly_keeps {m : MOp O I J} {x y : V₁ × V₂} (hw : m.who = Who.initOnly)
    (h : M.conn.SEv m x y) : y.2 = x.2 := by
  cases m with
  | shared o => cases hw
  | init i => exact h.2.1
  | pass j => cases hw

/-- **`both` read against the event law**: such a step is a shared operation — the initiating part's typed
operation, with the passive bearer kept. -/
theorem who_both_shared {m : MOp O I J} {x y : V₁ × V₂} (hw : m.who = Who.both) (h : M.conn.SEv m x y) :
    ∃ o, m = MOp.shared o ∧ M.W.Op o x.1 y.1 ∧ M.W.F.bearer y.2 = M.W.F.bearer x.2 := by
  cases m with
  | shared o => exact ⟨o, rfl, h.1, M.W.sev_bearer h⟩
  | init i => cases hw
  | pass j => cases hw

variable {M}

/-- **A recorded passive-alone piece is carried by a step on the realizing chain** which keeps the initiating
part's entire present: the pieces before are realized up to `u`, the selected local operation steps the passive part
from `u` to `v` with the recorded readouts, the pieces after are realized from `v`. -/
theorem realized_pass_on_chain (pre post : List (OpPiece ℝ (K₁ × K₂) (MOp O I J))) (a : ℝ) (j : J)
    (k l : K₁ × K₂) (x y : V₁ × V₂)
    (h : OpRealizes M.conn.dyn M.conn.SEv M.conn.key (pre ++ OpPiece.evt a (MOp.pass j) k l :: post) x y) :
    ∃ u v : V₁ × V₂, OpRealizes M.conn.dyn M.conn.SEv M.conn.key pre x u ∧ M.L₂ j u.2 v.2 ∧ v.1 = u.1 ∧
      M.conn.key u = k ∧ M.conn.key v = l ∧ OpRealizes M.conn.dyn M.conn.SEv M.conn.key post v y := by
  obtain ⟨u, v, h1, hE, hk, hl, h2⟩ := opRealizes_split M.conn.labels pre post a (MOp.pass j) k l x y h
  exact ⟨u, v, h1, hE.2.1, hE.1, hk, hl, h2⟩

/-- **A recorded initiator-alone piece is carried by a step on the realizing chain** which keeps the passive part's
entire present. -/
theorem realized_init_on_chain (pre post : List (OpPiece ℝ (K₁ × K₂) (MOp O I J))) (a : ℝ) (i : I)
    (k l : K₁ × K₂) (x y : V₁ × V₂)
    (h : OpRealizes M.conn.dyn M.conn.SEv M.conn.key (pre ++ OpPiece.evt a (MOp.init i) k l :: post) x y) :
    ∃ u v : V₁ × V₂, OpRealizes M.conn.dyn M.conn.SEv M.conn.key pre x u ∧ M.L₁ i u.1 v.1 ∧ v.2 = u.2 ∧
      M.conn.key u = k ∧ M.conn.key v = l ∧ OpRealizes M.conn.dyn M.conn.SEv M.conn.key post v y := by
  obtain ⟨u, v, h1, hE, hk, hl, h2⟩ := opRealizes_split M.conn.labels pre post a (MOp.init i) k l x y h
  exact ⟨u, v, h1, hE.1, hE.2.1, hk, hl, h2⟩

/-- **A recorded shared piece is carried by a shared event on the realizing chain**: the initiating part's
operation, the passive bearer kept. -/
theorem realized_shared_on_chain (pre post : List (OpPiece ℝ (K₁ × K₂) (MOp O I J))) (a : ℝ) (o : O)
    (k l : K₁ × K₂) (x y : V₁ × V₂)
    (h : OpRealizes M.conn.dyn M.conn.SEv M.conn.key (pre ++ OpPiece.evt a (MOp.shared o) k l :: post) x y) :
    ∃ u v : V₁ × V₂, OpRealizes M.conn.dyn M.conn.SEv M.conn.key pre x u ∧ M.W.Op o u.1 v.1 ∧
      M.W.F.bearer v.2 = M.W.F.bearer u.2 ∧ M.conn.key u = k ∧ M.conn.key v = l ∧
      OpRealizes M.conn.dyn M.conn.SEv M.conn.key post v y := by
  obtain ⟨u, v, h1, hE, hk, hl, h2⟩ := opRealizes_split M.conn.labels pre post a (MOp.shared o) k l x y h
  exact ⟨u, v, h1, hE.1, M.W.sev_bearer hE, hk, hl, h2⟩

/-- Existence form: for a recorded passive-alone piece of a realized mixed word there is SOME step of that operation
which keeps the initiating part's entire present, with the recorded readouts.  It does not locate the step; see
`realized_pass_on_chain`. -/
theorem realized_pass_keeps {ms : List (OpPiece ℝ (K₁ × K₂) (MOp O I J))} {x y : V₁ × V₂}
    (h : OpRealizes M.conn.dyn M.conn.SEv M.conn.key ms x y) {a : ℝ} {j : J} {k l : K₁ × K₂}
    (hm : OpPiece.evt a (MOp.pass j) k l ∈ ms) :
    ∃ u v : V₁ × V₂, M.L₂ j u.2 v.2 ∧ v.1 = u.1 ∧ M.conn.key u = k ∧ M.conn.key v = l := by
  obtain ⟨u, v, hE, hk, hl⟩ := opRealizes_evt_mem ms x y h a (MOp.pass j) k l hm
  exact ⟨u, v, hE.2.1, hE.1, hk, hl⟩

/-- Existence form for a recorded initiator-alone piece; see `realized_init_on_chain` for the located step. -/
theorem realized_init_keeps {ms : List (OpPiece ℝ (K₁ × K₂) (MOp O I J))} {x y : V₁ × V₂}
    (h : OpRealizes M.conn.dyn M.conn.SEv M.conn.key ms x y) {a : ℝ} {i : I} {k l : K₁ × K₂}
    (hm : OpPiece.evt a (MOp.init i) k l ∈ ms) :
    ∃ u v : V₁ × V₂, M.L₁ i u.1 v.1 ∧ v.2 = u.2 ∧ M.conn.key u = k ∧ M.conn.key v = l := by
  obtain ⟨u, v, hE, hk, hl⟩ := opRealizes_evt_mem ms x y h a (MOp.init i) k l hm
  exact ⟨u, v, hE.1, hE.2.1, hk, hl⟩

/-- Existence form for a recorded shared piece; see `realized_shared_on_chain` for the located step. -/
theorem realized_shared {ms : List (OpPiece ℝ (K₁ × K₂) (MOp O I J))} {x y : V₁ × V₂}
    (h : OpRealizes M.conn.dyn M.conn.SEv M.conn.key ms x y) {a : ℝ} {o : O} {k l : K₁ × K₂}
    (hm : OpPiece.evt a (MOp.shared o) k l ∈ ms) :
    ∃ u v : V₁ × V₂, M.W.Op o u.1 v.1 ∧ M.W.F.bearer v.2 = M.W.F.bearer u.2 ∧ M.conn.key u = k ∧
      M.conn.key v = l := by
  obtain ⟨u, v, hE, hk, hl⟩ := opRealizes_evt_mem ms x y h a (MOp.shared o) k l hm
  exact ⟨u, v, hE.1, M.W.sev_bearer hE, hk, hl⟩

variable (M)

/-! ### Fitting at the joint key, branch by branch -/

/-- Joint segment fitting from the two parts' segment fitting (the segment law is the inherited one). -/
theorem segFit (hs₁ : SegFit M.W.D₁ M.W.π₁) (hs₂ : SegFit M.W.D₂ M.W.π₂) : SegFit M.conn.dyn M.conn.key :=
  Conn.segFit (S := M.conn) hs₁ hs₂

/-- **The shared branch replays in the mixed dynamics whenever it replays in the shared-event dynamics.** -/
theorem opFitAt_shared {o : O} (h : OpFitAt M.W.conn.dyn M.W.conn.SEv M.W.conn.key o) :
    OpFitAt M.conn.dyn M.conn.SEv M.conn.key (MOp.shared o) :=
  fun x y x' hE hx' hπ => h x y x' hE hx' hπ

/-- The shared branch from Dynamics01's component premises (`OneWay.opFitAt_of_supplied`). -/
theorem opFitAt_shared_of_supplied {o : O} (h₁ : PFit M.W.D₁.Φ M.W.Op M.W.π₁ o)
    (hex : ∀ x y x' : V₂, M.W.F.Re M.W.D₂.Φ x y → M.W.Supplies o (M.W.F.ref x) (M.W.F.ref y) →
      M.W.D₂.Φ x' → M.W.π₂ x' = M.W.π₂ x → M.W.F.Solv M.W.D₂.Φ (M.W.F.bearer x') (M.W.F.ref y))
    (hread : ∀ x y x' y' : V₂, M.W.F.Re M.W.D₂.Φ x y → M.W.Supplies o (M.W.F.ref x) (M.W.F.ref y) →
      M.W.F.Re M.W.D₂.Φ x' y' → M.W.π₂ x' = M.W.π₂ x → M.W.F.ref y' = M.W.F.ref y →
      M.W.π₂ y' = M.W.π₂ y) :
    OpFitAt M.conn.dyn M.conn.SEv M.conn.key (MOp.shared o) :=
  M.opFitAt_shared (M.W.opFitAt_of_supplied h₁ hex hread)

/-- **The initiator-alone branch replays** when the selected local operation replays at the initiating part's key;
the passive part idles.  The connector holds after the replayed step because it reads the two keys. -/
theorem opFitAt_init {i : I} (h : PFit M.W.D₁.Φ M.L₁ M.W.π₁ i) :
    OpFitAt M.conn.dyn M.conn.SEv M.conn.key (MOp.init i) :=
  Conn.opFitAt (S := M.conn) (o := MOp.init i)
    (fun x y x' hA hx hy hx' hπ => h x y x' hA hx hy hx' hπ)
    (fun x y x' hA hx hy hx' hπ => pfit_idle M.W.D₂.Φ M.W.π₂ (MOp.init (O := O) (J := J) i) x y x' hA hx hy hx' hπ)

/-- **The passive-alone branch replays** when the selected local operation replays at the passive part's key; the
initiating part idles.  The connector holds after the replayed step because it reads the two keys. -/
theorem opFitAt_pass {j : J} (h : PFit M.W.D₂.Φ M.L₂ M.W.π₂ j) :
    OpFitAt M.conn.dyn M.conn.SEv M.conn.key (MOp.pass j) :=
  Conn.opFitAt (S := M.conn) (o := MOp.pass j)
    (fun x y x' hA hx hy hx' hπ => pfit_idle M.W.D₁.Φ M.W.π₁ (MOp.pass (O := O) (I := I) j) x y x' hA hx hy hx' hπ)
    (fun x y x' hA hx hy hx' hπ => h x y x' hA hx hy hx' hπ)

/-- **The replayed passive-alone step, with the connector at both endpoints.**  From a formed joint start with the
key of a witnessed step, the SAME local operation has a step on the start's own passive present; the initiating
present is the start's; the joint present after is formed (connector included) and has the witnessed key. -/
theorem pass_replay {j : J} (h : PFit M.W.D₂.Φ M.L₂ M.W.π₂ j) {x y x' : V₁ × V₂}
    (hE : M.conn.SEv (MOp.pass j) x y) (hx' : M.conn.Φ x') (hπ : M.conn.key x' = M.conn.key x) :
    ∃ y₂' : V₂, M.L₂ j x'.2 y₂' ∧ M.conn.Φ x' ∧ M.conn.Φ (x'.1, y₂') ∧
      M.conn.key (x'.1, y₂') = M.conn.key y := by
  obtain ⟨y', hy', hk⟩ := M.opFitAt_pass h x y x' hE hx' hπ
  have h1 : y'.1 = x'.1 := M.sev_pass_keeps hy'
  have e : y' = (x'.1, y'.2) := Prod.ext h1 rfl
  refine ⟨y'.2, hy'.2.1, hx', ?_, ?_⟩
  · rw [← e]
    exact hy'.post
  · rw [← e]
    exact hk

/-- **The replayed initiator-alone step, with the connector at both endpoints.** -/
theorem init_replay {i : I} (h : PFit M.W.D₁.Φ M.L₁ M.W.π₁ i) {x y x' : V₁ × V₂}
    (hE : M.conn.SEv (MOp.init i) x y) (hx' : M.conn.Φ x') (hπ : M.conn.key x' = M.conn.key x) :
    ∃ y₁' : V₁, M.L₁ i x'.1 y₁' ∧ M.conn.Φ x' ∧ M.conn.Φ (y₁', x'.2) ∧
      M.conn.key (y₁', x'.2) = M.conn.key y := by
  obtain ⟨y', hy', hk⟩ := M.opFitAt_init h x y x' hE hx' hπ
  have h2 : y'.2 = x'.2 := M.sev_init_keeps hy'
  have e : y' = (y'.1, x'.2) := Prod.ext rfl h2
  refine ⟨y'.1, hy'.1, hx', ?_, ?_⟩
  · rw [← e]
    exact hy'.post
  · rw [← e]
    exact hk

/-! ### Replay of a mixed history from a chosen formed joint start -/

/-- **Branch-wise fitting premises for the operations that occur in a mixed word**: each shared operation replays
in the shared-event dynamics (Dynamics01), each local operation replays at its own part's key. -/
def BranchFit (ms : List (OpPiece ℝ (K₁ × K₂) (MOp O I J))) : Prop :=
  (∀ (a : ℝ) (o : O) (k l : K₁ × K₂), OpPiece.evt a (MOp.shared o) k l ∈ ms →
      OpFitAt M.W.conn.dyn M.W.conn.SEv M.W.conn.key o) ∧
    (∀ (a : ℝ) (i : I) (k l : K₁ × K₂), OpPiece.evt a (MOp.init i) k l ∈ ms → PFit M.W.D₁.Φ M.L₁ M.W.π₁ i) ∧
    ∀ (a : ℝ) (j : J) (k l : K₁ × K₂), OpPiece.evt a (MOp.pass j) k l ∈ ms → PFit M.W.D₂.Φ M.L₂ M.W.π₂ j

/-- Fitting of every operation gives the branch-wise premises for every word. -/
theorem branchFit_of_all (hsh : ∀ o, OpFitAt M.W.conn.dyn M.W.conn.SEv M.W.conn.key o)
    (hi : ∀ i, PFit M.W.D₁.Φ M.L₁ M.W.π₁ i) (hj : ∀ j, PFit M.W.D₂.Φ M.L₂ M.W.π₂ j)
    (ms : List (OpPiece ℝ (K₁ × K₂) (MOp O I J))) : M.BranchFit ms :=
  ⟨fun _ o _ _ _ => hsh o, fun _ i _ _ _ => hi i, fun _ j _ _ _ => hj j⟩

/-- The branch-wise premises give replay of every operation that occurs in the word. -/
theorem wordFit_of_branch {ms : List (OpPiece ℝ (K₁ × K₂) (MOp O I J))} (h : M.BranchFit ms) :
    WordFit M.conn.dyn M.conn.SEv M.conn.key ms := by
  intro a m k l hm
  cases m with
  | shared o => exact M.opFitAt_shared (h.1 a o k l hm)
  | init i => exact M.opFitAt_init (h.2.1 a i k l hm)
  | pass j => exact M.opFitAt_pass (h.2.2 a j k l hm)

/-- **Mixed replay from a specified formed joint start.**  A mixed history supplied piecewise at the joint key is
realized from every formed joint present with the supplied retained start: every segment profile on its whole
interval, every event piece by the SAME operation (shared, initiator-alone or passive-alone, with its operands),
with the supplied readouts, in the supplied order, through shared presents.  The recorded event times are not read
here (`opRealizes_evt_time`); `replay_run` enforces them through the time chain. -/
theorem replay (hs₁ : SegFit M.W.D₁ M.W.π₁) (hs₂ : SegFit M.W.D₂ M.W.π₂)
    {ms : List (OpPiece ℝ (K₁ × K₂) (MOp O I J))} (hb : M.BranchFit ms) {k l : K₁ × K₂}
    (hk : OpKRun M.conn.dyn M.conn.SEv M.conn.key ms k l) (x' : V₁ × V₂) (hx' : M.conn.Φ x')
    (hπ : M.conn.key x' = k) :
    ∃ y' : V₁ × V₂, OpRealizes M.conn.dyn M.conn.SEv M.conn.key ms x' y' ∧ M.conn.key y' = l :=
  opKRun_lift M.conn.labels (M.segFit hs₁ hs₂) ms k l x' (M.wordFit_of_branch hb) hk hx' hπ

/-- **Erasure to the timed run.**  With the pieces chained in time from `a` to `c` — every event piece at the
instant the chain has reached — the replayed mixed history is a timed run of the mixed dynamics from the chosen
start. -/
theorem replay_run (hs₁ : SegFit M.W.D₁ M.W.π₁) (hs₂ : SegFit M.W.D₂ M.W.π₂)
    {ms : List (OpPiece ℝ (K₁ × K₂) (MOp O I J))} (hb : M.BranchFit ms) {k l : K₁ × K₂}
    (hk : OpKRun M.conn.dyn M.conn.SEv M.conn.key ms k l) {a c : ℝ}
    (hc : KChain a (ms.map OpPiece.forget) c) (x' : V₁ × V₂) (hx' : M.conn.Φ x') (hπ : M.conn.key x' = k) :
    ∃ y' : V₁ × V₂, OpRealizes M.conn.dyn M.conn.SEv M.conn.key ms x' y' ∧ M.conn.key y' = l ∧
      Run M.conn.dyn a c x' y' := by
  obtain ⟨y', hR, hy'⟩ := M.replay hs₁ hs₂ hb hk x' hx' hπ
  exact ⟨y', hR, hy', opRealizes_run M.conn.labels ms a c x' y' hc hR⟩

/-- **Two events at one scheduled instant, replayed from a chosen start**, unpacked: the two segments, the two
actual event endpoints, the intermediate present with the SUPPLIED intermediate readout, the supplied retained end
and the timed run.  The order of the two events is the order of the supplied word. -/
theorem sees_replay (hs₁ : SegFit M.W.D₁ M.W.π₁) (hs₂ : SegFit M.W.D₂ M.W.π₂) {a b c : ℝ}
    {q₁ q₂ : ℝ → K₁ × K₂} {m₁ m₂ : MOp O I J} {km l : K₁ × K₂}
    (hb : M.BranchFit (seesWord a b c q₁ q₂ m₁ m₂ km))
    (hk : OpKRun M.conn.dyn M.conn.SEv M.conn.key (seesWord a b c q₁ q₂ m₁ m₂ km) (q₁ a) l)
    (x' : V₁ × V₂) (hx' : M.conn.Φ x') (hπ : M.conn.key x' = q₁ a) :
    ∃ (p₁ p₂ : ℝ → V₁ × V₂) (m : V₁ × V₂),
      SEESReal M.conn.dyn M.conn.SEv M.conn.key a b c q₁ q₂ m₁ m₂ x' p₁ p₂ m ∧ M.conn.key m = km ∧
        M.conn.key (p₂ c) = l ∧ Run M.conn.dyn a c x' (p₂ c) := by
  obtain ⟨y', hR, hy'⟩ := M.replay hs₁ hs₂ hb hk x' hx' hπ
  obtain ⟨p₁, p₂, m, hs, hm, hend⟩ := seesReal_of_realizes hR
  refine ⟨p₁, p₂, m, hs, hm, ?_, hs.run M.conn.labels⟩
  rw [hend]
  exact hy'

end Mixed

end

end ASIMath.Dynamics
