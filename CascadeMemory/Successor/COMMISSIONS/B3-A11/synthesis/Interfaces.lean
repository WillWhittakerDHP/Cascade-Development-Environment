import COMMISSIONS.«B3-A11».synthesis.Passage
import COMMISSIONS.«B3-A11».synthesis.Retention

/-!
# B3-A11 · Interfaces — what testing a hidden part from its ports can learn

Nothing here is adopted.  Imports locked N-r2 and the B3-A11 modules `Passage` and `Retention`.

A **part** `P` with interior `In` and interface `Face` sits inside a **context** `C` (everything else
of the whole, including other parts).  An experimenter chooses a context and asks route questions
between endpoints outside the interior.

**Scope, after independent criticism.**  The experiments here are a *bench test*: the experimenter may
choose **any** context avoiding the interior — including none, i.e. the part detached — and may use
**interface vertices as endpoints**.  Completeness uses exactly that freedom (the critic's
`empty_ctx_suffices`).  For an experimenter outside a whole that stays assembled, the answer changes:
with every admissible context containing a fixed organization `C₀`, the retained record is the
`C₀`-relative least-weight walk relation between ports (`Critic.restricted_bounded_full_abstraction`),
which can be strictly coarser — a bypass can conceal whether the part passes at all
(`Critic.Bypass.bypass_conceals_passage`), and restricting endpoints to accessible vertices conceals
more (`Critic.Drain.drain_accessible_conceals_trap`).  Passage is **stateless**: traversal does not
change the part.  And the observations are of the same kind as the hidden behaviour (routes), so a
condition that does not affect passage is invisible by construction.

Within that scope, the answer depends on the declared class of questions, and for three classes it is
exact (**full abstraction**: indistinguishability is equality of a stated port summary).

| Bench-test question class | Exactly what is retained | Theorem |
| --- | --- | --- |
| exact-length routes | the weighted port relation `Trav P` | `exact_full_abstraction` |
| bounded routes (`≤ ℓ`) | the least-weight ("tropical") port relation | `bounded_full_abstraction` |
| unbounded reachability | the Boolean port relation | `reach_full_abstraction` |

Each row is coarser than the one above (`minEq_of_eq`, `boolEq_of_minEq`), strictly
(`Example.short_long`, `Example.short_both`).  The bounded-route quotient is the canonical record of
`Retention` for that class (`bounded_restates`), so every hidden condition such experiments settle
factors through the least-weight port relation (`concealment`), and that relation is recoverable
(`port_recoverable`).

**Concealment is single-time** (`Trap.same_exterior_now_different_future`).  A trap passes gas only
when dry.  Depths `1` and `2` give the same port relation, hence the same answer to every bench
experiment now; under a declared loss law A10's future equivalence separates them.  The critic proves
more: under that law future equivalence is equality of depth (`Critic.TrapTime.trap_fut_iff`), so
repeated observation while waiting recovers the depth exactly.  Waiting is an experiment.
-/

set_option autoImplicit false

namespace B3A11.Interfaces

open Cascade.Excursion Cascade.Observation B3A11.Passage B3A11.Retention

variable {V : Type}

/-- Positive weights: every passage has weight at least one. -/
def Pos (F : WRel V) : Prop := ∀ j x y, F j x y → 1 ≤ j

/-- The empty relation: no passages. -/
def none : WRel V := fun _ _ _ => False

theorem pos_union {F G : WRel V} (hF : Pos F) (hG : Pos G) : Pos (union F G) := by
  rintro j x y (h | h)
  · exact hF j x y h
  · exact hG j x y h

theorem pos_trav {P : WRel V} {Face : V → Prop} (hP : Pos P) : Pos (Trav P Face) := by
  rintro k x y ⟨-, -, j, m, r, rfl, h, -⟩
  have := hP j x m h
  omega

/-! ## Domination of walks -/

/-- **Domination**: if every `F`-passage has a `G`-passage of no greater weight between the same
vertices, every `F`-walk has a `G`-walk of no greater weight; a walk of positive weight stays one when
`G` is positive. -/
theorem dominate {F G : WRel V} (h : ∀ j x y, F j x y → ∃ j' ≤ j, G j' x y) {k : Nat} {a b : V}
    (w : WSteps F k a b) : ∃ k', k' ≤ k ∧ (0 < k → Pos G → 0 < k') ∧ WSteps G k' a b := by
  induction w with
  | nil a => exact ⟨0, le_refl _, fun h => absurd h (lt_irrefl 0), .nil a⟩
  | @cons j k x m y hf _ ih =>
    obtain ⟨j', hj', hg⟩ := h j x m hf
    obtain ⟨k', hk', -, w'⟩ := ih
    refine ⟨j' + k', by omega, fun _ hpos => ?_, .cons hg w'⟩
    have := hpos j' x m hg
    omega

/-- Forgetting weights. -/
theorem forget {F G : WRel V} (h : ∀ j x y, F j x y → ∃ j', G j' x y) {k : Nat} {a b : V}
    (w : WSteps F k a b) : ∃ k', (0 < k → Pos G → 0 < k') ∧ WSteps G k' a b := by
  induction w with
  | nil a => exact ⟨0, fun h => absurd h (lt_irrefl 0), .nil a⟩
  | @cons j k x m y hf _ ih =>
    obtain ⟨j', hg⟩ := h j x m hf
    obtain ⟨k', -, w'⟩ := ih
    refine ⟨j' + k', fun _ hpos => ?_, .cons hg w'⟩
    have := hpos j' x m hg
    omega

/-! ## Three exterior question classes -/

/-- An exact-length route question: a walk of exactly `k` from `S` to `T`. -/
def ExactRoute (F : WRel V) (S T : V → Prop) (k : Nat) : Prop := ∃ a c, S a ∧ T c ∧ WSteps F k a c

/-- Unbounded reachability by a nonempty walk. -/
def Reach (F : WRel V) (S T : V → Prop) : Prop := ∃ a c k, S a ∧ T c ∧ 1 ≤ k ∧ WSteps F k a c

/-- The three port summaries of a part. -/
def MinEq (F G : WRel V) : Prop :=
  (∀ j x y, F j x y → ∃ j' ≤ j, G j' x y) ∧ (∀ j x y, G j x y → ∃ j' ≤ j, F j' x y)

def BoolEq (F G : WRel V) : Prop := ∀ x y, (∃ j, F j x y) ↔ (∃ j, G j x y)

/-- The bounded port record as a function: which faces are joined through the part within `ℓ`. -/
def portBound (P : WRel V) (Face : V → Prop) (x y : V) (ℓ : Nat) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ ℓ ∧ Trav P Face k x y

/-- A legitimate experimental context for the part: passages avoid its interior and are positive. -/
structure Context (In : V → Prop) where
  rel : WRel V
  avoids : CtxOf rel In
  pos : Pos rel

/-- **The three quotients form a chain**: equal weighted ports have equal least weights, and equal least
weights have equal Boolean ports. -/
theorem minEq_of_eq {F G : WRel V} (h : ∀ j x y, F j x y ↔ G j x y) : MinEq F G :=
  ⟨fun j x y hf => ⟨j, le_refl _, (h j x y).1 hf⟩, fun j x y hg => ⟨j, le_refl _, (h j x y).2 hg⟩⟩

theorem boolEq_of_minEq {F G : WRel V} (h : MinEq F G) : BoolEq F G := fun x y =>
  ⟨fun ⟨j, hf⟩ => let ⟨j', _, hg⟩ := h.1 j x y hf; ⟨j', hg⟩,
   fun ⟨j, hg⟩ => let ⟨j', _, hf⟩ := h.2 j x y hg; ⟨j', hf⟩⟩

/-! ### Soundness: equal summaries give equal exterior answers in every context -/

section Soundness
variable {In Face : V → Prop} {C P P' : WRel V}

theorem exact_sound (hP : PartOf P In Face) (hP' : PartOf P' In Face) (hC : CtxOf C In)
    (h : ∀ j x y, Trav P Face j x y ↔ Trav P' Face j x y) {S T : V → Prop}
    (hS : ∀ a, S a → ¬ In a) (hT : ∀ c, T c → ¬ In c) (k : Nat) :
    ExactRoute (union C P) S T k ↔ ExactRoute (union C P') S T k := by
  constructor
  · rintro ⟨a, c, ha, hc, w⟩
    exact ⟨a, c, ha, hc, (plug_congr hP hP' hC h (hS a ha) (hT c hc)).1 w⟩
  · rintro ⟨a, c, ha, hc, w⟩
    exact ⟨a, c, ha, hc, (plug_congr hP hP' hC h (hS a ha) (hT c hc)).2 w⟩

private theorem bounded_sound_dir (hP : PartOf P In Face) (hP' : PartOf P' In Face)
    (hC : CtxOf C In) (hCp : Pos C) (hpos' : Pos P')
    (h : ∀ j x y, Trav P Face j x y → ∃ j' ≤ j, Trav P' Face j' x y) {S T : V → Prop}
    (hS : ∀ a, S a → ¬ In a) (hT : ∀ c, T c → ¬ In c) {ℓ : Nat}
    (r : RouteW (union C P) S T ℓ) : RouteW (union C P') S T ℓ := by
  obtain ⟨a, c, k, ha, hc, h1, h2, w⟩ := r
  rw [plug hP hC (hS a ha) (hT c hc)] at w
  obtain ⟨k', hk', hpos, w'⟩ := dominate (G := union C (Trav P' Face)) (by
    rintro j x y (hx | hx)
    · exact ⟨j, le_refl _, Or.inl hx⟩
    · obtain ⟨j', hj', ht⟩ := h j x y hx
      exact ⟨j', hj', Or.inr ht⟩) w
  have : 0 < k' := hpos (by omega) (pos_union hCp (pos_trav hpos'))
  exact ⟨a, c, k', ha, hc, by omega, by omega, (plug hP' hC (hS a ha) (hT c hc)).2 w'⟩

theorem bounded_sound (hP : PartOf P In Face) (hP' : PartOf P' In Face) (hC : CtxOf C In)
    (hCp : Pos C) (hpos : Pos P) (hpos' : Pos P') (h : MinEq (Trav P Face) (Trav P' Face))
    {S T : V → Prop} (hS : ∀ a, S a → ¬ In a) (hT : ∀ c, T c → ¬ In c) (ℓ : Nat) :
    RouteW (union C P) S T ℓ ↔ RouteW (union C P') S T ℓ :=
  ⟨bounded_sound_dir hP hP' hC hCp hpos' h.1 hS hT, bounded_sound_dir hP' hP hC hCp hpos h.2 hS hT⟩

private theorem reach_sound_dir (hP : PartOf P In Face) (hP' : PartOf P' In Face)
    (hC : CtxOf C In) (hCp : Pos C) (hpos' : Pos P')
    (h : ∀ x y, (∃ j, Trav P Face j x y) → ∃ j, Trav P' Face j x y) {S T : V → Prop}
    (hS : ∀ a, S a → ¬ In a) (hT : ∀ c, T c → ¬ In c) (r : Reach (union C P) S T) :
    Reach (union C P') S T := by
  obtain ⟨a, c, k, ha, hc, h1, w⟩ := r
  rw [plug hP hC (hS a ha) (hT c hc)] at w
  obtain ⟨k', hpos, w'⟩ := forget (G := union C (Trav P' Face)) (by
    rintro j x y (hx | hx)
    · exact ⟨j, Or.inl hx⟩
    · obtain ⟨j', ht⟩ := h x y ⟨j, hx⟩
      exact ⟨j', Or.inr ht⟩) w
  have : 0 < k' := hpos (by omega) (pos_union hCp (pos_trav hpos'))
  exact ⟨a, c, k', ha, hc, by omega, (plug hP' hC (hS a ha) (hT c hc)).2 w'⟩

theorem reach_sound (hP : PartOf P In Face) (hP' : PartOf P' In Face) (hC : CtxOf C In)
    (hCp : Pos C) (hpos : Pos P) (hpos' : Pos P') (h : BoolEq (Trav P Face) (Trav P' Face))
    {S T : V → Prop} (hS : ∀ a, S a → ¬ In a) (hT : ∀ c, T c → ¬ In c) :
    Reach (union C P) S T ↔ Reach (union C P') S T :=
  ⟨reach_sound_dir hP hP' hC hCp hpos' (fun x y => (h x y).1) hS hT,
    reach_sound_dir hP' hP hC hCp hpos (fun x y => (h x y).2) hS hT⟩

end Soundness

/-! ### Completeness: the empty context already separates different summaries -/

section Completeness
variable {In Face : V → Prop} {P : WRel V}

theorem none_ctx (In : V → Prop) : CtxOf (none : WRel V) In := fun _ _ _ h => h.elim
theorem none_pos : Pos (none : WRel V) := fun _ _ _ h => h.elim

theorem walk_none_iff {k : Nat} {a b : V} : WSteps (union none P) k a b ↔ WSteps P k a b :=
  ⟨fun w => w.mono fun _ _ _ h => h.resolve_left id, fun w => w.mono fun _ _ _ h => Or.inr h⟩

/-- A nonempty walk of the part between interface vertices is a port traversal. -/
theorem trav_of_walk {k : Nat} {x y : V} (hx : Face x) (hy : Face y) (hk : 1 ≤ k)
    (w : WSteps P k x y) : Trav P Face k x y := by
  cases w with
  | nil => omega
  | @cons j r _ m _ hp w' => exact ⟨hx, hy, j, m, r, rfl, hp, w'⟩

theorem exact_empty_iff {x y : V} (hx : Face x) (hy : Face y) {k : Nat} (hk : 1 ≤ k) :
    ExactRoute (union none P) (· = x) (· = y) k ↔ Trav P Face k x y := by
  constructor
  · rintro ⟨a, c, rfl, rfl, w⟩
    exact trav_of_walk hx hy hk (walk_none_iff.1 w)
  · intro h
    exact ⟨x, y, rfl, rfl, walk_none_iff.2 (trav_walk h)⟩

theorem bounded_empty_iff {x y : V} (hx : Face x) (hy : Face y) {ℓ : Nat} :
    RouteW (union none P) (· = x) (· = y) ℓ ↔ portBound P Face x y ℓ := by
  constructor
  · rintro ⟨a, c, k, rfl, rfl, h1, h2, w⟩
    exact ⟨k, h1, h2, trav_of_walk hx hy h1 (walk_none_iff.1 w)⟩
  · rintro ⟨k, h1, h2, h⟩
    exact ⟨x, y, k, rfl, rfl, h1, h2, walk_none_iff.2 (trav_walk h)⟩

theorem reach_empty_iff {x y : V} (hx : Face x) (hy : Face y) (hpos : Pos P) :
    Reach (union none P) (· = x) (· = y) ↔ ∃ j, Trav P Face j x y := by
  constructor
  · rintro ⟨a, c, k, rfl, rfl, h1, w⟩
    exact ⟨k, trav_of_walk hx hy h1 (walk_none_iff.1 w)⟩
  · rintro ⟨j, h⟩
    exact ⟨x, y, j, rfl, rfl, pos_trav hpos j x y h, walk_none_iff.2 (trav_walk h)⟩

end Completeness

/-! ### Full abstraction for the three classes -/

section FullAbstraction
variable {In Face : V → Prop} {P P' : WRel V}

/-- Interface vertices are not interior. -/
def Disjoint (In Face : V → Prop) : Prop := ∀ x, Face x → ¬ In x

theorem exact_full_abstraction (hd : Disjoint In Face) (hP : PartOf P In Face)
    (hP' : PartOf P' In Face) (hpos : Pos P) (hpos' : Pos P') :
    (∀ C : Context In, ∀ S T : V → Prop, (∀ a, S a → ¬ In a) → (∀ c, T c → ¬ In c) → ∀ k,
        ExactRoute (union C.rel P) S T k ↔ ExactRoute (union C.rel P') S T k) ↔
      ∀ j x y, Trav P Face j x y ↔ Trav P' Face j x y := by
  constructor
  · intro h j x y
    constructor
    · intro ht
      have ⟨hx, hy, _⟩ := ht
      have hj := pos_trav hpos j x y ht
      exact (exact_empty_iff hx hy hj).1 ((h ⟨none, none_ctx In, none_pos⟩ (· = x) (· = y)
        (fun a (ha : a = x) => ha ▸ hd x hx) (fun c (hc : c = y) => hc ▸ hd y hy) j).1 ((exact_empty_iff hx hy hj).2 ht))
    · intro ht
      have ⟨hx, hy, _⟩ := ht
      have hj := pos_trav hpos' j x y ht
      exact (exact_empty_iff hx hy hj).1 ((h ⟨none, none_ctx In, none_pos⟩ (· = x) (· = y)
        (fun a (ha : a = x) => ha ▸ hd x hx) (fun c (hc : c = y) => hc ▸ hd y hy) j).2 ((exact_empty_iff hx hy hj).2 ht))
  · intro h C S T hS hT k
    exact exact_sound hP hP' C.avoids h hS hT k

/-- **Bounded-route full abstraction**: a hidden part is indistinguishable from another by every
bounded exterior route question in every context iff the two have the same least-weight port
relation. -/
theorem bounded_full_abstraction (hd : Disjoint In Face) (hP : PartOf P In Face)
    (hP' : PartOf P' In Face) (hpos : Pos P) (hpos' : Pos P') :
    (∀ C : Context In, ∀ S T : V → Prop, (∀ a, S a → ¬ In a) → (∀ c, T c → ¬ In c) → ∀ ℓ,
        RouteW (union C.rel P) S T ℓ ↔ RouteW (union C.rel P') S T ℓ) ↔
      MinEq (Trav P Face) (Trav P' Face) := by
  constructor
  · intro h
    have key : ∀ x y, Face x → Face y → ∀ ℓ, portBound P Face x y ℓ ↔ portBound P' Face x y ℓ :=
      fun x y hx hy ℓ => by
        rw [← bounded_empty_iff hx hy, ← bounded_empty_iff hx hy]
        exact h ⟨none, none_ctx In, none_pos⟩ _ _ (fun a (ha : a = x) => ha ▸ hd x hx)
          (fun c (hc : c = y) => hc ▸ hd y hy) ℓ
    constructor
    · intro j x y ht
      have ⟨hx, hy, _⟩ := ht
      obtain ⟨k, -, hk, ht'⟩ := (key x y hx hy j).1 ⟨j, pos_trav hpos j x y ht, le_refl _, ht⟩
      exact ⟨k, hk, ht'⟩
    · intro j x y ht
      have ⟨hx, hy, _⟩ := ht
      obtain ⟨k, -, hk, ht'⟩ := (key x y hx hy j).2 ⟨j, pos_trav hpos' j x y ht, le_refl _, ht⟩
      exact ⟨k, hk, ht'⟩
  · intro h C S T hS hT ℓ
    exact bounded_sound hP hP' C.avoids C.pos hpos hpos' h hS hT ℓ

theorem reach_full_abstraction (hd : Disjoint In Face) (hP : PartOf P In Face)
    (hP' : PartOf P' In Face) (hpos : Pos P) (hpos' : Pos P') :
    (∀ C : Context In, ∀ S T : V → Prop, (∀ a, S a → ¬ In a) → (∀ c, T c → ¬ In c) →
        (Reach (union C.rel P) S T ↔ Reach (union C.rel P') S T)) ↔
      BoolEq (Trav P Face) (Trav P' Face) := by
  constructor
  · intro h x y
    constructor
    · rintro ⟨j, ht⟩
      have ⟨hx, hy, _⟩ := ht
      rw [← reach_empty_iff hx hy hpos']
      exact (h ⟨none, none_ctx In, none_pos⟩ _ _ (fun a (ha : a = x) => ha ▸ hd x hx)
        (fun c (hc : c = y) => hc ▸ hd y hy)).1 ((reach_empty_iff hx hy hpos).2 ⟨j, ht⟩)
    · rintro ⟨j, ht⟩
      have ⟨hx, hy, _⟩ := ht
      rw [← reach_empty_iff hx hy hpos]
      exact (h ⟨none, none_ctx In, none_pos⟩ _ _ (fun a (ha : a = x) => ha ▸ hd x hx)
        (fun c (hc : c = y) => hc ▸ hd y hy)).2 ((reach_empty_iff hx hy hpos').2 ⟨j, ht⟩)
  · intro h C S T hS hT
    exact reach_sound hP hP' C.avoids C.pos hpos hpos' h hS hT

end FullAbstraction

/-! ## Hidden conditions: what exterior experimentation can establish -/

section Hidden
variable {Cfg : Type} {In Face : V → Prop} (part : Cfg → WRel V)

/-- A bounded exterior experiment: a context, exterior endpoint sets and a bound. -/
structure Experiment (In : V → Prop) where
  ctx : Context In
  S : V → Prop
  T : V → Prop
  hS : ∀ a, S a → ¬ In a
  hT : ∀ c, T c → ¬ In c
  bound : Nat

/-- The outcome of an exterior experiment on the whole with the part in configuration `c`. -/
def outcome (e : Experiment In) (c : Cfg) : Prop := RouteW (union e.ctx.rel (part c)) e.S e.T e.bound

theorem minEq_iff_portBound {P P' : WRel V} (hpos : Pos P) (hpos' : Pos P') :
    MinEq (Trav P Face) (Trav P' Face) ↔ portBound P Face = portBound P' Face := by
  constructor
  · intro h
    funext x y ℓ
    apply propext
    constructor
    · rintro ⟨k, h1, h2, ht⟩
      obtain ⟨k', hk', ht'⟩ := h.1 k x y ht
      exact ⟨k', pos_trav hpos' k' x y ht', by omega, ht'⟩
    · rintro ⟨k, h1, h2, ht⟩
      obtain ⟨k', hk', ht'⟩ := h.2 k x y ht
      exact ⟨k', pos_trav hpos k' x y ht', by omega, ht'⟩
  · intro h
    constructor
    · intro j x y ht
      have : portBound P Face x y j := ⟨j, pos_trav hpos j x y ht, le_refl _, ht⟩
      rw [h] at this
      obtain ⟨k, -, hk, ht'⟩ := this
      exact ⟨k, hk, ht'⟩
    · intro j x y ht
      have : portBound P' Face x y j := ⟨j, pos_trav hpos' j x y ht, le_refl _, ht⟩
      rw [← h] at this
      obtain ⟨k, -, hk, ht'⟩ := this
      exact ⟨k, hk, ht'⟩

/-- **The least-weight port record restates the canonical record of all bounded exterior
experiments** (`Cascade.Agreement.view`), on any family of configurations. -/
theorem bounded_restates (hd : Disjoint In Face) (hP : ∀ c, PartOf (part c) In Face)
    (hpos : ∀ c, Pos (part c)) (Γ : Set Cfg) :
    Restates Γ (fun c => portBound (part c) Face) (Cascade.Agreement.view (outcome (In := In) part)) := by
  rw [restates_iff]
  intro c _ c' _
  rw [← minEq_iff_portBound (hpos c) (hpos c'),
    ← bounded_full_abstraction hd (hP c) (hP c') (hpos c) (hpos c')]
  constructor
  · intro h
    funext e
    exact propext (h e.ctx e.S e.T e.hS e.hT e.bound)
  · intro h C S T hS hT ℓ
    exact iff_of_eq (congrFun h ⟨C, S, T, hS, hT, ℓ⟩)

/-- **Concealment.**  Any question about the hidden configuration that bounded exterior
experimentation settles on a family is already settled by the least-weight port record. -/
theorem concealment (hd : Disjoint In Face) (hP : ∀ c, PartOf (part c) In Face)
    (hpos : ∀ c, Pos (part c)) {Γ : Set Cfg} {A : Type} {q : Cfg → A}
    (h : Resolves Γ (Cascade.Agreement.view (outcome (In := In) part)) q) :
    Resolves Γ (fun c => portBound (part c) Face) q :=
  (bounded_restates part hd hP hpos Γ).1.trans h

/-- …and the port record is itself exterior-recoverable. -/
theorem port_recoverable (hd : Disjoint In Face) (hP : ∀ c, PartOf (part c) In Face)
    (hpos : ∀ c, Pos (part c)) (Γ : Set Cfg) :
    Resolves Γ (Cascade.Agreement.view (outcome (In := In) part)) (fun c => portBound (part c) Face) :=
  (bounded_restates part hd hP hpos Γ).2

end Hidden

/-! ## Separations and a hidden trap -/

/-- The end of a walk is its start or the target of some passage. -/
theorem walk_end {F : WRel V} {Q : V → Prop} (hQ : ∀ j a b, F j a b → Q b) {k : Nat} {a b : V}
    (w : WSteps F k a b) : a = b ∨ Q b := by
  induction w with
  | nil a => exact Or.inl rfl
  | cons hf _ ih =>
    rcases ih with rfl | h
    · exact Or.inr (hQ _ _ _ hf)
    · exact Or.inr h

namespace Example

/-- Faces `0`, `1`; interior `2`, `3`. -/
def In : Fin 4 → Prop := fun x => x = 2 ∨ x = 3
def Face : Fin 4 → Prop := fun x => x = 0 ∨ x = 1

/-- A direct passage `0 → 1`. -/
def short : WRel (Fin 4) := fun j x y => j = 1 ∧ x = 0 ∧ y = 1
/-- A passage `0 → 2 → 1` through the interior. -/
def long : WRel (Fin 4) := fun j x y => j = 1 ∧ ((x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 1))
/-- Both. -/
def both : WRel (Fin 4) := union short long

theorem short_no_out {j : Nat} {y : Fin 4} : ¬ short j 1 y := by
  rintro ⟨-, h, -⟩; exact absurd h (by decide)

theorem trav_short_iff {k : Nat} {x y : Fin 4} : Trav short Face k x y ↔ k = 1 ∧ x = 0 ∧ y = 1 := by
  constructor
  · rintro ⟨-, -, j, m, r, rfl, ⟨rfl, rfl, rfl⟩, w⟩
    cases w with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons h _ => exact absurd h short_no_out
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨Or.inl rfl, Or.inr rfl, 1, 1, 0, rfl, ⟨rfl, rfl, rfl⟩, .nil 1⟩

theorem trav_long_two : Trav long Face 2 0 1 :=
  ⟨Or.inl rfl, Or.inr rfl, 1, 2, 1, rfl, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩,
    single ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩

theorem trav_long_pos {k : Nat} {x y : Fin 4} (h : Trav long Face k x y) : 2 ≤ k := by
  obtain ⟨hx, hy, j, m, r, rfl, ⟨rfl, hxm⟩, w⟩ := h
  rcases hxm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases w with
    | nil => exact absurd hy (by simp [Face])
    | cons h _ => obtain ⟨rfl, _⟩ := h; omega
  · exact absurd hx (by simp [Face])

theorem short_pos : Pos short := fun _ _ _ h => h.1.ge
theorem long_pos : Pos long := fun _ _ _ h => h.1.ge

/-- **Same Boolean port relation, different least weights**: unbounded reachability cannot separate a
direct passage from a passage through the hidden interior; a bound of one can. -/
theorem short_long :
    BoolEq (Trav short Face) (Trav long Face) ∧ ¬ MinEq (Trav short Face) (Trav long Face) := by
  constructor
  · intro x y
    constructor
    · rintro ⟨j, h⟩
      obtain ⟨-, rfl, rfl⟩ := trav_short_iff.1 h
      exact ⟨2, trav_long_two⟩
    · rintro ⟨j, h⟩
      obtain ⟨hx, hy, j', m, r, rfl, ⟨rfl, hxm⟩, w⟩ := h
      refine ⟨1, trav_short_iff.2 ⟨rfl, ?_⟩⟩
      rcases hxm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases w with
        | nil => exact absurd hy (by simp [Face])
        | cons h w' =>
          obtain ⟨-, ⟨h1, -⟩ | ⟨-, rfl⟩⟩ := h
          · exact absurd h1 (by decide)
          · cases w' with
            | nil => exact ⟨rfl, rfl⟩
            | cons h _ =>
              obtain ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := h <;> exact absurd h1 (by decide)
      · exact absurd hx (by simp [Face])
  · rintro ⟨h, -⟩
    obtain ⟨j', hj', ht⟩ := h 1 0 1 (trav_short_iff.2 ⟨rfl, rfl, rfl⟩)
    have := trav_long_pos ht
    omega

/-- **Same least weights, different exact weights**: every bounded exterior question treats `short`
and `both` alike, while the exact-length question "a route of exactly two?" separates them. -/
theorem short_both :
    MinEq (Trav short Face) (Trav both Face) ∧
      ¬ (∀ j x y, Trav short Face j x y ↔ Trav both Face j x y) := by
  have hsb : ∀ {j x y}, Trav short Face j x y → Trav both Face j x y := by
    rintro j x y ⟨hx, hy, i, m, r, rfl, hp, w⟩
    exact ⟨hx, hy, i, m, r, rfl, Or.inl hp, w.mono fun _ _ _ h => Or.inl h⟩
  refine ⟨⟨fun j x y h => ⟨j, le_refl _, hsb h⟩, ?_⟩, ?_⟩
  · intro j x y h
    have hj := pos_trav (pos_union short_pos long_pos) j x y h
    obtain ⟨hx, hy, i, m, r, rfl, hp, w⟩ := h
    have hQ : ∀ j a b, both j a b → b = 1 ∨ b = 2 := by
      rintro j a b (⟨-, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩) <;> simp
    have hy1 : y = 1 := by
      have hy' : y = 1 ∨ y = 2 := by
        rcases walk_end hQ w with rfl | h'
        · exact hQ _ _ _ hp
        · exact h'
      rcases hy' with h' | h'
      · exact h'
      · exact absurd (h' ▸ hy) (by simp [Face])
    have hx0 : x = 0 := by
      rcases hp with ⟨-, rfl, -⟩ | ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
      · rfl
      · rfl
      · exact absurd hx (by simp [Face])
    subst hy1; subst hx0
    exact ⟨1, hj, trav_short_iff.2 ⟨rfl, rfl, rfl⟩⟩
  · intro h
    have : Trav both Face 2 0 1 := by
      obtain ⟨hx, hy, i, m, r, he, hp, w⟩ := trav_long_two
      exact ⟨hx, hy, i, m, r, he, Or.inr hp, w.mono fun _ _ _ h => Or.inr h⟩
    have := trav_short_iff.1 ((h 2 0 1).2 this)
    omega

end Example

/-! ### A trap whose depth is hidden -/

namespace Trap

def In : Fin 3 → Prop := fun x => x = 2
def Face : Fin 3 → Prop := fun x => x = 0 ∨ x = 1

/-- The trap at depth `d`: gas passes `0 → 2 → 1` only when it is dry. -/
def part (d : Nat) : WRel (Fin 3) := fun j x y => d = 0 ∧ j = 1 ∧ ((x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 1))

theorem disjoint : Disjoint In Face := by intro x hx; simp only [In, Face] at *; omega
theorem partOf (d : Nat) : PartOf (part d) In Face := by
  rintro j x y ⟨-, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [In, Face]
theorem pos (d : Nat) : Pos (part d) := fun _ _ _ h => h.2.1.ge

theorem portBound_wet {d : Nat} (hd : d ≠ 0) : portBound (part d) Face = fun _ _ _ => False := by
  funext x y ℓ
  apply propext
  constructor
  · rintro ⟨k, -, -, -, -, j, m, r, -, ⟨h, -⟩, -⟩
    exact hd h
  · exact False.elim

/-- Evaporation: depth falls by one per step (a declared loss law). -/
def evaporate (d : Nat) (_ : Unit) : Nat := d - 1
/-- The present question: does gas pass? -/
def passes (d : Nat) : Bool := decide (d = 0)

/-- **The same answer to every exterior experiment now, different answers later.**  Depths `1` and `2`
have the same port record, so (by `bounded_restates`) every bounded exterior experiment in every
context answers alike; under evaporation, A10's future equivalence separates them. -/
theorem same_exterior_now_different_future :
    portBound (part 1) Face = portBound (part 2) Face ∧
      Cascade.Agreement.view (outcome (In := In) part) 1 = Cascade.Agreement.view (outcome (In := In) part) 2 ∧
      ¬ CascadeResearch.Revision.Fut evaporate passes Set.univ 1 2 := by
  have hport : portBound (part 1) Face = portBound (part 2) Face := by
    rw [portBound_wet (by decide), portBound_wet (by decide)]
  refine ⟨hport, ?_, ?_⟩
  · exact (bounded_restates part disjoint partOf pos Set.univ).1 1 trivial 2 trivial hport
  · intro h
    have := h [()] (by simp)
    simp [CascadeResearch.Revision.runOps, evaporate, passes] at this

/-- Within a horizon of one step, depths `2` and `3` agree.  (Over all horizons they do not: the
critic's `TrapTime.trap_fut_iff` shows future equivalence is equality of depth.) -/
theorem two_three_one_step :
    ∀ w : List Unit, w.length ≤ 1 →
      passes (CascadeResearch.Revision.runOps evaporate 2 w) =
        passes (CascadeResearch.Revision.runOps evaporate 3 w) := by
  intro w hw
  match w, hw with
  | [], _ => rfl
  | [()], _ => rfl

end Trap

end B3A11.Interfaces
