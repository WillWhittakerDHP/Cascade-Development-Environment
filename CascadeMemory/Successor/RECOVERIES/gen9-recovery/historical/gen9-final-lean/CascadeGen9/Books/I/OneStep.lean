import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».Cascade

/-!
# Book I · One-step participation at a stated grain (1March03 candidate)

STATUS: 1March03 Steward construction **r2** — the frozen r1 (FREEZE.json ce02783c…) plus an additive
post-freeze revision from the stage-3 regression (step-level modularity P3s), proposed, **not seated**. Imports only the pinned
inherited `Cascade` (for `Cascade.Determination` and `Cascade.QuestionStatus`) and Mathlib through
it. It does not import the 1March01 `Attribution` chapter or the MathTest11 trial.

## Question

What warrants using a relation between two candidate bearers as **one step** at a stated grain,
including when one endpoint is a composite treated as a unit?

## Account (what is stipulated, what is derived)

* **Stipulated structure.** A grain is a type `B` of candidate bearers. An account (a "world")
  supplies an ordered relation `r : B → B → Prop`: `r a b` is the claim that `a` stands to `b` in
  one step *at this grain*. Nothing about kinds, parthood or physical flow is assumed.
* **Route through permitted intermediates** (`RouteVia r I a b`): a finite chain of steps from `a`
  to `b` whose interior members lie in `I`. A route through anything is `Relation.TransGen r`.
* **Operational meaning of "one step" (derived).** `r a b` holds exactly when `a` reaches `b` with
  *no* permitted intermediate (`direct_iff_routeVia_empty`), equivalently when the connection
  survives withdrawing every other bearer of the grain (`direct_iff_robust`). A route through `m`
  can be severed by withdrawing `m` (`Examples.route_severed`). These are statements inside one
  account. A blocking/sealing/removal inference about an intervention additionally needs the
  modularity premise P3 (`ModularIntervention`, `step_survives_modular`).
* **Grain.** Directness is relative to the bearers registered at the grain. Projecting a finer
  grain `C` to a coarser `B` by `π : C → B` gives `Proj π s`, the coarse relation realized by some
  fine step between distinct wholes. A fine route whose last leg is internal to one whole is a
  coarse direct step (`proj_of_step_into_whole`), while the fine grain has no direct step
  (`Examples.fine_route_coarse_direct`).
* **Lifting is a premise, not a consequence.** A coarse step relation is inferred from a
  constituent relation only under a named lift law; the existential `LiftLaw` (P1) is one choice,
  `ProjAll` another, and they differ on the same record (`Examples.lift_law_choice_matters`). Any
  functional law throughout a family makes the fine record determine the coarse steps
  (`law_determines`); with no law, two accounts with the same fine record can differ at the coarse
  grain (`Examples.no_lift_conflates`). Descending from a whole-level step to a particular
  constituent pair is not licensed by the law (`Examples.descent_unsettled`).
* **Agreement at the question asked.** For a yes/no query, agreement is `↔` (`AgreeProp`). Two
  accounts can agree on connection (`Connected`) and disagree on the ordered step
  (`Examples.connection_agrees_direction_differs`). Comparing families by the union of their step
  sets loses which steps occur together (`Examples.union_loses_jointness`).
* **Direction controls** (queue item 7): a two-way account, a family split between opposite one-way
  accounts and a family confined to `a → b` all settle connection and differ on the ordered
  questions (`Examples.direction_controls`). A record that reports only connection conflates the
  split family on direction (`Examples.connection_record_not_determines_direction`); a record of
  the ordered steps determines it. An observed traversal warrants a route (P2a); reading it as a
  step is the further premise P2b (`TraversalRealizes`), and even then the reverse stays open
  (`Examples.traversal_by_route_leaves_step_mixed`, `Examples.entailed_of_traversal`,
  `Examples.observed_traversal_not_determines_reverse`). A direction seen under one operating
  condition does not transfer to another (`Examples.test_direction_not_transferred`).

No axiom, `sorry` or placeholder is used.
-/

namespace CascadeGen9.BookI.OneStep

universe u v w

open Cascade

section General

variable {B : Type u}

/-- A chain of `r`-steps from `a` to `b` whose interior members lie in `I` (every step lands either
in `I` or at the endpoint `b`). -/
def RouteVia (r : B → B → Prop) (I : Set B) (a b : B) : Prop :=
  Relation.TransGen (fun x y => r x y ∧ (y = b ∨ y ∈ I)) a b

/-- A route through any intermediates. -/
def Route (r : B → B → Prop) (a b : B) : Prop := Relation.TransGen r a b

/-- Undirected connection at the grain: a step one way or the other. -/
def Connected (r : B → B → Prop) (a b : B) : Prop := r a b ∨ r b a

/-- The set of ordered steps of an account. -/
def steps (r : B → B → Prop) : Set (B × B) := {p | r p.1 p.2}

/-- Monotonicity of `Relation.TransGen` in the relation (local helper). -/
theorem transGen_of_imp {r p : B → B → Prop} (hrp : ∀ x y, r x y → p x y) {a b : B}
    (h : Relation.TransGen r a b) : Relation.TransGen p a b := by
  induction h with
  | single h => exact Relation.TransGen.single (hrp _ _ h)
  | tail _ h ih => exact Relation.TransGen.tail ih (hrp _ _ h)

theorem route_of_direct {r : B → B → Prop} {a b : B} (h : r a b) : Route r a b :=
  Relation.TransGen.single h

theorem routeVia_mono {r : B → B → Prop} {I J : Set B} (hIJ : I ⊆ J) {a b : B}
    (h : RouteVia r I a b) : RouteVia r J a b :=
  transGen_of_imp (fun _ _ hxy => ⟨hxy.1, hxy.2.imp_right (fun h => hIJ h)⟩) h

theorem routeVia_route {r : B → B → Prop} {I : Set B} {a b : B} (h : RouteVia r I a b) :
    Route r a b :=
  transGen_of_imp (fun _ _ hxy => hxy.1) h

/-- **Operational meaning of one step.** A step holds exactly when the target is reached with no
permitted intermediate. -/
theorem direct_iff_routeVia_empty (r : B → B → Prop) (a b : B) :
    r a b ↔ RouteVia r ∅ a b := by
  constructor
  · intro h; exact Relation.TransGen.single ⟨h, Or.inl rfl⟩
  · intro h
    obtain ⟨c, ⟨hac, hc⟩, _⟩ := Relation.TransGen.head'_iff.mp h
    rcases hc with rfl | hc
    · exact hac
    · exact absurd hc (Set.notMem_empty c)

/-- A route with every intermediate permitted is a route. -/
theorem routeVia_univ_iff (r : B → B → Prop) (a b : B) :
    RouteVia r Set.univ a b ↔ Route r a b := by
  constructor
  · exact routeVia_route
  · intro h
    exact transGen_of_imp (fun _ _ hr => ⟨hr, Or.inr (Set.mem_univ _)⟩) h

/-- **Robustness characterization.** A step at the grain is exactly a connection that survives any
restriction of the permitted intermediates (including withdrawing all of them). -/
theorem direct_iff_robust (r : B → B → Prop) (a b : B) :
    r a b ↔ ∀ I : Set B, RouteVia r I a b := by
  constructor
  · intro h I
    exact routeVia_mono (Set.empty_subset I) ((direct_iff_routeVia_empty r a b).mp h)
  · intro h; exact (direct_iff_routeVia_empty r a b).mpr (h ∅)

/-- **Modularity of an intervention (a premise, P3).** `r'` is the account after an intervention on
the bearer `m` (removing, sealing or blocking it) that leaves every step not involving `m`
unchanged. `direct_iff_robust` is a statement inside one fixed account; it supports a claim about
interventions only together with this premise. A physical intervention that redistributes the
conditions on other bearers (e.g. sealing one opening shifts pressures elsewhere) is not modular. -/
def ModularIntervention (r r' : B → B → Prop) (m : B) : Prop :=
  ∀ x y, x ≠ m → y ≠ m → (r' x y ↔ r x y)

/-- Under a modular intervention on `m`, a step between two other bearers survives. -/
theorem step_survives_modular {r r' : B → B → Prop} {m a b : B}
    (hM : ModularIntervention r r' m) (ha : a ≠ m) (hb : b ≠ m) (h : r a b) : r' a b :=
  (hM a b ha hb).mpr h

/-- Without modularity nothing follows: an intervention on `m` that removes every step (a
non-modular one) loses the step `a → b` although neither endpoint is `m`. -/
theorem step_lost_without_modularity {r : B → B → Prop} {m a b : B}
    (ha : a ≠ m) (hb : b ≠ m) (h : r a b) :
    ¬ ModularIntervention r (fun _ _ => False) m ∧ ¬ (fun _ _ : B => False) a b :=
  ⟨fun hM => (hM a b ha hb).mpr h, id⟩

/-- **Step-level modularity (P3s; added in post-freeze revision r2, 1March03 stage 3).** An
intervention that acts on the single ordered step `p → q` (a valve, a cut, a seal of one opening)
leaves every other step unchanged. The bearer-level P3 cannot express this: at `p` it leaves every
step involving `p` free, at `q` every step involving `q`.

Reading (stage-3 review): P3s is plausible for a step relation read as condition-independent
capacity ("admits passage p → q"). For a relation read as "passes p → q under this operating
condition" (D13′), an intervention that changes the condition — a closure that reverses a crossfeed,
a seal that shifts pressures — can change other steps even when only one valve was touched; P3s must
then be checked against D13′, not assumed. -/
def ModularStepIntervention (r r' : B → B → Prop) (p q : B) : Prop :=
  ∀ x y, (x ≠ p ∨ y ≠ q) → (r' x y ↔ r x y)

/-- **Modularity for an intervention on a set `E` of steps (P3E; post-freeze r2).** Every step
outside `E` is unchanged. A pipe that passes both ways while open is the set `{p → q, q → p}`; P3s
is the case of one step (`modularStep_iff_modularSteps`). Same reading caveat as P3s. -/
def ModularStepsIntervention (r r' : B → B → Prop) (E : B → B → Prop) : Prop :=
  ∀ x y, ¬ E x y → (r' x y ↔ r x y)

theorem modularStep_iff_modularSteps (r r' : B → B → Prop) (p q : B) :
    ModularStepIntervention r r' p q ↔
      ModularStepsIntervention r r' (fun x y => x = p ∧ y = q) := by
  constructor
  · intro h x y hE
    exact h x y (by
      by_cases hx : x = p
      · exact Or.inr (fun hy => hE ⟨hx, hy⟩)
      · exact Or.inl hx)
  · intro h x y hxy
    exact h x y (fun ⟨hx, hy⟩ => hxy.elim (· hx) (· hy))

/-- Step-level modularity implies bearer-level modularity at the source of the step. -/
theorem modularStep_source {r r' : B → B → Prop} {p q : B} (h : ModularStepIntervention r r' p q) :
    ModularIntervention r r' p :=
  fun x y hx _ => h x y (Or.inl hx)

/-- Step-level modularity implies bearer-level modularity at the target of the step. -/
theorem modularStep_target {r r' : B → B → Prop} {p q : B} (h : ModularStepIntervention r r' p q) :
    ModularIntervention r r' q :=
  fun x y _ hy => h x y (Or.inr hy)

/-- Under step-level modularity every other step survives, including steps that share an endpoint
with the intervened step. -/
theorem step_survives_modularStep {r r' : B → B → Prop} {p q a b : B}
    (h : ModularStepIntervention r r' p q) (hab : a ≠ p ∨ b ≠ q) (hr : r a b) : r' a b :=
  (h a b hab).mpr hr

/-- Agreement of two accounts on a yes/no question about the step relation. -/
def AgreeProp {W : Type v} (q : W → Prop) (w₁ w₂ : W) : Prop := q w₁ ↔ q w₂

/-- Some account of the family has both ordered steps together. -/
def JointlyPossible {W : Type v} (F : W → Prop) (st : W → B → B → Prop) (a b : B) : Prop :=
  ∃ w, F w ∧ st w a b ∧ st w b a

end General

/-! ## Projection to a coarser grain -/

section Projection

variable {C : Type u} {B : Type v}

/-- The coarse relation realized by a fine relation `s` under the projection `π`: two distinct
coarse bearers with some fine step between their constituents. Internal fine steps (both ends in
one whole) are not coarse steps. -/
def Proj (π : C → B) (s : C → C → Prop) (A A' : B) : Prop :=
  A ≠ A' ∧ ∃ x y, π x = A ∧ π y = A' ∧ s x y

/-- **Lifting law (a premise, P1).** The coarse step relation of an account is the existential
projection of its constituent relation. This is one choice of law; `ProjAll` is another
(`Examples.lift_law_choice_matters`). The choice is part of the grain assignment and needs its own
warrant in an application. -/
def LiftLaw (π : C → B) (s : C → C → Prop) (rB : B → B → Prop) : Prop :=
  ∀ A A', rB A A' ↔ Proj π s A A'

/-- A universal alternative law: every constituent of `A` steps to some constituent of `A'`
(due to the 1March03 reviewer, probe `ProjAll`). -/
def ProjAll (π : C → B) (s : C → C → Prop) (A A' : B) : Prop :=
  A ≠ A' ∧ (∃ x, π x = A) ∧ ∀ x, π x = A → ∃ y, π y = A' ∧ s x y

/-- **Any functional lift law makes the fine record decisive.** If, throughout the family, the coarse
step is given by a fixed law `law` applied to the constituent relation, the record of the
constituent relation determines every coarse step question. -/
theorem law_determines {I : Type w} {W : Type*} (ι : I → W)
    (law : (C → C → Prop) → B → B → Prop)
    (fine : W → C → C → Prop) (coarse : W → B → B → Prop)
    (hL : ∀ i A A', coarse (ι i) A A' ↔ law (fine (ι i)) A A') (A A' : B) :
    Determination.Determines ι fine (fun w => coarse w A A') := by
  intro i j hij
  show coarse (ι i) A A' = coarse (ι j) A A'
  apply propext
  rw [hL i, hL j]
  have : fine (ι i) = fine (ι j) := hij
  rw [this]

theorem proj_of_step {π : C → B} {s : C → C → Prop} {x y : C} (h : s x y) (hne : π x ≠ π y) :
    Proj π s (π x) (π y) :=
  ⟨hne, x, y, rfl, rfl, h⟩

/-- A fine step `x → h` into a constituent `h` of the whole of `y` projects to a direct coarse step
from the whole of `x` to that whole. The continuation `h → y` inside the whole plays no part at the
coarse grain (reviewer's note: in r0 it was an unused hypothesis); it matters only at the fine
grain, where `x` reaches `y` by a route (`Examples.fine_route_coarse_direct`). -/
theorem proj_of_step_into_whole {π : C → B} {s : C → C → Prop} {x h y : C}
    (h₁ : s x h) (hin : π h = π y) (hne : π x ≠ π y) :
    Proj π s (π x) (π y) :=
  ⟨hne, x, h, rfl, hin, h₁⟩

/-- Under the lifting law, a constituent step between different wholes yields the coarse step. -/
theorem lift_step {π : C → B} {s : C → C → Prop} {rB : B → B → Prop} (hL : LiftLaw π s rB)
    {x y : C} (h : s x y) (hne : π x ≠ π y) : rB (π x) (π y) :=
  (hL _ _).mpr (proj_of_step h hne)

/-- The instance of `law_determines` for P1. Determination is not specific to P1: any functional
law gives it (`law_determines`). -/
theorem liftLaw_determines {I : Type w} {W : Type*} (ι : I → W) (π : C → B)
    (fine : W → C → C → Prop) (coarse : W → B → B → Prop)
    (hL : ∀ i, LiftLaw π (fine (ι i)) (coarse (ι i))) (A A' : B) :
    Determination.Determines ι fine (fun w => coarse w A A') :=
  law_determines ι (Proj π) fine coarse (fun i => hL i) A A'

end Projection

/-! ## Examples, countermodels and direction controls -/

namespace Examples

/-- Three bearers at one grain: endpoints `a`, `b` and a candidate intermediate `m`. -/
inductive P3 | a | m | b
  deriving DecidableEq

open P3

/-- An account with only the route `a → m → b`. -/
def viaM : P3 → P3 → Prop
  | a, m => True
  | m, b => True
  | _, _ => False

/-- An account with the route and also a direct step `a → b`. -/
def viaMAndDirect : P3 → P3 → Prop
  | a, m => True
  | m, b => True
  | a, b => True
  | _, _ => False

/-- **A route is not a step.** With only `a → m → b`, `a` reaches `b`, the route survives when `m`
is permitted, and it is severed when `m` is withdrawn; there is no step `a → b`. -/
theorem route_severed :
    Route viaM a b ∧ RouteVia viaM {m} a b ∧ ¬ RouteVia viaM ∅ a b ∧ ¬ viaM a b := by
  have hr : RouteVia viaM {m} a b :=
    Relation.TransGen.tail (b := m) (Relation.TransGen.single ⟨(trivial : viaM a m), Or.inr rfl⟩)
      ⟨(trivial : viaM m b), Or.inl rfl⟩
  refine ⟨routeVia_route hr, hr, ?_, fun h => h⟩
  intro h
  exact ((direct_iff_routeVia_empty viaM a b).mpr h)

/-- **Bearer-level P3 is strictly weaker than step-level P3s** (post-freeze r2). Removing both
`a → m` and `m → b` is a modular intervention on the bearer `m` but not a modular intervention on
the single step `a → m`: the step `m → b` also changed. -/
theorem bearer_modular_not_step_modular :
    ModularIntervention viaM (fun _ _ => False) m ∧
      ¬ ModularStepIntervention viaM (fun _ _ => False) a m := by
  refine ⟨?_, ?_⟩
  · intro x y hx hy
    cases x <;> cases y <;> simp_all [viaM]
  · intro h
    exact (h m b (Or.inl (by decide))).mpr (show viaM m b from trivial)

/-- Two worlds: one with only the route, one with the route and a direct step. -/
inductive RW | routeOnly | alsoDirect
  deriving DecidableEq

def rw : RW → P3 → P3 → Prop
  | .routeOnly => viaM
  | .alsoDirect => viaMAndDirect

/-- **Evidence that warrants only a route.** On the family of both accounts the route is entailed
and the step is mixed; withdrawing `m` severs the connection in some account. -/
theorem only_route_warranted :
    QuestionStatus.Entailed (fun _ : RW => True) (fun w => Route (rw w) a b) ∧
      QuestionStatus.MixedAnswers (fun _ : RW => True) (fun w => rw w a b) ∧
      QuestionStatus.MixedAnswers (fun _ : RW => True) (fun w => RouteVia (rw w) ∅ a b) := by
  have hroute : ∀ w, Route (rw w) a b := by
    intro w; cases w
    · exact (route_severed).1
    · exact Relation.TransGen.single (show viaMAndDirect a b from trivial)
  refine ⟨⟨⟨.routeOnly, trivial⟩, fun w _ => hroute w⟩,
    ⟨⟨.alsoDirect, trivial, (trivial : viaMAndDirect a b)⟩, ⟨.routeOnly, trivial, fun h => h⟩⟩,
    ⟨⟨.alsoDirect, trivial, (direct_iff_routeVia_empty _ a b).mp (trivial : viaMAndDirect a b)⟩,
     ⟨.routeOnly, trivial, (route_severed).2.2.1⟩⟩⟩

/-! ### Grain: a fine route is a coarse step -/

/-- Fine grain: source constituent `x`, an interface constituent `h` of a composite, and the
composite's interior `y`. -/
inductive Fine | x | h | y
  deriving DecidableEq

/-- Coarse grain: the source whole `X` and the composite `V` treated as one unit. -/
inductive Coarse | X | V
  deriving DecidableEq

def π : Fine → Coarse
  | .x => .X
  | .h => .V
  | .y => .V

/-- The fine account: `x → h → y`, no fine step `x → y`. -/
def fineSteps : Fine → Fine → Prop
  | .x, .h => True
  | .h, .y => True
  | _, _ => False

/-- **Grain-relative directness.** At the fine grain `x` reaches `y` only through `h`; at the
coarse grain the projected relation is a direct step `X → V`, and the internal leg `h → y` is not a
coarse step. -/
theorem fine_route_coarse_direct :
    ¬ fineSteps .x .y ∧ Route fineSteps .x .y ∧ Proj π fineSteps .X .V ∧
      ¬ Proj π fineSteps .V .V := by
  refine ⟨fun h => h,
    Relation.TransGen.tail (Relation.TransGen.single (show fineSteps .x .h from trivial))
      (show fineSteps .h .y from trivial),
    proj_of_step_into_whole (s := fineSteps) (x := .x) (h := .h) (y := .y)
      (show fineSteps .x .h from trivial) rfl (by decide), ?_⟩
  exact fun hp => hp.1 rfl

/-- Two accounts with the same constituent relation: one whose coarse relation is the projection,
one whose coarse relation records no step. -/
def coarseLaw : Coarse → Coarse → Prop := Proj π fineSteps
def coarseNone : Coarse → Coarse → Prop := fun _ _ => False

/-- **Without the lifting law the fine record does not settle the coarse step.** -/
theorem no_lift_conflates :
    Determination.Conflates (fun i : Bool => i) (fun _ => fineSteps)
      (fun i => if i then coarseLaw .X .V else coarseNone .X .V) := by
  refine ⟨true, false, ?_, rfl⟩
  have h : coarseLaw .X .V := (fine_route_coarse_direct).2.2.1
  simp only [ite_true, Bool.false_eq_true, ite_false]
  intro e
  exact (e ▸ h : coarseNone .X .V)

/-- Two constituents of a source whole, both projecting to `X`. -/
inductive Fine2 | x₁ | x₂ | y
  deriving DecidableEq

def π₂ : Fine2 → Coarse
  | .y => .V
  | _ => .X

def via₁ : Fine2 → Fine2 → Prop
  | .x₁, .y => True
  | _, _ => False

def via₂ : Fine2 → Fine2 → Prop
  | .x₂, .y => True
  | _, _ => False

def fineOf : Bool → Fine2 → Fine2 → Prop
  | true => via₁
  | false => via₂

/-- **Whole-level step with an unsettled constituent.** In both accounts the coarse step `X → V`
is the projection (entailed); which constituent of `X` realizes it is mixed. -/
theorem descent_unsettled :
    QuestionStatus.Entailed (fun _ : Bool => True) (fun i => Proj π₂ (fineOf i) .X .V) ∧
      QuestionStatus.MixedAnswers (fun _ : Bool => True) (fun i => fineOf i .x₁ .y) := by
  refine ⟨⟨⟨true, trivial⟩, fun i _ => ?_⟩, ⟨true, trivial, trivial⟩, ⟨false, trivial, fun h => h⟩⟩
  cases i
  · exact ⟨by decide, .x₂, .y, rfl, rfl, trivial⟩
  · exact ⟨by decide, .x₁, .y, rfl, rfl, trivial⟩

/-- **The choice of lift law matters** (reviewer probe, adopted). With the same fine record, the
existential projection gives `X → V` and the universal one does not. -/
theorem lift_law_choice_matters :
    Proj π₂ via₁ .X .V ∧ ¬ ProjAll π₂ via₁ .X .V := by
  refine ⟨⟨by decide, .x₁, .y, rfl, rfl, trivial⟩, ?_⟩
  rintro ⟨_, _, h⟩
  obtain ⟨z, _, hz⟩ := h .x₂ rfl
  cases z <;> exact hz

def oppositeFine : Fine2 → Fine2 → Prop
  | .x₁, .y => True
  | .y, .x₂ => True
  | _, _ => False

/-- Under P1, constituents stepping in opposite directions give both coarse directions; P1 excludes
the reverse coarse step only where no constituent pair runs in reverse (reviewer probe, adopted). -/
theorem proj_two_way_from_opposite_constituents :
    Proj π₂ oppositeFine .X .V ∧ Proj π₂ oppositeFine .V .X :=
  ⟨⟨by decide, .x₁, .y, rfl, rfl, trivial⟩, ⟨by decide, .y, .x₂, rfl, rfl, trivial⟩⟩

/-! ### Agreement and direction (queue item 7) -/

/-- Two candidate bearers. -/
inductive P2 | a | b
  deriving DecidableEq

/-- The three account kinds: two-way, one-way `a → b`, one-way `b → a`. -/
inductive Dir | two | ab | ba
  deriving DecidableEq

def st : Dir → P2 → P2 → Prop
  | .two, .a, .b => True
  | .two, .b, .a => True
  | .ab, .a, .b => True
  | .ba, .b, .a => True
  | _, _, _ => False

/-- **Agreement on connection, disagreement on direction.** -/
theorem connection_agrees_direction_differs :
    AgreeProp (fun d => Connected (st d) .a .b) .ab .ba ∧
      ¬ AgreeProp (fun d => st d .a .b) .ab .ba ∧ steps (st .ab) ≠ steps (st .ba) := by
  refine ⟨⟨fun _ => Or.inr trivial, fun _ => Or.inl trivial⟩, fun h => h.mp trivial, ?_⟩
  intro e
  have : ((P2.a, P2.b) : P2 × P2) ∈ steps (st .ab) := (trivial : st .ab .a .b)
  rw [e] at this
  exact this

/-- The three direction controls. -/
def Ftwo : Dir → Prop := fun d => d = .two
def Fsplit : Dir → Prop := fun d => d = .ab ∨ d = .ba
def Fconf : Dir → Prop := fun d => d = .ab

/-- **Union of step sets loses jointness.** The two-way account and the split family have the same
union of steps, while both directions are jointly possible only in the former. -/
theorem union_loses_jointness :
    (⋃ d ∈ {d | Ftwo d}, steps (st d)) = (⋃ d ∈ {d | Fsplit d}, steps (st d)) ∧
      JointlyPossible Ftwo st .a .b ∧ ¬ JointlyPossible Fsplit st .a .b := by
  refine ⟨?_, ⟨.two, rfl, trivial, trivial⟩, ?_⟩
  · ext ⟨p, q⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, steps, Ftwo, Fsplit, exists_prop]
    constructor
    · rintro ⟨d, rfl, hd⟩
      cases p <;> cases q
      · exact (hd : False).elim
      · exact ⟨.ab, Or.inl rfl, trivial⟩
      · exact ⟨.ba, Or.inr rfl, trivial⟩
      · exact (hd : False).elim
    · rintro ⟨d, hd, hs⟩
      rcases hd with rfl | rfl <;> cases p <;> cases q <;>
        first | exact (hs : False).elim | exact ⟨.two, rfl, trivial⟩
  · rintro ⟨d, hd, h₁, h₂⟩
    rcases hd with rfl | rfl
    · exact h₂
    · exact h₁

/-- **Direction controls.** In all three families connection is entailed. The ordered step
`a → b` is entailed in the two-way and confined families and mixed in the split family; the reverse
is entailed, mixed and excluded respectively; both directions together are entailed only in the
two-way family. A one-step inference may use `a → b` exactly where its status is entailed. -/
theorem direction_controls :
    (QuestionStatus.Entailed Ftwo (fun d => Connected (st d) .a .b) ∧
      QuestionStatus.Entailed Fsplit (fun d => Connected (st d) .a .b) ∧
      QuestionStatus.Entailed Fconf (fun d => Connected (st d) .a .b)) ∧
    (QuestionStatus.Entailed Ftwo (fun d => st d .a .b) ∧
      QuestionStatus.MixedAnswers Fsplit (fun d => st d .a .b) ∧
      QuestionStatus.Entailed Fconf (fun d => st d .a .b)) ∧
    (QuestionStatus.Entailed Ftwo (fun d => st d .b .a) ∧
      QuestionStatus.MixedAnswers Fsplit (fun d => st d .b .a) ∧
      QuestionStatus.Excluded Fconf (fun d => st d .b .a)) ∧
    (QuestionStatus.Entailed Ftwo (fun d => st d .a .b ∧ st d .b .a) ∧
      QuestionStatus.Excluded Fsplit (fun d => st d .a .b ∧ st d .b .a) ∧
      QuestionStatus.Excluded Fconf (fun d => st d .a .b ∧ st d .b .a)) := by
  refine ⟨⟨⟨⟨.two, rfl⟩, ?_⟩, ⟨⟨.ab, Or.inl rfl⟩, ?_⟩, ⟨⟨.ab, rfl⟩, ?_⟩⟩,
    ⟨⟨⟨.two, rfl⟩, ?_⟩, ⟨⟨.ab, Or.inl rfl, trivial⟩, ⟨.ba, Or.inr rfl, fun h => h⟩⟩,
      ⟨⟨.ab, rfl⟩, ?_⟩⟩,
    ⟨⟨⟨.two, rfl⟩, ?_⟩, ⟨⟨.ba, Or.inr rfl, trivial⟩, ⟨.ab, Or.inl rfl, fun h => h⟩⟩,
      ⟨⟨.ab, rfl⟩, ?_⟩⟩,
    ⟨⟨⟨.two, rfl⟩, ?_⟩, ⟨⟨.ab, Or.inl rfl⟩, ?_⟩, ⟨⟨.ab, rfl⟩, ?_⟩⟩⟩
  all_goals intro d hd
  all_goals first
    | (subst hd; first | exact Or.inl trivial | exact trivial | exact ⟨trivial, trivial⟩
                       | exact fun h => h | exact fun h => h.2)
    | (rcases hd with rfl | rfl
       · first | exact Or.inl trivial | exact fun h => h.2
       · first | exact Or.inr trivial | exact fun h => h.1)

/-- **A connection-only record does not determine direction on the split family.** The record
reports only whether a connection exists; on the split family it is constant while the ordered step
differs. The record of the ordered pair of steps determines it. -/
theorem connection_record_not_determines_direction :
    ¬ Determination.Determines (fun p : {d // Fsplit d} => p.1)
        (fun d => Connected (st d) .a .b) (fun d => st d .a .b) ∧
      Determination.Determines (fun p : {d // Fsplit d} => p.1)
        (fun d => (st d .a .b, st d .b .a)) (fun d => st d .a .b) := by
  refine ⟨Determination.not_determines_of_conflates
    ⟨⟨.ab, Or.inl rfl⟩, ⟨.ba, Or.inr rfl⟩, ?_, ?_⟩, ?_⟩
  · intro e
    have : st .ba .a .b := (show st .ab .a .b = st .ba .a .b from e) ▸ (trivial : st .ab .a .b)
    exact this
  · exact propext ⟨fun _ => Or.inr trivial, fun _ => Or.inl trivial⟩
  · exact Determination.determines_of_factors _ _ _ Prod.fst (fun _ => rfl)

/-! ### Observed traversals (premises P2a, P2b) -/

/-- **P2a (weak).** In every account of the family, an observed traversal `a ⇝ b` is realized by a
route from `a` to `b` at the grain. -/
def TraversalRoute {W : Type} (F : W → Prop) (acc : W → P3 → P3 → Prop) : Prop :=
  ∀ w, F w → Route (acc w) .a .b

/-- **P2b (strong).** An observed traversal is realized by a one-step relation. This *is* the
one-step premise; it is warranted only by evidence excluding every intermediate at the grain, not by
the traversal itself. -/
def TraversalRealizes (obs : Dir → Bool) (d : Dir) : Prop := obs d = true → st d .a .b

inductive A2 | routeOnly | alsoDirect
  deriving DecidableEq

def acc : A2 → P3 → P3 → Prop
  | .routeOnly => viaM
  | .alsoDirect => viaMAndDirect

/-- **A traversal alone warrants a route** (reviewer probe, adopted). P2a holds on the family of a
route-only and a route-plus-step account; the one-step reading is mixed. -/
theorem traversal_by_route_leaves_step_mixed :
    TraversalRoute (fun _ : A2 => True) acc ∧
      QuestionStatus.MixedAnswers (fun _ : A2 => True) (fun w => acc w .a .b) :=
  ⟨fun w _ => by
      cases w
      · exact (route_severed).1
      · exact Relation.TransGen.single (show viaMAndDirect .a .b from trivial),
   ⟨⟨.alsoDirect, trivial, trivial⟩, ⟨.routeOnly, trivial, fun h => h⟩⟩⟩

/-- **P2b does the work of the entailment** (general form, reviewer probe, adopted): on any
inhabited family compatible with the observation, P2b entails the step. -/
theorem entailed_of_traversal {F : Dir → Prop} (obs : Dir → Bool)
    (hne : ∃ d, F d) (hobs : ∀ d, F d → obs d = true) (hP2 : ∀ d, F d → TraversalRealizes obs d) :
    QuestionStatus.Entailed F (fun d => st d .a .b) :=
  ⟨hne, fun d hd => hP2 d hd (hobs d hd)⟩

/-- Traversal observed `a → b` (e.g. smoke drawn one way under an imposed pressure). -/
def obsAB : Dir → Bool
  | .two => true
  | .ab => true
  | .ba => false

/-- The accounts compatible with that observation. -/
def Fobs : Dir → Prop := fun d => obsAB d = true

/-- **An observed traversal under P2b fixes one step but not the reverse.** On the accounts
compatible with the observation, P2b entails `a → b` (by `entailed_of_traversal`), the reverse is
mixed, and the observation does not determine it. -/
theorem observed_traversal_not_determines_reverse :
    QuestionStatus.Entailed Fobs (fun d => st d .a .b) ∧
    QuestionStatus.MixedAnswers Fobs (fun d => st d .b .a) ∧
    ¬ Determination.Determines (fun p : {d // Fobs d} => p.1) obsAB (fun d => st d .b .a) := by
  have hP2 : ∀ d, Fobs d → TraversalRealizes obsAB d := by
    intro d _ ho; cases d
    · exact trivial
    · exact trivial
    · exact absurd ho (by decide)
  refine ⟨entailed_of_traversal obsAB ⟨.two, rfl⟩ (fun _ h => h) hP2,
    ⟨⟨.two, rfl, trivial⟩, ⟨.ab, rfl, fun h => h⟩⟩,
    Determination.not_determines_of_conflates ⟨⟨.two, rfl⟩, ⟨.ab, rfl⟩, ?_, rfl⟩⟩
  intro e
  have : st .ab .b .a := (show st .two .b .a = st .ab .b .a from e) ▸ (trivial : st .two .b .a)
  exact this

/-! ### Direction under an operating condition -/

/-- Two operating conditions (e.g. the imposed test pressure and a reversed driving difference). -/
inductive Cond | test | other
  deriving DecidableEq

/-- Two accounts with condition-indexed steps: a two-way connection whose traversed direction
follows the condition, and a connection confined to `a → b` under both conditions. -/
inductive CA | follows | confined
  deriving DecidableEq

def cst : CA → Cond → P2 → P2 → Prop
  | .follows, .test, .a, .b => True
  | .follows, .other, .b, .a => True
  | .confined, _, .a, .b => True
  | _, _, _, _ => False

/-- **Direction under the test condition does not carry to another condition.** Both accounts have
the same test-condition record (in particular both show the step `a → b` under the test condition); the step `b → a` under the other
condition differs, so the test-condition record does not determine it. Extending a direction across
conditions needs its own premise (left to the later physical inquiry). -/
theorem test_direction_not_transferred :
    AgreeProp (fun c => cst c .test .a .b) .follows .confined ∧
      ¬ AgreeProp (fun c => cst c .other .b .a) .follows .confined ∧
      Determination.Conflates (fun c : CA => c) (fun c => cst c .test)
        (fun c => cst c .other .b .a) := by
  have hrec : cst .follows .test = cst .confined .test := by
    funext x y; cases x <;> cases y <;> rfl
  refine ⟨⟨fun _ => trivial, fun _ => trivial⟩, fun h => h.mp trivial, .follows, .confined, ?_, hrec⟩
  intro e
  have : cst .confined .other .b .a :=
    (show cst .follows .other .b .a = cst .confined .other .b .a from e) ▸ (trivial : cst .follows .other .b .a)
  exact this

end Examples

end CascadeGen9.BookI.OneStep
