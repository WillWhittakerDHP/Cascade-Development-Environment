import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.OneStep

/-!
# Book I · Steps: routes under intervention, permitted against realized passage (1March04 candidate)

STATUS: 1March04 integrated Book I candidate, proposed, not seated (repair round 2; additive to
OneStep r2, which is unchanged). Imports only `CascadeGen9.Books.I.OneStep` (and through it the
pinned inherited `Cascade` and Mathlib).

## Question

(F8, SD2) When does a *route* between two bearers survive an intervention on a third bearer, and
when are two exits two independent routes? (F7, SD4) How does a statement that an opening *admits*
passage differ from a statement that passage *occurred*, and what does an observed traversal warrant
about either, for an arbitrary account family and grain?

## Account (what is stipulated, what is derived)

* **Stipulated premises.**
  - The bearer-level modularity premise P3 (`OneStep.ModularIntervention r r' m`) is a premise about
    an intervention; nothing here derives it. A physical intervention that redistributes conditions
    elsewhere (smoke spreading up a stair) violates it. P3 only *preserves* steps not involving `m`;
    it says nothing about loss (the identity intervention is modular and loses nothing,
    `Examples.modular_identity_keeps_front`). (revision r3, pre-freeze; review F02)
  - The **blocking premise** (revision r3, pre-freeze; review F02) is a separate premise about an
    intervention: `Blocked r' m` (no step into or out of `m` after the intervention). Loss of a route
    needs it, together with "every route passes `m`" (`PassesThrough r m a b`: every `r`-route from
    `a` to `b` via any intermediate set `I` has `m ∈ I`) and no new steps (`r' ⊆ r`, which P3 plus
    `Blocked` supply).
  - The **route-restricted** modularity premise `ModularOn r r' S` (revision r3, pre-freeze; case R6):
    every `r`-step between members of `S` survives in `r'`. Taken with `S` the route's own bearers
    (endpoints and intermediates), it is weaker than P3 and is what a case can supply when the
    intervention changes steps elsewhere (smoke up a stair).
  - A `StepAccount` carries two relations of one account, `permitted` (capacity: an opening admits
    passage) and `realized` (passage occurred), together with the stipulated inclusion
    `realized ≤ permitted`. The condition-indexed variant `CondStepAccount` has `realizedAt c` for
    each operating condition `c` and a condition-independent opening; the fully condition-indexed
    variant `CondPermitStepAccount` (revision r3, pre-freeze; review F06) also indexes the opening,
    `permittedAt c`, with `realizedAt c ≤ permittedAt c`, so a capacity that depends on the
    condition (a pressure-seated seal) is representable apart from passage; the kind-indexed variant
    `KindStepAccount` indexes both relations by a traverser kind. The inclusion is part of what an account *is*; its warrant in an
    application is the reading of the two relations.
  - The observed-traversal premises P2a (`TraversalRouteG`: an observed traversal is realized by a
    route) and P2b (`TraversalRealizesG`: it is realized by one step) are premises about how the
    observation bears on each account, stated for an arbitrary family `F`, account map `st`,
    observation predicate `obs` and endpoints.
* **Derived results.**
  - Under P3 on `m`, a route through permitted intermediates excluding `m`, with endpoints other than
    `m`, survives (`routeVia_survives_modular`, `route_survives_modular`,
    `routeAvoiding_survives_modular`). Without P3 the conclusion fails
    (`route_lost_without_modularity`, calling `OneStep.step_lost_without_modularity`).
  - Two routes through disjoint intermediate sets (`IndependentRoutes`) cannot both be lost to a
    modular intervention on one bearer other than the endpoints (`independent_routes_one_survives`).
  - Route-restricted survival (revision r3, pre-freeze; case R6): `ModularOn r r'` on
    `insert a (insert b I)` carries a route via `I` from `a` to `b` into `r'`
    (`routeVia_survives_modularOn`, `route_survives_modularOn`); P3 on `m ∉ I` with endpoints other
    than `m` implies it (`modularOn_of_modular`). Under the restricted premise the independence of
    two routes does no work: the case must warrant `ModularOn` on one route's own bearers. Control:
    a landing fire whose smoke also removes a stair step is not modular on the landing, yet the rear
    route survives (`Examples.smoke_rear_survives`).
  - Loss by blocking (revision r3, pre-freeze; review F02): if `r' ⊆ r`, `r'` has no step into `m`,
    and every `r`-route from `a` to `b` passes `m`, there is no `r'`-route from `a` to `b`
    (`route_lost_of_block`); P3 together with `Blocked r' m` gives `r' ⊆ r`
    (`route_lost_of_modular_block`). Loss comes from the blocking premise, not from modularity.
  - Control "two exits sharing a hazard": with exits `room → landing → front` and `room → rear`, a
    modular intervention on the landing keeps the rear route; the intervention `sepFire` that
    *blocks* the landing (removes every landing step) loses the front
    (`Examples.separate_exits_landing`, with the loss derived from the blocking premise in
    `Examples.separate_exits_landing_by_block`); where both exits pass the landing, blocking it
    loses both and the two exits are not independent (`Examples.shared_exits_landing`,
    `Examples.shared_not_independent`). "Two exits" is therefore not "two independent routes".
    (revision r3, pre-freeze; review F02)
  - Formal content for a two-exit case (revision r3, pre-freeze; review F18): what the layout
    entails is "every front route passes the landing" (`PassesThrough`, via
    `mem_of_routeVia_last`). "The front route is not usable under a landing fire" further needs a
    separately warranted blocking premise (`Blocked`) on the fire; without it, the usability verdict
    is not given by this module.
  - Realized passage entails the opening at family level (`realized_entails_permitted`,
    `realized_possible_permitted`, `permitted_excluded_realized_excluded`), but not conversely: an
    entailed opening leaves passage mixed (`Examples.permitted_entailed_realized_mixed`) and leaves
    its direction open (`Examples.permitted_not_direction`); under a condition-indexed account the
    realized direction may follow the condition (`Examples.realized_direction_by_condition`).
  - Condition-dependent opening (revision r3, pre-freeze; review F06): realized passage under `c`
    entails the opening under `c` (`realizedAt_entails_permittedAt`); a pressure-seated seal is
    permitted at low pressure and not at high (`Examples.seal_permission_by_condition`,
    `Examples.permission_can_depend_on_condition`), which no `CondStepAccount` represents
    (`Examples.seal_not_condStep`); every `CondStepAccount` embeds with a constant opening
    (`CondStepAccount.toCondPermit`, `CondStepAccount.toCondPermit_at`).
  - From observed traversals: P2a entails the route and P2b the step on the observation-qualified
    family (`entailed_route_of_traversal`, `entailed_step_of_traversal`, and the `_qualified`
    forms); applied to a `StepAccount`'s realized relation, P2b entails the opening
    (`entailed_permitted_of_traversal`). P2a alone leaves the step mixed
    (`Examples.traversal_route_only_leaves_step_mixed`, reusing the OneStep example).
    The OneStep example premise is an instance of the general one (`oneStep_traversal_instance`).
  - Kind index (optional): a mesh admits the small kind and excludes the large
    (`Examples.mesh_admits_small_excludes_large`); for a displaced mesh, the large-kind opening is
    entailed while large-kind passage is mixed (`Examples.displaced_mesh_opening_not_passage`).

No axiom, `sorry` or placeholder is used.
-/

namespace CascadeGen9.BookI.Steps

open Cascade
open CascadeGen9.BookI.OneStep

universe u v w

section Routes

variable {B : Type u}

/-- Every step of a route via `I` lands at the endpoint `b` or in `I` (local helper). -/
theorem routeVia_landing {r : B → B → Prop} {I : Set B} {a b c : B}
    (h : Relation.TransGen (fun x y => r x y ∧ (y = b ∨ y ∈ I)) a c) : c = b ∨ c ∈ I := by
  cases h with
  | single h => exact h.2
  | tail _ h => exact h.2

/-- **Route-level modularity (F8 repair).** Under a modular intervention on `m` (premise P3), a
route via `I` survives when `m ∉ I` and neither endpoint is `m`: every step of the route starts at
`a` or at a member of `I` and ends in `I` or at `b`, so no step involves `m`, and each step survives
by `OneStep.step_survives_modular`. -/
theorem routeVia_survives_modular {r r' : B → B → Prop} {I : Set B} {m a b : B}
    (hM : ModularIntervention r r' m) (hmI : m ∉ I) (ha : a ≠ m) (hb : b ≠ m)
    (h : RouteVia r I a b) : RouteVia r' I a b := by
  have hne : ∀ c, (c = b ∨ c ∈ I) → c ≠ m := by
    rintro c (rfl | hc) rfl
    · exact hb rfl
    · exact hmI hc
  -- strengthen: along the chain, the reached bearer is never `m`
  have key : ∀ c, Relation.TransGen (fun x y => r x y ∧ (y = b ∨ y ∈ I)) a c →
      Relation.TransGen (fun x y => r' x y ∧ (y = b ∨ y ∈ I)) a c := by
    intro c hc
    induction hc with
    | single hs =>
      exact Relation.TransGen.single ⟨step_survives_modular hM ha (hne _ hs.2) hs.1, hs.2⟩
    | @tail x y hax hs ih =>
      exact Relation.TransGen.tail ih
        ⟨step_survives_modular hM (hne _ (routeVia_landing hax)) (hne _ hs.2) hs.1, hs.2⟩
  exact key b h

/-- A route that is known to pass only through intermediates of `I`, with `m ∉ I`, survives as an
unrestricted route. -/
theorem route_survives_modular {r r' : B → B → Prop} {I : Set B} {m a b : B}
    (hM : ModularIntervention r r' m) (hmI : m ∉ I) (ha : a ≠ m) (hb : b ≠ m)
    (h : RouteVia r I a b) : Route r' a b :=
  routeVia_route (routeVia_survives_modular hM hmI ha hb h)

/-- The explicit avoidance form: a route whose intermediates all differ from `m` survives, and
still avoids `m`. -/
theorem routeAvoiding_survives_modular {r r' : B → B → Prop} {m a b : B}
    (hM : ModularIntervention r r' m) (ha : a ≠ m) (hb : b ≠ m)
    (h : RouteVia r {x | x ≠ m} a b) : RouteVia r' {x | x ≠ m} a b :=
  routeVia_survives_modular hM (fun h => h rfl) ha hb h

/-- **Control: without modularity the route is lost.** For any route via `I` avoiding `m`, the
intervention that removes every step is not modular on `m` and leaves no route. The first step of
the route is a step not involving `m`; the failure of modularity is
`OneStep.step_lost_without_modularity` at that step. -/
theorem route_lost_without_modularity {r : B → B → Prop} {I : Set B} {m a b : B}
    (hmI : m ∉ I) (ha : a ≠ m) (hb : b ≠ m) (h : RouteVia r I a b) :
    ¬ ModularIntervention r (fun _ _ => False) m ∧ ¬ Route (fun _ _ : B => False) a b := by
  obtain ⟨c, ⟨hac, hc⟩, _⟩ := Relation.TransGen.head'_iff.mp h
  have hcm : c ≠ m := by
    rintro rfl
    rcases hc with h' | h'
    · exact hb h'.symm
    · exact hmI h'
  refine ⟨(step_lost_without_modularity ha hcm hac).1, ?_⟩
  intro hr
  obtain ⟨_, _, hf⟩ := Relation.TransGen.tail'_iff.mp hr
  exact hf

/-- If every step out of `a` goes to `m` and `m ≠ b`, every route via `I` from `a` to `b` passes
`m`, so `m ∈ I`. -/
theorem mem_of_routeVia_head {r : B → B → Prop} {I : Set B} {m a b : B}
    (hs : ∀ c, r a c → c = m) (hmb : m ≠ b) (h : RouteVia r I a b) : m ∈ I := by
  obtain ⟨c, ⟨hac, hc⟩, _⟩ := Relation.TransGen.head'_iff.mp h
  obtain rfl := hs c hac
  rcases hc with h' | h'
  · exact absurd h' hmb
  · exact h'

/-- If every step into `b` comes from `m`, with `m ≠ a` and `m ≠ b`, every route via `I` from `a`
to `b` passes `m`, so `m ∈ I`. -/
theorem mem_of_routeVia_last {r : B → B → Prop} {I : Set B} {m a b : B}
    (hp : ∀ c, r c b → c = m) (hma : m ≠ a) (hmb : m ≠ b) (h : RouteVia r I a b) : m ∈ I := by
  obtain ⟨c, hrt, hcb⟩ := Relation.TransGen.tail'_iff.mp h
  obtain rfl := hp c hcb.1
  rcases Relation.ReflTransGen.cases_tail hrt with h' | ⟨x, _, hx⟩
  · exact absurd h' hma
  · rcases hx.2 with h'' | h''
    · exact absurd h'' hmb
    · exact h''

/-- With no step into `b`, nothing reaches `b`. -/
theorem not_route_of_no_pred {r : B → B → Prop} {a b : B} (hp : ∀ c, ¬ r c b) :
    ¬ Route r a b := by
  intro h
  obtain ⟨c, _, hc⟩ := Relation.TransGen.tail'_iff.mp h
  exact hp c hc

/-- **Independence of two routes** from `a` to `b₁` and to `b₂`: routes via disjoint sets of
intermediates. -/
def IndependentRoutes (r : B → B → Prop) (a b₁ b₂ : B) : Prop :=
  ∃ I₁ I₂ : Set B, Disjoint I₁ I₂ ∧ RouteVia r I₁ a b₁ ∧ RouteVia r I₂ a b₂

/-- **Independent routes are not both lost to one modular intervention.** Under P3 on a bearer `m`
other than the three endpoints, one of the two targets is still reached. -/
theorem independent_routes_one_survives {r r' : B → B → Prop} {m a b₁ b₂ : B}
    (hM : ModularIntervention r r' m) (ha : a ≠ m) (h₁ : b₁ ≠ m) (h₂ : b₂ ≠ m)
    (hI : IndependentRoutes r a b₁ b₂) : Route r' a b₁ ∨ Route r' a b₂ := by
  obtain ⟨I₁, I₂, hd, hr₁, hr₂⟩ := hI
  by_cases hm : m ∈ I₁
  · have hm₂ : m ∉ I₂ := fun hm₂ => Set.disjoint_left.mp hd hm hm₂
    exact Or.inr (route_survives_modular hM hm₂ ha h₂ hr₂)
  · exact Or.inl (route_survives_modular hM hm ha h₁ hr₁)

/-! ### Route-restricted modularity (revision r3, pre-freeze; case R6) -/

/-- **Modularity restricted to a set of bearers** (revision r3, pre-freeze; case R6): every
`r`-step between two members of `S` survives in `r'`. Only preservation is required; steps
involving bearers outside `S` are unconstrained. -/
def ModularOn (r r' : B → B → Prop) (S : Set B) : Prop :=
  ∀ x y, x ∈ S → y ∈ S → r x y → r' x y

/- (Revision r4 note, review N1: `ModularOn` on the route's own bearers is close to assuming the
route's steps survive; with no intermediates the premise contains the conclusion. A case must warrant
it independently of the conclusion, e.g. from a physical account of which steps an intervention
touches; otherwise the inference is circular.)
-/
/-- **Route survival under modularity on the route's own bearers** (revision r3, pre-freeze; case
R6). Every step of a route via `I` from `a` to `b` starts at `a` or in `I` and ends at `b` or in `I`,
so `ModularOn` on `insert a (insert b I)` preserves each step. -/
theorem routeVia_survives_modularOn {r r' : B → B → Prop} {I : Set B} {a b : B}
    (hM : ModularOn r r' (insert a (insert b I))) (h : RouteVia r I a b) : RouteVia r' I a b := by
  have hmem : ∀ c, (c = b ∨ c ∈ I) → c ∈ insert a (insert b I) := by
    rintro c (rfl | hc)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc)
  have key : ∀ c, Relation.TransGen (fun x y => r x y ∧ (y = b ∨ y ∈ I)) a c →
      Relation.TransGen (fun x y => r' x y ∧ (y = b ∨ y ∈ I)) a c := by
    intro c hc
    induction hc with
    | single hs =>
      exact Relation.TransGen.single
        ⟨hM _ _ (Set.mem_insert _ _) (hmem _ hs.2) hs.1, hs.2⟩
    | @tail x y hax hs ih =>
      exact Relation.TransGen.tail ih
        ⟨hM _ _ (hmem _ (routeVia_landing hax)) (hmem _ hs.2) hs.1, hs.2⟩
  exact key b h

/-- Unrestricted-route form of `routeVia_survives_modularOn` (revision r3, pre-freeze; case R6). -/
theorem route_survives_modularOn {r r' : B → B → Prop} {I : Set B} {a b : B}
    (hM : ModularOn r r' (insert a (insert b I))) (h : RouteVia r I a b) : Route r' a b :=
  routeVia_route (routeVia_survives_modularOn hM h)

/-- **P3 implies the route-restricted premise** (revision r3, pre-freeze; case R6): under a
modular intervention on `m ∉ I`, with `a ≠ m` and `b ≠ m`, the intervention is modular on the
route's bearers. So `routeVia_survives_modularOn` generalizes `routeVia_survives_modular`. -/
theorem modularOn_of_modular {r r' : B → B → Prop} {I : Set B} {m a b : B}
    (hM : ModularIntervention r r' m) (hmI : m ∉ I) (ha : a ≠ m) (hb : b ≠ m) :
    ModularOn r r' (insert a (insert b I)) := by
  have hne : ∀ c, c ∈ insert a (insert b I) → c ≠ m := by
    rintro c hc rfl
    rcases hc with h | h | h
    · exact ha h.symm
    · exact hb h.symm
    · exact hmI h
  exact fun x y hx hy hr => step_survives_modular hM (hne x hx) (hne y hy) hr

/-! ### Blocking (revision r3, pre-freeze; review F02) -/

/-- **Every route passes `m`** (revision r3, pre-freeze; review F02): every `r`-route from `a` to
`b`, via any intermediate set `I`, has `m ∈ I`. Equivalently, there is no `r`-route from `a` to `b`
via `{x | x ≠ m}` (`passesThrough_iff`). -/
def PassesThrough (r : B → B → Prop) (m a b : B) : Prop :=
  ∀ I : Set B, RouteVia r I a b → m ∈ I

theorem passesThrough_iff (r : B → B → Prop) (m a b : B) :
    PassesThrough r m a b ↔ ¬ RouteVia r {x | x ≠ m} a b := by
  constructor
  · intro h hr
    exact h _ hr rfl
  · intro h I hI
    by_contra hm
    exact h (routeVia_mono (fun x hx (hxm : x = m) => hm (hxm ▸ hx)) hI)

/-- **The blocking premise** (revision r3, pre-freeze; review F02): after the intervention there is
no step into `m` and no step out of `m`. -/
def Blocked (r' : B → B → Prop) (m : B) : Prop :=
  ∀ x, ¬ r' x m ∧ ¬ r' m x

/-- **Loss of a route by blocking** (revision r3, pre-freeze; review F02). If the intervention adds
no step (`r' ⊆ r`), leaves no step into `m`, and every `r`-route from `a` to `b` passes `m`, then
there is no `r'`-route from `a` to `b`. Every `r'`-route avoids `m` as a landing point, hence is an
`r`-route via `{x | x ≠ m}`, which `PassesThrough` forbids. -/
theorem route_lost_of_block {r r' : B → B → Prop} {m a b : B}
    (hsub : ∀ x y, r' x y → r x y) (hin : ∀ x, ¬ r' x m) (hpass : PassesThrough r m a b) :
    ¬ Route r' a b := by
  intro h
  have h' : RouteVia r {x | x ≠ m} a b :=
    transGen_of_imp (fun x y hxy => ⟨hsub x y hxy, Or.inr (fun hym => hin x (hym ▸ hxy))⟩) h
  exact (passesThrough_iff r m a b).mp hpass h'

/-- **Modular blocking loses every route that passes `m`** (revision r3, pre-freeze; review F02).
P3 on `m` and `Blocked r' m` give `r' ⊆ r`; `route_lost_of_block` does the rest. The loss is
supplied by `Blocked`; P3 contributes only the absence of new steps. -/
theorem route_lost_of_modular_block {r r' : B → B → Prop} {m a b : B}
    (hM : ModularIntervention r r' m) (hB : Blocked r' m) (hpass : PassesThrough r m a b) :
    ¬ Route r' a b := by
  refine route_lost_of_block (fun x y hxy => ?_) (fun x => (hB x).1) hpass
  have hx : x ≠ m := by rintro rfl; exact (hB y).2 hxy
  have hy : y ≠ m := by rintro rfl; exact (hB x).1 hxy
  exact (hM x y hx hy).mp hxy

/-- The reviewer's last-step form (revision r3, pre-freeze; review F02, S2 sketch): premises on
`r'` alone. If no step leaves `m` and every step into `b` comes from `m`, nothing reaches `b`. -/
theorem route_lost_of_block_last {r' : B → B → Prop} {m a b : B}
    (hblock : ∀ x, ¬ r' m x) (hpred : ∀ c, r' c b → c = m) : ¬ Route r' a b := by
  intro h
  obtain ⟨c, _, hc⟩ := Relation.TransGen.tail'_iff.mp h
  obtain rfl := hpred c hc
  exact hblock b hc

end Routes

/-! ## Permitted against realized step relations (F7, SD4) -/

section StepAccounts

/-- **An account with two step relations.** `permitted a b`: the grain admits passage `a → b` (an
opening, a capacity). `realized a b`: passage `a → b` occurred. The stipulated inclusion
`realized_le` is part of the account. -/
structure StepAccount (B : Type u) where
  permitted : B → B → Prop
  realized : B → B → Prop
  realized_le : ∀ a b, realized a b → permitted a b

/-- **Condition-indexed variant.** Passage is realized under an operating condition `c : κ`; the
opening is condition-independent. -/
structure CondStepAccount (κ : Type v) (B : Type u) where
  permitted : B → B → Prop
  realizedAt : κ → B → B → Prop
  realizedAt_le : ∀ c a b, realizedAt c a b → permitted a b

/-- **Traverser-kind variant.** Both relations are indexed by the kind of traverser (an opening
may let a mouse through and exclude a rat). -/
structure KindStepAccount (K : Type v) (B : Type u) where
  permittedFor : K → B → B → Prop
  realizedFor : K → B → B → Prop
  realizedFor_le : ∀ k a b, realizedFor k a b → permittedFor k a b

variable {B : Type u} {W : Type w}

/-- **Fully condition-indexed variant** (revision r3, pre-freeze; review F06). Both the opening
`permittedAt c` and passage `realizedAt c` depend on the operating condition `c : κ`, with the
stipulated inclusion `realizedAt c ≤ permittedAt c`. A capacity that exists only under some
conditions (a seal that seats at adequate pressure) is a condition-dependent opening. -/
structure CondPermitStepAccount (κ : Type v) (B : Type u) where
  permittedAt : κ → B → B → Prop
  realizedAt : κ → B → B → Prop
  realizedAt_le : ∀ c a b, realizedAt c a b → permittedAt c a b

/-- Fixing one condition of a fully indexed account gives a plain step account (revision r3,
pre-freeze; review F06). -/
def CondPermitStepAccount.at {κ : Type v} (A : CondPermitStepAccount κ B) (c : κ) :
    StepAccount B :=
  ⟨A.permittedAt c, A.realizedAt c, A.realizedAt_le c⟩

/-- A `CondStepAccount` is the fully indexed account with a constant opening (revision r3,
pre-freeze; review F06). -/
def CondStepAccount.toCondPermit {κ : Type v} (A : CondStepAccount κ B) :
    CondPermitStepAccount κ B :=
  ⟨fun _ => A.permitted, A.realizedAt, A.realizedAt_le⟩

/-- Fixing one condition gives a plain step account. -/
def CondStepAccount.at {κ : Type v} (A : CondStepAccount κ B) (c : κ) : StepAccount B :=
  ⟨A.permitted, A.realizedAt c, A.realizedAt_le c⟩

/-- Fixing one kind gives a plain step account. -/
def KindStepAccount.for {K : Type v} (A : KindStepAccount K B) (k : K) : StepAccount B :=
  ⟨A.permittedFor k, A.realizedFor k, A.realizedFor_le k⟩

/-- A realized route is a permitted route. -/
theorem StepAccount.route_permitted (A : StepAccount B) {a b : B}
    (h : Route A.realized a b) : Route A.permitted a b :=
  transGen_of_imp A.realized_le h

/-- **Realized passage entails the opening** at family level. -/
theorem realized_entails_permitted (F : W → Prop) (acc : W → StepAccount B) (a b : B)
    (h : QuestionStatus.Entailed F (fun w => (acc w).realized a b)) :
    QuestionStatus.Entailed F (fun w => (acc w).permitted a b) :=
  ⟨h.1, fun w hw => (acc w).realized_le a b (h.2 w hw)⟩

/-- Possible passage makes the opening possible. -/
theorem realized_possible_permitted (F : W → Prop) (acc : W → StepAccount B) (a b : B)
    (h : ∃ w, F w ∧ (acc w).realized a b) : ∃ w, F w ∧ (acc w).permitted a b :=
  let ⟨w, hw, hr⟩ := h
  ⟨w, hw, (acc w).realized_le a b hr⟩

/-- An excluded opening excludes passage. -/
theorem permitted_excluded_realized_excluded (F : W → Prop) (acc : W → StepAccount B) (a b : B)
    (h : QuestionStatus.Excluded F (fun w => (acc w).permitted a b)) :
    QuestionStatus.Excluded F (fun w => (acc w).realized a b) :=
  ⟨h.1, fun w hw hr => h.2 w hw ((acc w).realized_le a b hr)⟩

/-- Condition-indexed form: passage entailed under some condition entails the opening. -/
theorem realizedAt_entails_permitted {κ : Type v} (F : W → Prop) (acc : W → CondStepAccount κ B)
    (c : κ) (a b : B) (h : QuestionStatus.Entailed F (fun w => (acc w).realizedAt c a b)) :
    QuestionStatus.Entailed F (fun w => (acc w).permitted a b) :=
  realized_entails_permitted F (fun w => (acc w).at c) a b h

/-- The embedding agrees with fixing a condition (revision r3, pre-freeze; review F06). -/
theorem CondStepAccount.toCondPermit_at {κ : Type v} (A : CondStepAccount κ B) (c : κ) :
    A.toCondPermit.at c = A.at c := rfl

/-- Under the embedding the opening is the same under every condition (revision r3, pre-freeze;
review F06; the reviewer's S2-F observation). -/
theorem CondStepAccount.toCondPermit_condition_free {κ : Type v} (A : CondStepAccount κ B)
    (c c' : κ) (a b : B) :
    A.toCondPermit.permittedAt c a b ↔ A.toCondPermit.permittedAt c' a b := Iff.rfl

/-- **Fully indexed form: passage entailed under `c` entails the opening under `c`** (revision r3,
pre-freeze; review F06). -/
theorem realizedAt_entails_permittedAt {κ : Type v} (F : W → Prop)
    (acc : W → CondPermitStepAccount κ B) (c : κ) (a b : B)
    (h : QuestionStatus.Entailed F (fun w => (acc w).realizedAt c a b)) :
    QuestionStatus.Entailed F (fun w => (acc w).permittedAt c a b) :=
  realized_entails_permitted F (fun w => (acc w).at c) a b h

end StepAccounts

/-! ## Observed traversals, general form (P2a, P2b) -/

section Traversal

variable {W : Type w} {B : Type u}

/-- **P2a, general.** In every account of the family where the traversal is observed, it is
realized by a route from `a` to `b`. -/
def TraversalRouteG (F : W → Prop) (st : W → B → B → Prop) (obs : W → Prop) (a b : B) : Prop :=
  ∀ w, F w → obs w → Route (st w) a b

/-- **P2b, general.** In every account of the family where the traversal is observed, it is
realized by one step `a → b`. This is the one-step premise; its warrant is evidence excluding every
intermediate at the grain, not the traversal itself. -/
def TraversalRealizesG (F : W → Prop) (st : W → B → B → Prop) (obs : W → Prop) (a b : B) : Prop :=
  ∀ w, F w → obs w → st w a b

/-- P2b gives P2a. -/
theorem traversalRoute_of_realizes {F : W → Prop} {st : W → B → B → Prop} {obs : W → Prop}
    {a b : B} (h : TraversalRealizesG F st obs a b) : TraversalRouteG F st obs a b :=
  fun w hw ho => route_of_direct (h w hw ho)

/-- P2a with the observation holding throughout an inhabited family entails the route. -/
theorem entailed_route_of_traversal {F : W → Prop} {st : W → B → B → Prop} {obs : W → Prop}
    {a b : B} (hne : ∃ w, F w) (hobs : ∀ w, F w → obs w) (h : TraversalRouteG F st obs a b) :
    QuestionStatus.Entailed F (fun w => Route (st w) a b) :=
  ⟨hne, fun w hw => h w hw (hobs w hw)⟩

/-- P2b with the observation holding throughout an inhabited family entails the step. -/
theorem entailed_step_of_traversal {F : W → Prop} {st : W → B → B → Prop} {obs : W → Prop}
    {a b : B} (hne : ∃ w, F w) (hobs : ∀ w, F w → obs w) (h : TraversalRealizesG F st obs a b) :
    QuestionStatus.Entailed F (fun w => st w a b) :=
  ⟨hne, fun w hw => h w hw (hobs w hw)⟩

/-- P2a on the family qualified by the observation. -/
theorem entailed_route_of_traversal_qualified {F : W → Prop} {st : W → B → B → Prop}
    {obs : W → Prop} {a b : B} (hne : ∃ w, F w ∧ obs w) (h : TraversalRouteG F st obs a b) :
    QuestionStatus.Entailed (fun w => F w ∧ obs w) (fun w => Route (st w) a b) :=
  ⟨hne, fun w hw => h w hw.1 hw.2⟩

/-- P2b on the family qualified by the observation. -/
theorem entailed_step_of_traversal_qualified {F : W → Prop} {st : W → B → B → Prop}
    {obs : W → Prop} {a b : B} (hne : ∃ w, F w ∧ obs w) (h : TraversalRealizesG F st obs a b) :
    QuestionStatus.Entailed (fun w => F w ∧ obs w) (fun w => st w a b) :=
  ⟨hne, fun w hw => h w hw.1 hw.2⟩

/-- An observed traversal read as realized passage (P2b on the realized relation) entails the
opening on the observation-qualified family. -/
theorem entailed_permitted_of_traversal {F : W → Prop} {acc : W → StepAccount B}
    {obs : W → Prop} {a b : B} (hne : ∃ w, F w ∧ obs w)
    (h : TraversalRealizesG F (fun w => (acc w).realized) obs a b) :
    QuestionStatus.Entailed (fun w => F w ∧ obs w) (fun w => (acc w).permitted a b) :=
  realized_entails_permitted _ acc a b (entailed_step_of_traversal_qualified hne h)

/-- The OneStep example premise `Examples.TraversalRealizes` is the instance of
`TraversalRealizesG` at `Examples.st`, with the observation `obs d = true`. -/
theorem oneStep_traversal_instance (F : OneStep.Examples.Dir → Prop)
    (obs : OneStep.Examples.Dir → Bool) :
    (∀ d, F d → OneStep.Examples.TraversalRealizes obs d) ↔
      TraversalRealizesG F OneStep.Examples.st (fun d => obs d = true) .a .b :=
  Iff.rfl

end Traversal

/-! ## Examples and controls -/

namespace Examples

/-! ### Two exits sharing a hazard (F8 control) -/

/-- Bearers: the room, the landing, and two exits. -/
inductive Bx | room | landing | front | rear
  deriving DecidableEq

open Bx

/-- Separate exits: `room → landing → front` and `room → rear`. -/
def sep : Bx → Bx → Prop
  | room, landing => True
  | landing, front => True
  | room, rear => True
  | _, _ => False

/-- After a fire at the landing: modular on the landing, and blocking it (every step involving
the landing is gone). The blocking is a choice of this example, not a consequence of modularity.
(revision r3, pre-freeze; review F02) -/
def sepFire : Bx → Bx → Prop
  | room, rear => True
  | _, _ => False

/-- Shared intermediate: both exits pass the landing. -/
def shared : Bx → Bx → Prop
  | room, landing => True
  | landing, front => True
  | landing, rear => True
  | _, _ => False

theorem sepFire_modular : ModularIntervention sep sepFire landing := by
  intro x y hx hy
  cases x <;> cases y <;> simp_all [sep, sepFire]

theorem sharedFire_modular : ModularIntervention shared (fun _ _ => False) landing := by
  intro x y hx hy
  cases x <;> cases y <;> simp_all [shared]

/-- **Separate exits under a landing fire.** Before: both exits are reached. Every front route
passes the landing. After the intervention `sepFire`: the rear route survives (derived by
`routeVia_survives_modular`, which uses only modularity), and the front route is lost. The loss
comes from `sepFire` *blocking* the landing, not from modularity: modularity only preserves
(`modular_identity_keeps_front`); the loss is derived from the blocking premise in
`separate_exits_landing_by_block`. The two routes are independent. (revision r3, pre-freeze;
review F02; statement unchanged) -/
theorem separate_exits_landing :
    Route sep room front ∧ Route sep room rear ∧
      (∀ I, RouteVia sep I room front → landing ∈ I) ∧
      RouteVia sepFire ∅ room rear ∧ ¬ Route sepFire room front ∧
      IndependentRoutes sep room front rear := by
  have hf : RouteVia sep {landing} room front :=
    Relation.TransGen.tail (b := landing)
      (Relation.TransGen.single ⟨(trivial : sep room landing), Or.inr rfl⟩)
      ⟨(trivial : sep landing front), Or.inl rfl⟩
  have hr : RouteVia sep ∅ room rear :=
    Relation.TransGen.single ⟨(trivial : sep room rear), Or.inl rfl⟩
  refine ⟨routeVia_route hf, routeVia_route hr, ?_, ?_, ?_, ⟨{landing}, ∅, by simp, hf, hr⟩⟩
  · intro I h
    refine mem_of_routeVia_last (m := landing) ?_ (by decide) (by decide) h
    intro c hc; cases c <;> first | rfl | exact hc.elim
  · exact routeVia_survives_modular sepFire_modular (Set.notMem_empty _) (by decide) (by decide) hr
  · exact not_route_of_no_pred (fun c hc => by cases c <;> exact hc)

/-- `sepFire` blocks the landing (revision r3, pre-freeze; review F02). -/
theorem sepFire_blocked : Blocked sepFire landing := by
  intro x
  cases x <;> exact ⟨fun h => h, fun h => h⟩

/-- **Every front route passes the landing** (revision r3, pre-freeze; review F02/F18). This is the
formal content the layout supplies. -/
theorem front_passes_landing : PassesThrough sep landing room front := by
  intro I h
  refine mem_of_routeVia_last (m := landing) ?_ (by decide) (by decide) h
  intro c hc; cases c <;> first | rfl | exact hc.elim

/-- **The front-route loss derived from the blocking premise** (revision r3, pre-freeze; review
F02/F18): modularity on the landing, `Blocked sepFire landing`, and "every front route passes the
landing" give no front route; the rear route survives by modularity alone. -/
theorem separate_exits_landing_by_block :
    PassesThrough sep landing room front ∧ Blocked sepFire landing ∧
      ¬ Route sepFire room front ∧ Route sepFire room rear :=
  ⟨front_passes_landing, sepFire_blocked,
    route_lost_of_modular_block sepFire_modular sepFire_blocked front_passes_landing,
    routeVia_route (separate_exits_landing).2.2.2.1⟩

/-- **Control: modularity without blocking keeps the front route** (revision r3, pre-freeze; review
F02; the reviewer's S2-B `identity_modular_keeps_front`). The identity intervention is modular on
the landing, and the front route survives. -/
theorem modular_identity_keeps_front :
    ModularIntervention sep sep landing ∧ ¬ Blocked sep landing ∧ Route sep room front :=
  ⟨fun _ _ _ _ => Iff.rfl, fun h => (h room).1 trivial, (separate_exits_landing).1⟩

/-- **Shared exits under a landing fire.** Both exits are reached before; after the intervention
that removes every step (modular on the landing, and blocking it) neither is. The loss comes from
the blocking, not from modularity. (revision r3, pre-freeze; review F02; statement unchanged) -/
theorem shared_exits_landing :
    Route shared room front ∧ Route shared room rear ∧
      ¬ Route (fun _ _ : Bx => False) room front ∧ ¬ Route (fun _ _ : Bx => False) room rear := by
  refine ⟨Relation.TransGen.tail (Relation.TransGen.single (show shared room landing from trivial))
      (show shared landing front from trivial),
    Relation.TransGen.tail (Relation.TransGen.single (show shared room landing from trivial))
      (show shared landing rear from trivial),
    not_route_of_no_pred (fun _ h => h), not_route_of_no_pred (fun _ h => h)⟩

/-- **Two exits are not two independent routes.** In the shared model every route to either exit
passes the landing, so no pair of routes has disjoint intermediates. -/
theorem shared_not_independent : ¬ IndependentRoutes shared room front rear := by
  rintro ⟨I₁, I₂, hd, h₁, h₂⟩
  have hs : ∀ c, shared room c → c = landing := by
    intro c hc; cases c <;> first | rfl | exact hc.elim
  have m₁ := mem_of_routeVia_head hs (by decide) h₁
  have m₂ := mem_of_routeVia_head hs (by decide) h₂
  exact Set.disjoint_left.mp hd m₁ m₂

/-! ### Smoke up the stair (revision r3, pre-freeze; case R6) -/

/-- Bearers with a stair above the landing. -/
inductive Bs | room | landing | stair | upper | front | rear
  deriving DecidableEq

/-- Separate exits, with the landing also leading up a stair: `room → landing → front`,
`room → rear`, `landing → stair → upper`. -/
def sepS : Bs → Bs → Prop
  | .room, .landing => True
  | .landing, .front => True
  | .room, .rear => True
  | .landing, .stair => True
  | .stair, .upper => True
  | _, _ => False

/-- A landing fire whose smoke rises up the stair: every landing step is gone and the stair step
`stair → upper` is gone too; the rear step `room → rear` is untouched. -/
def smokeFire : Bs → Bs → Prop
  | .room, .rear => True
  | _, _ => False

/-- **Route survival without global modularity** (revision r3, pre-freeze; case R6). The smoke
intervention is not modular on the landing (it changes the stair step, which does not involve the
landing), so `routeVia_survives_modular` does not apply; it is modular on the rear route's own
bearers `{room, rear}`, and the rear route survives by `routeVia_survives_modularOn`. The front
route is lost. -/
theorem smoke_rear_survives :
    ¬ ModularIntervention sepS smokeFire .landing ∧
      ModularOn sepS smokeFire (insert .room (insert .rear ∅)) ∧
      RouteVia smokeFire ∅ .room .rear ∧ ¬ Route smokeFire .room .front := by
  have hOn : ModularOn sepS smokeFire (insert .room (insert .rear ∅)) := by
    intro x y hx hy hr
    simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> trivial
  have hr : RouteVia sepS ∅ .room .rear :=
    Relation.TransGen.single ⟨(trivial : sepS .room .rear), Or.inl rfl⟩
  refine ⟨fun hM => ?_, hOn, routeVia_survives_modularOn hOn hr,
    not_route_of_no_pred (fun c hc => by cases c <;> exact hc)⟩
  exact (hM .stair .upper (by decide) (by decide)).mpr trivial

/-! ### Opening against passage (F7 controls) -/

open OneStep.Examples (P2 Cond)

/-- A two-way opening between `a` and `b`. -/
def opening : P2 → P2 → Prop := fun x y => x ≠ y

/-- Three accounts with the same opening: no passage, passage `a → b`, passage `b → a`. -/
inductive Pass | none | ab | ba
  deriving DecidableEq

def passAcc : Pass → StepAccount P2
  | .none => ⟨opening, fun _ _ => False, fun _ _ h => h.elim⟩
  | .ab => ⟨opening, fun x y => x = .a ∧ y = .b,
      fun _ _ ⟨hx, hy⟩ => by subst hx hy; exact (by decide : P2.a ≠ P2.b)⟩
  | .ba => ⟨opening, fun x y => x = .b ∧ y = .a,
      fun _ _ ⟨hx, hy⟩ => by subst hx hy; exact (by decide : P2.b ≠ P2.a)⟩

/-- **An entailed opening leaves passage mixed.** On the family {no passage, passage `a → b`}, the
opening `a → b` is entailed and the passage is mixed. -/
theorem permitted_entailed_realized_mixed :
    QuestionStatus.Entailed (fun p => p = Pass.none ∨ p = Pass.ab)
        (fun p => (passAcc p).permitted .a .b) ∧
      QuestionStatus.MixedAnswers (fun p => p = Pass.none ∨ p = Pass.ab)
        (fun p => (passAcc p).realized .a .b) := by
  refine ⟨⟨⟨.none, Or.inl rfl⟩, fun p _ => ?_⟩, ⟨.ab, Or.inr rfl, rfl, rfl⟩,
    ⟨.none, Or.inl rfl, fun h => h⟩⟩
  cases p <;> exact (by decide : P2.a ≠ P2.b)

/-- **The opening does not give the direction of passage.** On the family {passage `a → b`,
passage `b → a`}, the opening is entailed both ways, passage occurred in each account, and each
ordered passage is mixed. -/
theorem permitted_not_direction :
    let F : Pass → Prop := fun p => p = .ab ∨ p = .ba
    QuestionStatus.Entailed F (fun p => (passAcc p).permitted .a .b ∧ (passAcc p).permitted .b .a) ∧
      QuestionStatus.Entailed F
        (fun p => (passAcc p).realized .a .b ∨ (passAcc p).realized .b .a) ∧
      QuestionStatus.MixedAnswers F (fun p => (passAcc p).realized .a .b) ∧
      QuestionStatus.MixedAnswers F (fun p => (passAcc p).realized .b .a) := by
  intro F
  refine ⟨⟨⟨.ab, Or.inl rfl⟩, fun p hp => ?_⟩, ⟨⟨.ab, Or.inl rfl⟩, fun p hp => ?_⟩,
    ⟨⟨.ab, Or.inl rfl, rfl, rfl⟩, ⟨.ba, Or.inr rfl, fun h => by cases h.1⟩⟩,
    ⟨⟨.ba, Or.inr rfl, rfl, rfl⟩, ⟨.ab, Or.inl rfl, fun h => by cases h.1⟩⟩⟩
  · rcases hp with rfl | rfl <;> exact ⟨(by decide : P2.a ≠ P2.b), (by decide : P2.b ≠ P2.a)⟩
  · rcases hp with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- A condition-indexed account: one opening, passage `a → b` under the test condition and
`b → a` under the other (pressure-dependent direction through the same holes). -/
def condAcc : CondStepAccount Cond P2 where
  permitted := opening
  realizedAt
    | .test => fun x y => x = .a ∧ y = .b
    | .other => fun x y => x = .b ∧ y = .a
  realizedAt_le := by
    intro c x y h
    cases c <;> obtain ⟨rfl, rfl⟩ := h
    · exact (by decide : P2.a ≠ P2.b)
    · exact (by decide : P2.b ≠ P2.a)

/-- **Realized direction follows the condition; the opening does not.** -/
theorem realized_direction_by_condition :
    condAcc.permitted .a .b ∧ condAcc.permitted .b .a ∧
      condAcc.realizedAt .test .a .b ∧ ¬ condAcc.realizedAt .test .b .a ∧
      condAcc.realizedAt .other .b .a ∧ ¬ condAcc.realizedAt .other .a .b := by
  refine ⟨(by decide : P2.a ≠ P2.b), (by decide : P2.b ≠ P2.a), ⟨rfl, rfl⟩, ?_, ⟨rfl, rfl⟩, ?_⟩
  · intro h; cases h.1
  · intro h; cases h.1

/-! ### Condition-dependent opening: a pressure-seated seal (revision r3, pre-freeze; review F06) -/

/-- Supply pressure. -/
inductive Pressure | low | high
  deriving DecidableEq

/-- The seal's opening from the supply side `a` to the downstream side `b`: a leak path at low
pressure; the seal seats at high pressure and closes it. -/
def sealOpen : Pressure → P2 → P2 → Prop
  | .low => fun x y => x = .a ∧ y = .b
  | .high => fun _ _ => False

/-- A pressure-seated seal: passage is realized exactly where the leak path is open. -/
def sealAcc : CondPermitStepAccount Pressure P2 where
  permittedAt := sealOpen
  realizedAt := sealOpen
  realizedAt_le := fun _ _ _ h => h

/-- **The seal is permitted at low pressure and not at high, and passage follows.** -/
theorem seal_permission_by_condition :
    sealAcc.permittedAt .low .a .b ∧ ¬ sealAcc.permittedAt .high .a .b ∧
      sealAcc.realizedAt .low .a .b ∧ ¬ sealAcc.realizedAt .high .a .b :=
  ⟨⟨rfl, rfl⟩, fun h => h, ⟨rfl, rfl⟩, fun h => h⟩

/-- **Permission can depend on the condition.** -/
theorem permission_can_depend_on_condition :
    ∃ (A : CondPermitStepAccount Pressure P2) (c c' : Pressure),
      A.permittedAt c .a .b ∧ ¬ A.permittedAt c' .a .b :=
  ⟨sealAcc, .low, .high, seal_permission_by_condition.1, seal_permission_by_condition.2.1⟩

/-- **No condition-independent opening represents the seal**: `CondStepAccount` cannot carry it. -/
theorem seal_not_condStep :
    ¬ ∃ A : CondStepAccount Pressure P2, A.toCondPermit.permittedAt = sealAcc.permittedAt := by
  rintro ⟨A, hA⟩
  have e1 : A.permitted .a .b = (P2.a = .a ∧ P2.b = .b) :=
    congrFun (congrFun (congrFun hA .low) .a) .b
  have e2 : A.permitted .a .b = False :=
    congrFun (congrFun (congrFun hA .high) .a) .b
  exact cast e2 (cast e1.symm ⟨rfl, rfl⟩)

/-! ### Traversal: a route premise alone leaves the step mixed -/

/-- **Control (general premise, OneStep data).** On OneStep's family of a route-only account and a
route-plus-step account, with the traversal observed in both, `TraversalRouteG` holds and the
route is entailed, while the step is mixed. -/
theorem traversal_route_only_leaves_step_mixed :
    TraversalRouteG (fun _ : OneStep.Examples.A2 => True) OneStep.Examples.acc (fun _ => True)
        .a .b ∧
      QuestionStatus.Entailed (fun _ : OneStep.Examples.A2 => True)
        (fun w => Route (OneStep.Examples.acc w) .a .b) ∧
      QuestionStatus.MixedAnswers (fun _ : OneStep.Examples.A2 => True)
        (fun w => OneStep.Examples.acc w .a .b) := by
  obtain ⟨hR, hM⟩ := OneStep.Examples.traversal_by_route_leaves_step_mixed
  have hG : TraversalRouteG (fun _ : OneStep.Examples.A2 => True) OneStep.Examples.acc
      (fun _ => True) .a .b := fun w hw _ => hR w hw
  exact ⟨hG, entailed_route_of_traversal ⟨.routeOnly, trivial⟩ (fun _ _ => trivial) hG, hM⟩

/-! ### Traverser kind (optional) -/

/-- Two traverser kinds. -/
inductive Kind | mouse | rat
  deriving DecidableEq

/-- Mesh states and passage records: intact mesh; displaced mesh with a rat passage; displaced
mesh with no rat passage. -/
inductive Mesh | intact | displacedPassed | displacedNot
  deriving DecidableEq

/-- Outside is `a`, the crawlspace `b`. -/
def meshAcc : Mesh → KindStepAccount Kind P2
  | .intact => ⟨fun k x y => k = .mouse ∧ x = .a ∧ y = .b, fun _ _ _ => False,
      fun _ _ _ h => h.elim⟩
  | .displacedPassed => ⟨fun _ x y => x = .a ∧ y = .b, fun k x y => k = .rat ∧ x = .a ∧ y = .b,
      fun _ _ _ h => h.2⟩
  | .displacedNot => ⟨fun _ x y => x = .a ∧ y = .b, fun _ _ _ => False, fun _ _ _ h => h.elim⟩

/-- **The intact mesh admits the small kind and excludes the large.** -/
theorem mesh_admits_small_excludes_large :
    (meshAcc .intact).permittedFor .mouse .a .b ∧ ¬ (meshAcc .intact).permittedFor .rat .a .b :=
  ⟨⟨rfl, rfl, rfl⟩, fun h => by cases h.1⟩

/-- **SD4 test ([case id withheld] shape).** On the displaced-mesh family the rat-admitting opening is
entailed while rat passage is mixed, on the same account type. -/
theorem displaced_mesh_opening_not_passage :
    QuestionStatus.Entailed (fun m => m = Mesh.displacedPassed ∨ m = Mesh.displacedNot)
        (fun m => (meshAcc m).permittedFor .rat .a .b) ∧
      QuestionStatus.MixedAnswers (fun m => m = Mesh.displacedPassed ∨ m = Mesh.displacedNot)
        (fun m => (meshAcc m).realizedFor .rat .a .b) := by
  refine ⟨⟨⟨.displacedPassed, Or.inl rfl⟩, fun m hm => ?_⟩,
    ⟨.displacedPassed, Or.inl rfl, rfl, rfl, rfl⟩, ⟨.displacedNot, Or.inr rfl, fun h => h⟩⟩
  rcases hm with rfl | rfl <;> exact ⟨rfl, rfl⟩

end Examples

end CascadeGen9.BookI.Steps
