import COMMISSIONS.«B3-A11».synthesis.Interfaces
import COMMISSIONS.«B3-A11».synthesis.Whole
import COMMISSIONS.«B3-A11».synthesis.Formation

/-!
# B3-A11 · Critic — rival constructions and counterexamples

Independent critic's probe.  Nothing here is adopted; nothing in the investigator's modules is edited.
Imports locked N-r2, the returned A08/A10 modules (through the investigator's modules), and B3-A11's
`Passage`, `Interfaces`, `Retention`, `Whole`, `Formation`.

1. **Full abstraction is relative to the experimenter's context class** (`dominateW`,
   `restricted_bounded_full_abstraction`, `bypass_conceals_passage`, `empty_ctx_suffices`).
   `Interfaces.bounded_full_abstraction` quantifies over *every* context, including the empty one, and
   allows endpoints *on the interface*.  Its completeness half uses only the empty context with
   endpoints at the ports.  If admissible contexts must contain a fixed surrounding organization `C₀`,
   the exact retained record is the `C₀`-relative least-weight relation on the interface, which can be
   strictly coarser: with a one-step bypass in every context, a part that passes and a part that
   passes nothing are indistinguishable by every bounded exterior experiment.
2. **Accessible endpoints in the actual drain** (`drain_accessible_conceals_trap`): with the house
   fixed and the experimenter restricted to sewer, room and outdoors, a dry and a wet trap behind a
   closing valve give identical walks of every length, while their port behaviours differ.
3. **What A05 already derived** (`isolates_iff_cutset`): `Whole.isolates_iff` coincides with A05's
   own route-list (cut-set) criterion on the same four parts.
4. **Concealment is single-time** (`run_evap`, `trap_fut_iff`): under the declared evaporation law,
   repeated exterior observation recovers the trap's depth exactly; the "threshold class `≥ 2`" is
   a horizon-one artefact.
5. **Nondeterminism is outside `Retention`** (`Branch.may_equiv`, `Branch.must_separates`): for
   relational operations the retained record depends on a chosen semantics (may/must/branching).
6. **The missing quantifier pattern** (`rviabChoice`, `rviab_sub_viab`, `Square.*`): controller-input /
   nature-response viability `∃x ∀s'` — the kernel `V (rviabChoice T)` of the general choice-system
   construction (`Research/ChoicePredecessor/Basic.lean`) — is strictly inside the viability kernel
   `V (viabChoice T)` and incomparable with `Inv`.
-/

set_option autoImplicit false

namespace B3A11.Critic

open Cascade.Excursion B3A11.Passage B3A11.Interfaces CascadeResearch.Revision
open EntryLedger (runOps Fut le_fut fut_mono)

variable {V : Type}

/-! ## 1. Restricted contexts -/

/-- Domination of each passage by a walk of no greater weight (positive when the passage is). -/
theorem dominateW {F G : WRel V}
    (h : ∀ j x y, F j x y → ∃ j', j' ≤ j ∧ (1 ≤ j → 1 ≤ j') ∧ WSteps G j' x y)
    {k : Nat} {a b : V} (w : WSteps F k a b) :
    ∃ k', k' ≤ k ∧ (1 ≤ k → 1 ≤ k') ∧ WSteps G k' a b := by
  induction w with
  | nil a => exact ⟨0, le_refl _, fun h => absurd h (by omega), .nil a⟩
  | @cons j k x m y hf _ ih =>
    obtain ⟨j', hj', hp, w1⟩ := h j x m hf
    obtain ⟨k', hk', hp', w2⟩ := ih
    refine ⟨j' + k', by omega, fun hjk => ?_, w1.append w2⟩
    by_cases hj : 1 ≤ j
    · have := hp hj; omega
    · have := hp' (by omega); omega

/-- `C₀`-relative least-weight domination on the interface. -/
def RelMinLe (C0 P P' : WRel V) (Face : V → Prop) : Prop :=
  ∀ x y, Face x → Face y → ∀ j, 1 ≤ j → WSteps (union C0 P) j x y →
    ∃ j', j' ≤ j ∧ 1 ≤ j' ∧ WSteps (union C0 P') j' x y

/-- A context that contains the fixed surrounding organization `C₀`. -/
def Extends (C0 : WRel V) {In : V → Prop} (C : Context In) : Prop :=
  ∀ j x y, C0 j x y → C.rel j x y

theorem restricted_sound_dir {In Face : V → Prop} {C0 P P' : WRel V}
    (hP : PartOf P In Face) (hpos : Pos P) (h : RelMinLe C0 P P' Face)
    (C : Context In) (hC : Extends C0 C) {S T : V → Prop}
    (hS : ∀ a, S a → ¬ In a) (hT : ∀ c, T c → ¬ In c) {ℓ : Nat}
    (r : RouteW (union C.rel P) S T ℓ) : RouteW (union C.rel P') S T ℓ := by
  obtain ⟨a, c, k, ha, hc, h1, h2, w⟩ := r
  rw [plug hP C.avoids (hS a ha) (hT c hc)] at w
  obtain ⟨k', hk', hp, w'⟩ := dominateW (G := union C.rel P') (by
    rintro j x y (hx | hx)
    · exact ⟨j, le_refl _, id, single (Or.inl hx)⟩
    · have hj := pos_trav hpos j x y hx
      obtain ⟨j', hj', hj1, w0⟩ := h x y hx.1 hx.2.1 j hj
        ((trav_walk hx).mono fun _ _ _ h => Or.inr h)
      exact ⟨j', hj', fun _ => hj1, w0.mono fun _ _ _ h => h.imp (hC _ _ _) id⟩) w
  exact ⟨a, c, k', ha, hc, hp h1, by omega, w'⟩

/-- **Full abstraction relative to a fixed surrounding organization.**  When every admissible context
must contain `C₀`, bounded exterior indistinguishability is exactly mutual `C₀`-relative least-weight
domination on the interface — not equality of the part's own least-weight port relation. -/
theorem restricted_bounded_full_abstraction {In Face : V → Prop} {C0 P P' : WRel V}
    (hd : Interfaces.Disjoint In Face) (hP : PartOf P In Face) (hP' : PartOf P' In Face)
    (hpos : Pos P) (hpos' : Pos P') (hC0 : CtxOf C0 In) (hC0p : Pos C0) :
    (∀ C : Context In, Extends C0 C → ∀ S T : V → Prop, (∀ a, S a → ¬ In a) →
        (∀ c, T c → ¬ In c) → ∀ ℓ, RouteW (union C.rel P) S T ℓ ↔ RouteW (union C.rel P') S T ℓ) ↔
      RelMinLe C0 P P' Face ∧ RelMinLe C0 P' P Face := by
  constructor
  · intro h
    have key : ∀ x y, Face x → Face y → ∀ j, RouteW (union C0 P) (· = x) (· = y) j ↔
        RouteW (union C0 P') (· = x) (· = y) j :=
      fun x y hx hy j => h ⟨C0, hC0, hC0p⟩ (fun _ _ _ h => h) _ _
        (fun a (ha : a = x) => ha ▸ hd x hx) (fun c (hc : c = y) => hc ▸ hd y hy) j
    constructor
    · intro x y hx hy j hj w
      obtain ⟨a, c, k, rfl, rfl, h1, h2, w'⟩ :=
        (key x y hx hy j).1 ⟨x, y, j, rfl, rfl, hj, le_refl _, w⟩
      exact ⟨k, h2, h1, w'⟩
    · intro x y hx hy j hj w
      obtain ⟨a, c, k, rfl, rfl, h1, h2, w'⟩ :=
        (key x y hx hy j).2 ⟨x, y, j, rfl, rfl, hj, le_refl _, w⟩
      exact ⟨k, h2, h1, w'⟩
  · rintro ⟨h₁, h₂⟩ C hC S T hS hT ℓ
    exact ⟨restricted_sound_dir hP hpos h₁ C hC hS hT, restricted_sound_dir hP' hpos' h₂ C hC hS hT⟩

/-- **The contexts are idle in the investigator's completeness proof**: agreement on exact routes in
the *empty* context, with endpoints at the ports, already forces agreement in every context. -/
theorem empty_ctx_suffices {In Face : V → Prop} {P P' : WRel V}
    (hP : PartOf P In Face) (hP' : PartOf P' In Face) (hpos : Pos P) (hpos' : Pos P')
    (h : ∀ x y, Face x → Face y → ∀ k, 1 ≤ k →
      (ExactRoute (union none P) (· = x) (· = y) k ↔ ExactRoute (union none P') (· = x) (· = y) k))
    (C : Context In) {S T : V → Prop} (hS : ∀ a, S a → ¬ In a) (hT : ∀ c, T c → ¬ In c) (k : Nat) :
    ExactRoute (union C.rel P) S T k ↔ ExactRoute (union C.rel P') S T k := by
  refine exact_sound hP hP' C.avoids (fun j x y => ⟨fun ht => ?_, fun ht => ?_⟩) hS hT k
  · have ⟨hx, hy, _⟩ := ht
    have hj := pos_trav hpos j x y ht
    exact (exact_empty_iff hx hy hj).1 ((h x y hx hy j hj).1 ((exact_empty_iff hx hy hj).2 ht))
  · have ⟨hx, hy, _⟩ := ht
    have hj := pos_trav hpos' j x y ht
    exact (exact_empty_iff hx hy hj).1 ((h x y hx hy j hj).2 ((exact_empty_iff hx hy hj).2 ht))

/-! ### A bypass conceals whether the part passes at all -/

namespace Bypass

open Interfaces.Example

/- The fixed surrounding organization, a one-step bypass `0 → 1` around the part, is the relation
`Interfaces.Example.short` (there a part, here a context that every admissible context extends). -/

theorem bypass_ctx : CtxOf short In := by
  rintro j x y ⟨-, rfl, rfl⟩; simp [In]

theorem bypass_pos : Pos short := fun _ _ _ h => h.1.ge

theorem disjoint : Interfaces.Disjoint In Face := by
  intro x; unfold Face In; revert x; decide

theorem long_part : PartOf long In Face := by
  rintro j x y ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [In, Face]

theorem none_part : PartOf (none : WRel (Fin 4)) In Face := fun _ _ _ h => h.elim

/-- A nonempty walk whose passages leave `{0,2}` and enter `{1,2}` joins faces only as `0 → 1`. -/
theorem face_walk {F : WRel (Fin 4)} (hsrc : ∀ j a b, F j a b → a = 0 ∨ a = 2)
    (htgt : ∀ j a b, F j a b → b = 1 ∨ b = 2) {k : Nat} {x y : Fin 4} (hx : Face x)
    (hy : Face y) (hk : 1 ≤ k) (w : WSteps F k x y) : x = 0 ∧ y = 1 := by
  cases w with
  | nil => omega
  | @cons j r _ m _ hf w' =>
    have h1 := hsrc _ _ _ hf
    have h2 : m = y ∨ (y = 1 ∨ y = 2) := walk_end htgt w'
    have h3 := htgt _ _ _ hf
    unfold Face at hx hy
    have A : ∀ x : Fin 4, (x = 0 ∨ x = 1) → (x = 0 ∨ x = 2) → x = 0 := by decide
    have B : ∀ y : Fin 4, (y = 0 ∨ y = 1) → (y = 1 ∨ y = 2) → y = 1 := by decide
    refine ⟨A x hx h1, ?_⟩
    rcases h2 with h2 | h2
    · exact B y hy (h2 ▸ h3)
    · exact B y hy h2

theorem relMin_any {P P' : WRel (Fin 4)} (hsrc : ∀ j a b, union short P j a b → a = 0 ∨ a = 2)
    (htgt : ∀ j a b, union short P j a b → b = 1 ∨ b = 2) : RelMinLe short P P' Face := by
  intro x y hx hy j hj w
  obtain ⟨rfl, rfl⟩ := face_walk hsrc htgt hx hy hj w
  exact ⟨1, hj, le_refl _, single (Or.inl ⟨rfl, rfl, rfl⟩)⟩

theorem src_long : ∀ j a b, union short long j a b → a = 0 ∨ a = 2 := by
  rintro j a b (⟨-, rfl, -⟩ | ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩) <;> simp

theorem tgt_long : ∀ j a b, union short long j a b → b = 1 ∨ b = 2 := by
  rintro j a b (⟨-, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩) <;> simp

theorem src_none : ∀ j a b, union short (none : WRel (Fin 4)) j a b → a = 0 ∨ a = 2 := by
  rintro j a b (⟨-, rfl, -⟩ | h) <;> first | simp | exact h.elim

theorem tgt_none : ∀ j a b, union short (none : WRel (Fin 4)) j a b → b = 1 ∨ b = 2 := by
  rintro j a b (⟨-, -, rfl⟩ | h) <;> first | simp | exact h.elim

/-- **A bypass conceals whether the part passes at all.**  In every context that keeps a one-step
bypass, the part `long` (a passage `0 → 2 → 1` through the interior) and the empty part answer every
bounded exterior route question alike; yet their Boolean port relations differ, so
`Interfaces.bounded_full_abstraction`'s summary over-retains for this experimenter. -/
theorem bypass_conceals_passage :
    (∀ C : Context In, Extends short C → ∀ S T : Fin 4 → Prop, (∀ a, S a → ¬ In a) →
        (∀ c, T c → ¬ In c) → ∀ ℓ, RouteW (union C.rel long) S T ℓ ↔ RouteW (union C.rel none) S T ℓ) ∧
      ¬ BoolEq (Trav long Face) (Trav (none : WRel (Fin 4)) Face) := by
  constructor
  · exact (restricted_bounded_full_abstraction disjoint long_part none_part long_pos none_pos
      bypass_ctx bypass_pos).2 ⟨relMin_any src_long tgt_long, relMin_any src_none tgt_none⟩
  · intro h
    obtain ⟨j, ht⟩ := (h 0 1).1 ⟨2, trav_long_two⟩
    obtain ⟨_, _, _, _, _, _, hp, _⟩ := ht
    exact hp

end Bypass

/-! ## 2. The drain with accessible endpoints only -/

namespace Drain

open Whole

def dry : Cfg := (false, true, true, true)
def wetC : Cfg := (true, true, true, true)

/-- Accessible vertices: sewer, room, outdoors (`1` is a pipe junction, `4..7` part interiors). -/
def Acc (x : Fin 8) : Prop := x = 0 ∨ x = 2 ∨ x = 3

theorem wet_sub : ∀ x y : Fin 8, E wetC x y → E dry x y := by decide
theorem dead_closed : ∀ x y : Fin 8, E dry x y → (x = 1 ∨ x = 4) → (y = 1 ∨ y = 4) := by decide
theorem dry_sub : ∀ x y : Fin 8, E dry x y → ¬ (y = 1 ∨ y = 4) → E wetC x y := by decide

theorem dead_steps {k : Nat} {a b : Fin 8} (w : Steps (E dry) k a b) :
    (a = 1 ∨ a = 4) → (b = 1 ∨ b = 4) := by
  induction w with
  | nil a => exact id
  | cons he _ ih => exact fun ha => ih (dead_closed _ _ he ha)

theorem dry_to_wet {k : Nat} {a b : Fin 8} (w : Steps (E dry) k a b) (hb : ¬ (b = 1 ∨ b = 4)) :
    Steps (E wetC) k a b := by
  induction w with
  | nil a => exact .nil a
  | @cons k a m b he w ih =>
    have hm : ¬ (m = 1 ∨ m = 4) := fun hm => hb (dead_steps w hm)
    exact .cons (dry_sub _ _ he hm) (ih hb)

/-- **With the house fixed and only sewer, room and outdoors accessible, a dry and a wet trap behind a
closing valve give identical walks of every length** — while their port behaviours differ.  What the
investigator's full-abstraction theorem calls "exterior" includes standing at the junction `1`. -/
theorem drain_accessible_conceals_trap :
    (∀ a b : Fin 8, Acc b → ∀ k, Steps (E dry) k a b ↔ Steps (E wetC) k a b) ∧
      ¬ BoolEq (Trav (trap dry) trapFace) (Trav (trap wetC) trapFace) := by
  constructor
  · intro a b hb k
    refine ⟨fun w => dry_to_wet w ?_, fun w => w.mono wet_sub⟩
    have hA : ∀ b : Fin 8, Acc b → ¬ (b = 1 ∨ b = 4) := by unfold Acc; decide
    exact hA b hb
  · intro h
    obtain ⟨j, ht⟩ := (h 0 1).1 ⟨2, (trav_trap_iff dry).2 ⟨rfl, rfl, rfl, rfl⟩⟩
    have := ((trav_trap_iff wetC).1 ht).2.1
    exact absurd this (by decide)

/-! ## 3. A05's cut-set criterion -/

inductive Pt | trap | valve | plug | vent
  deriving DecidableEq

/-- A05-style local passage meanings on the same four parts. -/
def passesP : Pt → Cfg → Bool
  | .trap, c => !wet c
  | .valve, c => !closes c
  | .plug, c => !seated c
  | .vent, c => !outdoor c

/-- A05's organization: the enumerated routes from sewer to room. -/
def routes : List (List Pt) := [[.trap, .valve], [.plug], [.vent]]

/-- A05's whole condition (`Redundant.isolates`): every route has a part that does not pass. -/
def cutIsolates (c : Cfg) : Bool := routes.all (fun r => r.any (fun p => !passesP p c))

/-- **`Whole.isolates_iff` coincides with A05's own route-list criterion.**  The new content is that
the route list is computed from a graph, not that the criterion stops being stipulated. -/
theorem isolates_iff_cutset (c : Cfg) : Isolates c ↔ cutIsolates c = true := by
  rw [isolates_iff]; revert c; decide

end Drain

/-! ## 4. Concealment is single-time -/

namespace TrapTime

open Interfaces.Trap

theorem run_evap (n m : Nat) : runOps evaporate n (List.replicate m ()) = n - m := by
  induction m generalizing n with
  | zero => simp [runOps]
  | succ m ih =>
    have := ih (n - 1)
    simp only [runOps] at this ⊢
    rw [List.replicate_succ, List.foldl_cons]
    exact this.trans (by omega)

/-- **Repeated exterior observation recovers the depth exactly.**  The future quotient under the
declared loss law is the full depth, not the class `≥ 2`. -/
theorem trap_fut_iff (d d' : Nat) : Fut evaporate passes Set.univ d d' ↔ d = d' := by
  constructor
  · intro h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := h (List.replicate d ()) (by simp)
      rw [run_evap, run_evap] at this
      simp [passes] at this
      omega
    · have := h (List.replicate d' ()) (by simp)
      rw [run_evap, run_evap] at this
      simp [passes] at this
      omega
  · rintro rfl; intro w _; rfl

theorem two_three_separated : ¬ Fut evaporate passes Set.univ 2 3 := fun h =>
  absurd ((trap_fut_iff 2 3).1 h) (by decide)

end TrapTime

/-! ## 5. Nondeterministic operations: the retained record depends on a chosen semantics -/

namespace Branch

/-- `0 -a→ 1`, `1 -b→ 2`, `1 -c→ 3`;  `4 -a→ 5`, `4 -a→ 6`, `5 -b→ 7`, `6 -c→ 7`  (`a,b,c = 0,1,2`). -/
def step : Fin 8 → Fin 3 → Fin 8 → Bool
  | 0, 0, 1 => true | 1, 1, 2 => true | 1, 2, 3 => true
  | 4, 0, 5 => true | 4, 0, 6 => true | 5, 1, 7 => true | 6, 2, 7 => true
  | _, _, _ => false

/-- The deterministic lift to information states (sets of possible conditions). -/
def post (X : Fin 8 → Bool) (o : Fin 3) : Fin 8 → Bool :=
  fun y => decide (∃ x, X x = true ∧ step x o y = true)

/-- May-question: is some condition still possible? -/
def may (X : Fin 8 → Bool) : Bool := decide (∃ x, X x = true)
/-- Must-question: is `b` enabled at every possible condition? -/
def must (X : Fin 8 → Bool) : Bool := decide (∀ x, X x = true → ∃ y, step x 1 y = true)

def pt (i : Fin 8) : Fin 8 → Bool := fun x => decide (x = i)
def p56 : Fin 8 → Bool := fun x => decide (x = 5 ∨ x = 6)

def R (X Y : Fin 8 → Bool) : Prop :=
  X = Y ∨ (X = pt 0 ∧ Y = pt 4) ∨ (X = pt 1 ∧ Y = p56) ∨ (X = pt 2 ∧ Y = pt 7) ∨
    (X = pt 3 ∧ Y = pt 7)

instance (X Y : Fin 8 → Bool) : Decidable (R X Y) := by unfold R; infer_instance

/-- **Trace (may) equivalence**: `0` and `4` agree on every may-question after every word. -/
theorem may_equiv : Fut post may Set.univ (pt 0) (pt 4) := by
  refine le_fut R ?_ ?_ (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · rintro X Y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    all_goals decide
  · rintro X Y o - (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    all_goals revert o; decide

/-- **…but a must-question separates them after `a`.** -/
theorem must_separates : ¬ Fut post must Set.univ (pt 0) (pt 4) := by
  intro h
  have := h [0] (by simp)
  exact absurd this (by decide)

end Branch

/-! ## 6. Controller-input, nature-response viability -/

open B3A08.Formation
open B040
open B040.ChoicePredecessor (ChoiceSys le_V V_post V_sub_adm)

/-- `∃ x ∀ s'` as a choice system: a choice is an enabled input; its response set is the full set of
responses (inadmissible ones included).  A set is post-fixed for its predecessor when some input is
enabled at each member and every response to it stays inside; its kernel `V (rviabChoice T)` is
controller-input, nature-response viability. -/
def rviabChoice {S X : Type} (T : Sys S X) : ChoiceSys S X where
  adm := T.adm
  en s x := ∃ s', T.step s x s'
  resp s x := {s' | T.step s x s'}

theorem rviab_sub_viab {S X : Type} (T : Sys S X) :
    ChoicePredecessor.V (rviabChoice T) ⊆ ChoicePredecessor.V (viabChoice T) := by
  apply le_V
  refine (subset_P_viabChoice_iff T).2 ⟨V_sub_adm _, fun s hs => ?_⟩
  obtain ⟨-, x, ⟨s', hst⟩, hall⟩ := V_post (rviabChoice T) hs
  exact ⟨x, s', hst, hall hst⟩

namespace Square

open B3A08.Formation.Example (T₂ inv_strict)

/-- Nature may answer the only input with an inadmissible response. -/
def U : Sys Bool Unit := ⟨{true}, fun s _ _ => s = true⟩
/-! The second system — one input is a dead end, the other is safe — is A08's
`Formation.Example.T₂`, and `true ∉ Inv T₂` is A08's `Formation.Example.inv_strict`. -/

theorem U_viab : true ∈ ChoicePredecessor.V (viabChoice U) :=
  le_V _ ((subset_P_viabChoice_iff U (D := {true})).2
    ⟨le_refl _, fun _ hs => ⟨(), true, hs, rfl⟩⟩) rfl

theorem U_inv : true ∈ Inv U :=
  ⟨{true}, ⟨le_refl _, fun _ hs _ => ⟨true, hs, rfl⟩⟩, rfl⟩

theorem U_not_rviab : true ∉ ChoicePredecessor.V (rviabChoice U) := by
  intro hm
  obtain ⟨-, x, -, hall⟩ := V_post (rviabChoice U) hm
  have : false ∈ U.adm := V_sub_adm (rviabChoice U) (hall (show U.step true x false from rfl))
  exact absurd this (by simp [U])

theorem T₂_rviab : true ∈ ChoicePredecessor.V (rviabChoice T₂) :=
  le_V (rviabChoice T₂) (D := {true}) (fun _ hs => ⟨trivial, false, ⟨true, hs, rfl, rfl⟩,
    fun _ h => h.2.2⟩) rfl

/-- **The four quantifier patterns do not form a chain**: `∃x∀s'` is strictly inside `∃x∃s'` and
incomparable with A08's `∀x∃s'`. -/
theorem quantifier_square :
    (true ∈ ChoicePredecessor.V (viabChoice U) ∧ true ∈ Inv U ∧ true ∉ ChoicePredecessor.V (rviabChoice U)) ∧
      (true ∈ ChoicePredecessor.V (rviabChoice T₂) ∧ true ∉ Inv T₂) :=
  ⟨⟨U_viab, U_inv, U_not_rviab⟩, T₂_rviab, inv_strict.2⟩

end Square

end B3A11.Critic
