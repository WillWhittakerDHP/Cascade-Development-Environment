import CascadeMemory.Excursion.Hiding.PortTesting
import CascadeMemory.Excursion.Hiding.RouteIsolation

/-!
# Restricted contexts and endpoints, waiting and branching: counterexamples

1. **Contexts that contain a fixed organization `C₀`.**  Bounded exterior experiments in these contexts agree on two
   parts exactly if each dominates the other in the `C₀`-relative least-weight relation on the interface
   (`restricted_bounded_full_abstraction`).  This can be strictly coarser than the parts' own port relation: with a
   one-step bypass in every context, a part that passes and a part that passes nothing are indistinguishable
   (`Bypass.bypass_conceals_passage`).  Without a fixed organization, agreement on exact routes in the empty context
   with endpoints at the ports gives agreement in every context (`empty_ctx_suffices`).  All passages of the parts and
   of `C₀` have positive weight, `C₀` avoids the interior, and for the first equivalence the interface is disjoint from
   the interior.
2. **Accessible endpoints in the drain** (`Drain.drain_accessible_conceals_trap`): with walks ending at the
   sewer, the room or outdoors, a dry and a wet trap behind a
   closing valve give identical walks of every length, while their port behaviours differ.
3. **Repeated observation** (`TrapTime.run_evap`, `TrapTime.trap_fut_iff`): under the evaporation law,
   repeated exterior observation recovers the trap's depth exactly.
4. **Nondeterministic operations** (`Branch.may_equiv`, `Branch.must_separates`): two states can agree on every
   may-question after every word and differ on a must-question.
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.Counterexamples

open Cascade.Excursion Passage Interfaces Inquiry.Revision
open Withdrawal.Ledgers.EntryLedger (runOps Fut le_fut fut_mono)

variable {V : Type}

/-! ## 1. Restricted contexts -/

/-- `C₀`-relative least-weight domination on the interface: wherever `C₀` with `P` joins two ports by a walk of positive
weight, `C₀` with `P'` joins them by one of positive weight no greater. -/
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
  obtain ⟨k', hk, w⟩ := replace_walk (P' := P') noLonger (fun _ => ⟨le_rfl, id⟩) hP C.avoids (fun j x y t =>
    let ⟨j', h1, h2, w⟩ := h x y t.1 t.2.1 j (pos_trav hpos j x y t) (wsteps_union_right (trav_walk t))
    ⟨j', ⟨h1, fun _ => h2⟩, w.mono fun _ _ _ e => e.imp (hC _ _ _) id⟩) (hS a ha) (hT c hc) w
  exact ⟨a, c, k', ha, hc, hk.2 h1, hk.1.trans h2, w⟩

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

open Examples.BenchTest

/-! The fixed surrounding organization is `Interfaces.Examples.BenchTest.short`, a one-step bypass `0 → 1` around the
part. -/

theorem bypass_ctx : CtxOf short In := by
  rintro j x y ⟨-, rfl, rfl⟩; simp [In]

theorem disjoint : Interfaces.Disjoint In Face := by
  intro x; unfold Face In; revert x; decide

theorem long_part : PartOf long In Face := by
  rintro j x y ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [In, Face]

theorem none_part : PartOf (none : WRel (Fin 4)) In Face := fun _ _ _ h => h.elim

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

theorem bypass_conceals_passage :
    (∀ C : Context In, Extends short C → ∀ S T : Fin 4 → Prop, (∀ a, S a → ¬ In a) →
        (∀ c, T c → ¬ In c) → ∀ ℓ, RouteW (union C.rel long) S T ℓ ↔ RouteW (union C.rel none) S T ℓ) ∧
      ¬ BoolEq (Trav long Face) (Trav (none : WRel (Fin 4)) Face) := by
  constructor
  · exact (restricted_bounded_full_abstraction disjoint long_part none_part long_pos none_pos
      bypass_ctx short_pos).2 ⟨relMin_any src_long tgt_long, relMin_any src_none tgt_none⟩
  · intro h
    obtain ⟨j, ht⟩ := (h 0 1).1 ⟨2, trav_long_two⟩
    obtain ⟨_, _, _, _, _, _, hp, _⟩ := ht
    exact hp

end Bypass

/-! ## 2. The drain with accessible endpoints only -/

namespace Drain

open RouteIsolation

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

end Drain

/-! ## 3. Repeated observation -/

namespace TrapTime

open Examples.EvaporatingTrap

theorem run_evap (n m : Nat) : runOps evaporate n (List.replicate m ()) = n - m := by
  induction m generalizing n with
  | zero => simp [runOps]
  | succ m ih =>
    have := ih (n - 1)
    simp only [runOps] at this ⊢
    rw [List.replicate_succ, List.foldl_cons]
    exact this.trans (by omega)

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

end TrapTime

/-! ## 4. Nondeterministic operations -/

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

theorem may_equiv : Fut post may Set.univ (pt 0) (pt 4) := by
  refine le_fut R ?_ ?_ (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · rintro X Y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    all_goals decide
  · rintro X Y o - (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    all_goals revert o; decide

theorem must_separates : ¬ Fut post must Set.univ (pt 0) (pt 4) := by
  intro h
  have := h [0] (by simp)
  exact absurd this (by decide)

end Branch

end Cascade.Excursion.Hiding.Counterexamples
