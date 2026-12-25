import CascadeMemory.Excursion.Hiding.PortTesting

/-!
# Two limits of testing a part from its ports

A bounded route question does not notice passages heavier than its bound (`route_union_iff_of_heavy`), so no finite
list of questions `(C, S, T, ℓ)`, asking for a route from `S` to `T` within `ℓ` through the context `C` and the part,
identifies an unknown weight (`finite_menu_blind`); the questions at all bounds together do (`route_edge_iff`).  A
passage of weight zero from a port to itself changes no walk question in any context although it changes the port
traversals (`zero_loop_unseen`), so parts that may have weight zero can agree on every exact question and differ in
their traversals.
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.ProbeLimits

open Cascade.Excursion Passage Interfaces

variable {V : Type}

/-- The part with the single passage `x → y`, of weight `n`. -/
def edge (n : ℕ) (x y : V) : WRel V := fun j a b => j = n ∧ a = x ∧ b = y

theorem route_union_iff_of_heavy {C P : WRel V} {S T : V → Prop} {ℓ : ℕ} (h : ∀ j x y, P j x y → ℓ < j) :
    RouteW (union C P) S T ℓ ↔ RouteW C S T ℓ := by
  have key : ∀ {k a b}, WSteps (union C P) k a b → k ≤ ℓ → WSteps C k a b := by
    intro k a b w hk
    induction w with
    | nil a => exact .nil a
    | cons e _ ih =>
      exact .cons (e.resolve_right fun e => by have := h _ _ _ e; omega) (ih (by omega))
  exact ⟨fun ⟨a, c, k, ha, hc, h1, hk, w⟩ => ⟨a, c, k, ha, hc, h1, hk, key w hk⟩,
    fun ⟨a, c, k, ha, hc, h1, hk, w⟩ => ⟨a, c, k, ha, hc, h1, hk, wsteps_union_left w⟩⟩

theorem finite_menu_blind (x y : V) (E : List (WRel V × (V → Prop) × (V → Prop) × ℕ)) :
    ∃ N, ∀ n ≥ N, ∀ e ∈ E, (RouteW (union e.1 (edge n x y)) e.2.1 e.2.2.1 e.2.2.2 ↔
      RouteW e.1 e.2.1 e.2.2.1 e.2.2.2) := by
  induction E with
  | nil => exact ⟨0, by simp⟩
  | cons e E ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max N (e.2.2.2 + 1), fun n hn => List.forall_mem_cons.2
      ⟨route_union_iff_of_heavy ?_, hN n ((le_max_left ..).trans hn)⟩⟩
    rintro j a b ⟨rfl, -⟩
    exact (le_max_right ..).trans hn

theorem route_edge_iff {n : ℕ} (hn : 1 ≤ n) (x y : V) (ℓ : ℕ) :
    RouteW (union none (edge n x y)) (· = x) (· = y) ℓ ↔ n ≤ ℓ := by
  refine ⟨fun ⟨a, c, k, _, _, h1, hk, w⟩ => ?_,
    fun h => ⟨x, y, n, rfl, rfl, hn, h, single (.inr ⟨rfl, rfl, rfl⟩)⟩⟩
  cases walk_none_iff.1 w with
  | nil => omega
  | cons e _ => obtain ⟨rfl, -⟩ := e; omega

theorem zero_loop_unseen {In Face : V → Prop} {x : V} (hx : Face x) :
    PartOf (edge 0 x x) In Face ∧ Trav (edge 0 x x) Face 0 x x ∧ ¬ Trav none Face 0 x x ∧
      ∀ (C : WRel V) k a b, WSteps (union C (edge 0 x x)) k a b ↔ WSteps (union C none) k a b := by
  refine ⟨fun _ _ _ ⟨_, ha, hb⟩ => ⟨.inr (ha ▸ hx), .inr (hb ▸ hx)⟩,
    ⟨hx, hx, 0, x, 0, rfl, ⟨rfl, rfl, rfl⟩, .nil x⟩, fun ⟨_, _, _, _, _, _, h, _⟩ => h,
    fun C k a b => ⟨fun w => ?_, fun w => w.mono fun _ _ _ h => h.imp id False.elim⟩⟩
  induction w with
  | nil a => exact .nil a
  | cons e _ ih =>
    rcases e with e | ⟨rfl, rfl, rfl⟩
    · exact .cons (.inl e) ih
    · rwa [Nat.zero_add]

end Cascade.Excursion.Hiding.ProbeLimits
