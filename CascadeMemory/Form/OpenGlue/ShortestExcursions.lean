import Form.OpenGlue.Excursion
import Mathlib.Order.Bounds.Basic

/-!
# How much of the outside a bounded inside route question reads

Between endpoints off the interface, a route question at bound `ℓ` reads, for each pair of distinct interface vertices,
only the least length of an excursion between them, and only when it is at most `ℓ - 2` (`route_iff_shortest`, and
`ans_iff_shortest` for the completions of a sealed cut).  For the questions at all bounds up to `ℓ`, against a class of
insides that contains every inside entering the interface at one vertex and leaving it at another, no smaller summary
suffices (`agree_iff_shortest_eq`).

For a class without some of these insides the least lengths still suffice, but a coarser summary can do.
`Cascade.Excursion.Hiding.Counterexamples.restricted_bounded_full_abstraction` finds what is retained when every context
contains a fixed part, and `Cascade.Excursion.Hiding.Counterexamples.Bypass.bypass_conceals_passage` gives an example
where it is strictly less.  `Cascade.Excursion.Hiding.Interfaces.bounded_full_abstraction` is the version for all
contexts and all bounds, with endpoints allowed on the interface.
-/

set_option autoImplicit false

namespace Cascade.Form.OpenGlue.ShortestExcursions
open Cascade.Excursion _root_.Form _root_.Form.Pres.Open

variable {V : Type} {σ σ' : ℕ → V → V → Prop} {Face : V → Prop} {s t a b : V}

/-- `k` is the least length of an excursion from `a` to `b`, these are distinct, and `k ≤ m`. -/
def shortest (σ : ℕ → V → V → Prop) (m k : ℕ) (a b : V) : Prop :=
  a ≠ b ∧ k ≤ m ∧ IsLeast {j | σ j a b} k

theorem exists_shortest {m k : ℕ} (hab : a ≠ b) (h : σ k a b) (hk : k ≤ m) : ∃ j ≤ k, shortest σ m j a b := by
  classical
  have hx : ∃ j, σ j a b := ⟨k, h⟩
  exact ⟨Nat.find hx, Nat.find_min' hx h, hab, (Nat.find_min' hx h).trans hk, Nat.find_spec hx,
    fun _ hj => Nat.find_min' hx hj⟩

theorem route_iff_shortest (E : V → V → Prop) (pos : ∀ k a b, σ k a b → 1 ≤ k) {S T : V → Prop}
    (hS : ∀ a, S a → ∀ k b, ¬ σ k a b) (hT : ∀ c, T c → ∀ k a, ¬ σ k a c) (ℓ : ℕ) :
    RouteW (Summary E σ) S T ℓ ↔ RouteW (Summary E (shortest σ (ℓ - 2))) S T ℓ := by
  have shrink : ∀ {k a c}, WSteps (Summary E σ) k a c → T c → k ≤ ℓ - 1 →
      ∃ k' ≤ k, WSteps (Summary E (shortest σ (ℓ - 2))) k' a c := by
    intro k a c w hc
    induction w with
    | nil a => exact fun _ => ⟨0, le_rfl, .nil a⟩
    | @cons j k a m c hf w ih =>
      intro hk
      obtain ⟨k', hk', w'⟩ := ih hc (by omega)
      rcases hf with ⟨rfl, he⟩ | hs
      · exact ⟨1 + k', by omega, .cons (.inl ⟨rfl, he⟩) w'⟩
      · have h1 : 1 ≤ k := by
          cases w with
          | nil => exact (hT _ hc _ _ hs).elim
          | cons hf _ => rcases hf with ⟨rfl, -⟩ | h; · omega
                         have := pos _ _ _ h; omega
        by_cases ham : a = m
        · exact ⟨k', by omega, ham ▸ w'⟩
        · obtain ⟨i, hi, hsi⟩ := exists_shortest ham hs (show j ≤ ℓ - 2 by omega)
          exact ⟨i + k', by omega, .cons (.inr hsi) w'⟩
  constructor
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
    cases w with
    | nil => omega
    | cons hf w =>
      rcases hf with ⟨rfl, he⟩ | h
      · obtain ⟨k', hk', w'⟩ := shrink w hc (by omega)
        exact ⟨a, c, 1 + k', ha, hc, by omega, by omega, .cons (.inl ⟨rfl, he⟩) w'⟩
      · exact (hS a ha _ _ h).elim
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
    exact ⟨a, c, k, ha, hc, h1, h2, w.mono fun _ _ _ h => h.imp id fun h => h.2.2.1⟩

/-- `σ` relates interface vertices by positive lengths and is closed under succession, as excursions are. -/
structure Between (Face : V → Prop) (σ : ℕ → V → V → Prop) : Prop where
  ends : ∀ {k a b}, σ k a b → Face a ∧ Face b
  pos : ∀ {k a b}, σ k a b → 1 ≤ k
  trans : ∀ {j k a b c}, σ j a b → σ k b c → σ (j + k) a c

/-- The inside with one connection from `s` into the interface at `a` and one from the interface at `b` to `t`. -/
def through (s t a b : V) (x y : V) : Prop := (x = s ∧ y = a) ∨ (x = b ∧ y = t)

theorem route_through_iff (h : Between Face σ) (hs : ¬ Face s) (ht : ¬ Face t) (ha : Face a) (hb : Face b)
    (hab : a ≠ b) (ℓ : ℕ) :
    RouteW (Summary (through s t a b) σ) (· = s) (· = t) ℓ ↔ ∃ k, σ k a b ∧ k + 2 ≤ ℓ := by
  constructor
  · rintro ⟨x, c, k, rfl, rfl, h1, h2, w⟩
    have key : ∀ {k y z}, WSteps (Summary (through x c a b) σ) k y z → z = c →
        (y = x → k = 0 ∨ ∃ j, σ j a b ∧ j + 2 ≤ k) ∧
        (Face y → 1 ≤ k ∧ (y = b ∨ ∃ j, σ j y b ∧ j + 1 ≤ k)) := by
      intro k y z w hz
      induction w with
      | nil => exact ⟨fun _ => .inl rfl, fun h => (ht (hz ▸ h)).elim⟩
      | cons hf _ ih =>
        have next := (ih hz).2
        rcases hf with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | hf
        · obtain ⟨-, e | ⟨j, hj, hk⟩⟩ := next ha
          · exact (hab e).elim
          · exact ⟨fun _ => .inr ⟨j, hj, by omega⟩, fun h => (hs h).elim⟩
        · exact ⟨fun e => (hs (e ▸ hb)).elim, fun _ => ⟨by omega, .inl rfl⟩⟩
        · refine ⟨fun e => (hs (e ▸ (h.ends hf).1)).elim, fun _ => ?_⟩
          obtain ⟨h1, rfl | ⟨j, hj, hk⟩⟩ := next (h.ends hf).2
          · exact ⟨by omega, .inr ⟨_, hf, by omega⟩⟩
          · exact ⟨by omega, .inr ⟨_, h.trans hf hj, by omega⟩⟩
    obtain h0 | ⟨j, hj, hk⟩ := (key w rfl).1 rfl
    · omega
    · exact ⟨j, hj, by omega⟩
  · rintro ⟨k, hk, hℓ⟩
    exact ⟨s, t, 1 + (k + (1 + 0)), rfl, rfl, by omega, by omega, .cons (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩)
      (.cons (.inr hk) (.cons (.inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩) (.nil t)))⟩

theorem agree_iff_shortest_eq (h : Between Face σ) (h' : Between Face σ') (hs : ¬ Face s) (ht : ¬ Face t)
    (P : Set (V → V → Prop)) (hP : ∀ a b, Face a → Face b → a ≠ b → through s t a b ∈ P) (ℓ : ℕ) :
    (∀ E ∈ P, ∀ n ≤ ℓ, RouteW (Summary E σ) (· = s) (· = t) n ↔ RouteW (Summary E σ') (· = s) (· = t) n) ↔
      shortest σ (ℓ - 2) = shortest σ' (ℓ - 2) := by
  constructor
  · intro H
    have le : ∀ {τ τ'}, Between Face τ → Between Face τ' → (∀ E ∈ P, ∀ n ≤ ℓ,
        RouteW (Summary E τ) (· = s) (· = t) n → RouteW (Summary E τ') (· = s) (· = t) n) →
        ∀ {k a b}, a ≠ b → k ≤ ℓ - 2 → τ k a b → ∃ j ≤ k, τ' j a b := by
      intro τ τ' hτ hτ' H k a b hab hk hr
      have f := hτ.ends hr
      have := hτ.pos hr
      obtain ⟨j, hj, hl⟩ := (route_through_iff hτ' hs ht f.1 f.2 hab (k + 2)).1
        (H _ (hP a b f.1 f.2 hab) _ (by omega) ((route_through_iff hτ hs ht f.1 f.2 hab _).2 ⟨k, hr, le_rfl⟩))
      exact ⟨j, by omega, hj⟩
    have sub : ∀ {τ τ'}, Between Face τ → Between Face τ' → (∀ E ∈ P, ∀ n ≤ ℓ,
        RouteW (Summary E τ) (· = s) (· = t) n ↔ RouteW (Summary E τ') (· = s) (· = t) n) →
        ∀ k a b, shortest τ (ℓ - 2) k a b → shortest τ' (ℓ - 2) k a b := by
      rintro τ τ' hτ hτ' H k a b ⟨hab, hk, hl, hm⟩
      have back : ∀ {i}, i ≤ k → τ' i a b → k ≤ i := fun hi hr => by
        obtain ⟨j, hj, hr'⟩ := le hτ' hτ (fun E hE n hn => (H E hE n hn).2) hab (hi.trans hk) hr
        exact (hm hr').trans hj
      obtain ⟨j, hj, hr⟩ := le hτ hτ' (fun E hE n hn => (H E hE n hn).1) hab hk hl
      obtain rfl := le_antisymm hj (back hj hr)
      exact ⟨hab, hk, hr, fun i hi => (le_total i j).elim (back · hi) id⟩
    exact funext fun k => funext fun a => funext fun b => propext
      ⟨sub h h' H k a b, sub h' h (fun E hE n hn => (H E hE n hn).symm) k a b⟩
  · intro H E _ n hn
    have cut : ∀ τ : ℕ → V → V → Prop,
        shortest τ (n - 2) = fun k a b => k ≤ n - 2 ∧ shortest τ (ℓ - 2) k a b := fun τ => by
      funext k a b
      exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, by omega, h3⟩, fun ⟨h2, h1, _, h3⟩ => ⟨h1, h2, h3⟩⟩
    have off : ∀ {τ}, Between Face τ → ∀ {x}, ¬ Face x → ∀ y k z, y = x → ¬ τ k y z ∧ ¬ τ k z y :=
      fun hτ x hx y k z e => ⟨fun r => hx (e ▸ (hτ.ends r).1), fun r => hx (e ▸ (hτ.ends r).2)⟩
    rw [route_iff_shortest E (fun _ _ _ => h.pos) (fun y e k z => (off h hs y k z e).1)
        (fun y e k z => (off h ht y k z e).2), cut, H, ← cut,
      ← route_iff_shortest E (fun _ _ _ => h'.pos) (fun y e k z => (off h' hs y k z e).1)
        (fun y e k z => (off h' ht y k z e).2)]

variable {R : Pres} (C : Cut R)

theorem between_exc (p : Cut.Part) : Between (C.FaceLeaf p) (C.exc p) where
  ends h := ⟨h.1, h.2.1⟩
  pos h := h.2.2.1
  trans h h' := ⟨h.1, h'.2.1, h.2.2.1.trans (Nat.le_add_right _ _), h.2.2.2.append h'.2.2.2⟩

theorem ans_iff_shortest {G : Comp} (hG : R.Completes G) {S T : List ℕ} (hS : ∀ s ∈ S, C.side s = .ins)
    (hT : ∀ t ∈ T, C.side t = .ins) (ℓ : ℕ) :
    R.Ans G S T ℓ ↔ Cut.insideRoute R (C.ins G) (shortest (C.exc (C.out G)) (ℓ - 2)) S T ℓ := by
  have off : ∀ {S : List ℕ}, (∀ s ∈ S, C.side s = .ins) → ∀ a, (∃ s ∈ S, Cut.denP R (C.ins G) s a) →
      ¬ C.FaceLeaf (C.out G) a := by
    intro S hS a h hf
    obtain ⟨⟨s, hs, hd⟩, ha⟩ := (C.den_ins_iff hG hS a).2 h
    exact Side.noConfusion (((C.den_side hG ha hd).1 (hS s hs)).symm.trans ((C.faceLeaf_out_iff G a).1 hf).2)
  exact (C.ans_inside_iff hG hS hT ℓ).trans (route_iff_shortest _ (fun _ _ _ h => h.2.2.1)
    (fun a h _ _ r => off hS a h r.1) (fun a h _ _ r => off hT a h r.2.1) ℓ)

end Cascade.Form.OpenGlue.ShortestExcursions
