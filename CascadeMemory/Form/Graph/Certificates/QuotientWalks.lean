import Cascade.Abstraction
import CascadeMemory.Form.Graph.Certificates.TranslatedObservation

/-!
# Walks in a quotient graph

A quotient keeps every walk with its length (`nreach_zoom`), so it can only add reachability verdicts, bounded ones
included.  Between original vertices it adds no bounded verdict exactly when it identifies nothing
(`zoom_reachLe_exact_iff`); for unbounded reachability the condition is that identified vertices reach each other
(`Cascade.Relational.zoom_exact_iff`).

In `Eroom` identifying `2` with `1` adds a route from `0` to `3` that adding the edge `2 → 1` does not
(`merge_adds_route_edge_does_not`).  In `EroomAir` the vertices `1` and `2` reach each other through `4` and are not
adjacent (`reach_through_air_not_contact`).  Forgetting the switch of `LimitSwitch` adds a route from `0` to `3`: each
of its steps is allowed by some reading of the switch, and no run of `LimitSwitch` from `(0, false)` reaches `3`
(`limitSwitch_forgotten`).
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.QuotientWalks

open Relation Cascade.Abstraction
open Cascade.Form.Graph.Certificates.TranslatedObservation (NReach ReachLe)
open Cascade.Form.Graph.DirectedReach (add)

variable {N M : Type} {E : N → N → Prop} {f : N → M}

theorem nreach_zoom : ∀ {n : ℕ} {x y : N}, NReach E n x y → NReach (zoomRel E f) n (f x) (f y)
  | 0, _, _, h => congrArg f h
  | _ + 1, _, _, ⟨z, hz, h⟩ => ⟨f z, ⟨_, z, rfl, rfl, hz⟩, nreach_zoom h⟩

theorem reachLe_zoom {n : ℕ} {x y : N} : ReachLe E x y n → ReachLe (zoomRel E f) (f x) (f y) n :=
  fun ⟨m, hm, h⟩ => ⟨m, hm, nreach_zoom h⟩

theorem nreach_of_zoom (hf : Function.Injective f) :
    ∀ {n : ℕ} {x y : N}, NReach (zoomRel E f) n (f x) (f y) → NReach E n x y
  | 0, _, _, h => hf h
  | _ + 1, _, _, ⟨_, ⟨a, b, ha, hb, hE⟩, h⟩ => by
    subst hb
    exact ⟨b, hf ha ▸ hE, nreach_of_zoom hf h⟩

theorem zoom_reachLe_exact_iff :
    (∀ x y n, ReachLe (zoomRel E f) (f x) (f y) n ↔ ReachLe E x y n) ↔ Function.Injective f := by
  refine ⟨fun h x y hxy => ?_, fun hf x y n => ⟨fun ⟨m, hm, h⟩ => ⟨m, hm, nreach_of_zoom hf h⟩, reachLe_zoom⟩⟩
  obtain ⟨m, hm, h⟩ := (h x y 0).1 ⟨0, le_rfl, hxy⟩
  obtain rfl := Nat.le_zero.1 hm
  exact h

theorem merge_adds_route_edge_does_not :
    ReflTransGen (zoomRel Eroom fRoom) (fRoom 0) (fRoom 3) ∧ ¬ ReflTransGen (add Eroom 2 1) 0 3 := by
  refine ⟨zoom_spurious_path.1, fun h => ?_⟩
  have inv : ∀ y, ReflTransGen (add Eroom 2 1) 0 y → y = 0 ∨ y = 1 := by
    intro y hy
    induction hy with
    | refl => exact .inl rfl
    | tail _ hst ih => unfold add Eroom at hst; omega
  exact absurd (inv 3 h) (by decide)

theorem reach_through_air_not_contact : ReflTransGen EroomAir 1 2 ∧ ¬ EroomAir 1 2 :=
  ⟨roomAir_fibres_connected 1 2 (by decide), by unfold EroomAir Eroom; decide⟩

/-- A driven position `0, …, 3` with a feedback limit switch. The switch reads whether the previous position was at
least `1`; a step keeps the position or, if the switch was off, advances it by one. -/
def LimitSwitch (s t : Fin 4 × Bool) : Prop :=
  t.2 = decide (1 ≤ s.1) ∧ (t.1 = s.1 ∨ s.2 = false ∧ t.1.val = s.1.val + 1)

theorem limitSwitch_forgotten : ReflTransGen (zoomRel LimitSwitch Prod.fst) 0 3 ∧
    ∀ s, ReflTransGen LimitSwitch (0, false) s → s.1 ≠ 3 := by
  constructor
  · exact ((ReflTransGen.single ⟨(0, false), (1, false), rfl, rfl, by simp [LimitSwitch]⟩).tail
      ⟨(1, false), (2, true), rfl, rfl, by simp [LimitSwitch]⟩).tail
        ⟨(2, false), (3, true), rfl, rfl, by simp [LimitSwitch]⟩
  · intro s h
    have inv : s.1 < 2 ∨ s.1 = 2 ∧ s.2 = true := by
      induction h with
      | refl => decide
      | @tail s t _ hst ih =>
        have : ∀ s t : Fin 4 × Bool, t.2 = decide (1 ≤ s.1) ∧ (t.1 = s.1 ∨ s.2 = false ∧ t.1.val = s.1.val + 1) →
            s.1 < 2 ∨ s.1 = 2 ∧ s.2 = true → t.1 < 2 ∨ t.1 = 2 ∧ t.2 = true := by decide
        exact this s t hst ih
    omega

end Cascade.Form.Graph.Certificates.QuotientWalks
