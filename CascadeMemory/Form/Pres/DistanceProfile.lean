import CascadeMemory.Abstraction.Bridges.UnmediatedSteps
import Cascade.Observation
import Form.Distance
import Organization.Redescription.Joint
import Mathlib.Topology.MetricSpace.Basic

/-!
# What the distance profile of a completion does not give

The profile (`Form.Pres.dist`) counts connections along walks between leaves of referents. It need not be
symmetric, zero or even defined from a referent to itself, or satisfy the triangle inequality: a walk that enters a
referent at one leaf cannot continue from another (`dist_not_metric`). It fixes neither which connections are direct
(`direct_not_determined`, on two completions that agree on every route question) nor how far apart in space two
leaves lie, when positions are supplied beside the completion (`physical_distance_not_determined`). Over declared
points no single route question, and no negation of one, expresses directness (`direct_not_ans`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres

open _root_.Form _root_.Form.Pres
open Abstraction.Bridges (RouteVia)

/-- A connection runs from a leaf of `x` to a leaf of `y`, and no walk between such leaves that stays outside `x` and
`y` in between passes a leaf of a third declared referent. Undeclared leaves do not mediate. -/
def Direct (P : Pres) (G : Comp) (x y : ℕ) : Prop :=
  (∃ e ∈ G.E, P.den G x e.1 ∧ P.den G y e.2) ∧
    ¬ ∃ a b c, P.den G x a ∧ P.den G y c ∧ (∃ z ∈ P.refs, P.den G z b) ∧ ¬ P.den G x b ∧ ¬ P.den G y b ∧
      RouteVia (fun a b => (a, b) ∈ G.E) {l | ¬ P.den G x l ∧ ¬ P.den G y l} a b ∧
      RouteVia (fun a b => (a, b) ∈ G.E) {l | ¬ P.den G x l ∧ ¬ P.den G y l} b c

namespace Examples.OpenMiddle

/-- Points `1` and `3` and an open holder `2`. -/
def P : Pres := ⟨[1, 2, 3], [], [2], [], [], [], [], []⟩

/-- Leaves `7` and `8` belong to `2`. -/
def G (E : List Edge) : Comp :=
  ⟨[1, 3, 7, 8], fun a => if a = 1 ∨ a = 3 then some a else if a = 7 ∨ a = 8 then some 2 else none, E⟩

theorem dist_not_metric : P.Completes (G [(1, 7), (8, 3)]) ∧
    P.dist (G [(1, 7), (8, 3)]) 1 2 = some 1 ∧ P.dist (G [(1, 7), (8, 3)]) 2 3 = some 1 ∧
    P.dist (G [(1, 7), (8, 3)]) 1 3 = none ∧ P.dist (G [(1, 7), (8, 3)]) 2 1 = none ∧
    P.dist (G [(1, 7), (8, 3)]) 1 1 = none := by
  have h : P.Completes (G [(1, 7), (8, 3)]) := (P.completesB_iff _).1 (by decide)
  simp only [← distB_eq h]
  exact ⟨h, by decide⟩

theorem direct_not_determined :
    P.Completes (G [(1, 7), (7, 3), (1, 3)]) ∧ P.Completes (G [(1, 7), (8, 3), (1, 3)]) ∧
    Agreement.Agree (routeObs P) (G [(1, 7), (7, 3), (1, 3)]) (G [(1, 7), (8, 3), (1, 3)]) ∧
      ¬ Direct P (G [(1, 7), (7, 3), (1, 3)]) 1 3 ∧ Direct P (G [(1, 7), (8, 3), (1, 3)]) 1 3 := by
  refine ⟨(P.completesB_iff _).1 (by decide), (P.completesB_iff _).1 (by decide),
    ((routeAgree?_eq_some (b := true)).1 (by decide)).2.2.2.1 rfl, fun h => h.2 ?_, ?_, ?_⟩
  · simp only [← denB_iff]
    exact ⟨1, 7, 3, by decide, by decide, by decide, by decide, by decide,
      .inr ⟨1, .refl, by decide⟩, .inr ⟨7, .refl, by decide⟩⟩
  · simp only [← denB_iff]; decide
  · rintro ⟨a, b, c, ha, hc, ⟨z, -, o, ho, -⟩, hx, hy, h₁, h₂⟩
    rw [← denB_iff] at ha hc hx hy
    have hb : b = 1 ∨ b = 3 ∨ b = 7 ∨ b = 8 := by
      by_contra h
      simp only [G] at ho
      simp_all
    rcases hb with rfl | rfl | rfl | rfl
    · exact hx (by decide)
    · exact hy (by decide)
    · rcases h₂ with rfl | ⟨l, h, h'⟩
      · exact absurd hc (by decide)
      · rcases h.cases_head with rfl | ⟨_, h, -⟩
        · simp [G] at h'
        · simp [G, Abstraction.Bridges.StepIn] at h
    · rcases h₁ with rfl | ⟨l, -, h⟩
      · exact absurd ha (by decide)
      · simp [G] at h

end Examples.OpenMiddle

namespace Examples.ThreePoints

open Organization.Redescription.Joint.Atomic (Pf)

/-- The leaves are the three points of `Pf`, which declares nothing else. -/
def G (E : List Edge) : Comp := ⟨[1, 2, 3], fun a => if a ∈ [1, 2, 3] then some a else none, E⟩

theorem direct_not_ans (S T : List ℕ) (l : ℕ) :
    (¬ ∀ G, Pf.Completes G → (Pf.Ans G S T l ↔ Direct Pf G 1 3)) ∧
      ¬ ∀ G, Pf.Completes G → (¬ Pf.Ans G S T l ↔ Direct Pf G 1 3) := by
  have c₀ : Pf.Completes (G []) := (Pf.completesB_iff _).1 (by decide)
  have c₁ : Pf.Completes (G [(1, 3)]) := (Pf.completesB_iff _).1 (by decide)
  have c₂ : Pf.Completes (G [(1, 3), (1, 2), (2, 3)]) := (Pf.completesB_iff _).1 (by decide)
  have mono {E E' : List Edge} (h : E ⊆ E') : Pf.Ans (G E) S T l → Pf.Ans (G E') S T l :=
    RouteP.map id (fun _ he => h he) (fun _ h => h) (fun _ h => h)
  have d₀ : ¬ Direct Pf (G []) 1 3 := fun ⟨⟨_, h, _⟩, _⟩ => List.not_mem_nil h
  have d₁ : Direct Pf (G [(1, 3)]) 1 3 := by
    refine ⟨by simp only [← denB_iff]; decide, ?_⟩
    rintro ⟨a, b, c, ha, -, -, hx, hy, h₁, -⟩
    rcases h₁ with rfl | ⟨l, -, h⟩
    · exact hx ha
    · obtain ⟨-, rfl⟩ : l = 1 ∧ b = 3 := by simpa [G] using h
      exact hy ((denB_iff Pf).1 (by decide))
  have d₂ : ¬ Direct Pf (G [(1, 3), (1, 2), (2, 3)]) 1 3 := by
    refine fun h => h.2 ?_
    simp only [← denB_iff]
    exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide,
      .inr ⟨1, .refl, by decide⟩, .inr ⟨2, .refl, by decide⟩⟩
  exact ⟨fun h => d₂ ((h _ c₂).1 (mono (by simp) ((h _ c₁).2 d₁))),
    fun h => (h _ c₁).2 d₁ (mono (by simp) (not_not.1 (mt (h _ c₀).1 d₀)))⟩

end Examples.ThreePoints

theorem physical_distance_not_determined (P : Pres) (G : Comp) {a b : ℕ} (hab : a ≠ b) :
    ¬ Observation.Resolves {s : Comp × (ℕ → ℝ) | s.1 = G} (fun s => P.dist s.1) (fun s => dist (s.2 a) (s.2 b)) := by
  intro h
  have := h (G, 0) rfl (G, Pi.single a 1) rfl rfl
  simp [hab.symm] at this

end Cascade.Form.Pres
