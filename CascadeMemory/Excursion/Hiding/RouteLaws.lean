import CascadeMemory.Excursion.Hiding.ChangingParts
import CascadeMemory.Excursion.Hiding.CorrelatedFamilies
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Route questions under a law of configurations

For a law on the configurations of several separated parts, the image law on their joint port records gives the joint
law of the answers to all exact walk questions between exterior vertices (`map_whole_eq`).  The laws of the parts one at
a time do not determine it (`part_laws_not_enough`).

For a part that a traversal changes, under a law of the part and its starting condition together, the image law on the
set of traversal sequences the part can perform gives the joint law of which routes exist (`map_route_eq`).  The
configuration is drawn once, before the route.
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.RouteLaws

open Cascade.Excursion Passage CorrelatedFamilies ChangingParts

theorem map_eq_of_support {Cfg R A : Type*} (μ : PMF Cfg) {f : Cfg → A} {r : Cfg → R} {h : R → A}
    (e : ∀ g ∈ μ.support, f g = h (r g)) : μ.map f = (μ.map r).map h := by
  classical
  rw [PMF.map_comp]
  ext A
  simp only [PMF.map_apply]
  refine tsum_congr fun g => ?_
  by_cases hg : g ∈ μ.support
  · rw [e g hg]; rfl
  · simp [(PMF.apply_eq_zero_iff μ g).2 hg]

theorem map_whole_eq {V ι Cfg : Type} {C : WRel V} {In Face : ι → V → Prop} {P : Cfg → ι → WRel V} (μ : PMF Cfg)
    (hP : ∀ g ∈ μ.support, ∀ i, PartOf (P g i) (In i) (Face i)) (hC : ∀ i, CtxOf C (In i))
    (hsep : ∀ i j, i ≠ j → ∀ x, In i x ∨ Face i x → ¬ In j x) :
    μ.map (fun g k (a c : {x // ∀ i, ¬ In i x}) => WSteps (whole C (P g)) k a c) =
      (μ.map fun g i => Trav (P g i) (Face i)).map
        fun t k (a c : {x // ∀ i, ¬ In i x}) => WSteps (whole C t) k a c :=
  map_eq_of_support μ fun g hg => by
    funext k a c
    exact propext (plug_family (hP g hg) hC hsep a.2 c.2)

theorem part_laws_not_enough : ∃ (μ : PMF Bool) (P P' : Bool → Bool → WRel (Fin 3)),
    (∀ i, μ.map (P · i) = μ.map (P' · i)) ∧
      μ.map (fun g => WSteps (whole (fun _ _ _ => False) (P g))) ≠
        μ.map fun g => WSteps (whole (fun _ _ _ => False) (P' g)) := by
  -- the links `0 → 1` and `1 → 2`, present together or one at a time
  let L (b i : Bool) : WRel (Fin 3) := fun j x y => b = true ∧ j = 1 ∧ x = (if i then 1 else 0) ∧ y = if i then 2 else 1
  let μ := PMF.ofFintype (fun _ : Bool => (2⁻¹ : ENNReal)) 
    (by simp [ENNReal.mul_inv_cancel])
  have hμ : μ.map not = μ := by
    ext b
    rw [PMF.map_apply, tsum_eq_single (!b) (by intro c hc; cases b <;> cases c <;> simp_all)]
    simp [μ]
  refine ⟨μ, fun g i => L g i, fun g i => L (g ^^ i) i, fun i => ?_, fun h => ?_⟩
  · cases i
    · simp
    · conv_lhs => rw [← hμ, PMF.map_comp]
      simp [Function.comp_def]
  have hsup := congrArg PMF.support h
  rw [PMF.support_map, PMF.support_map] at hsup
  obtain ⟨g, -, hg⟩ := hsup.subset ⟨true, by simp [μ], rfl⟩
  have h1 : WSteps (whole (fun _ _ _ => False) fun i => L true i) 2 0 2 :=
    .cons (j := 1) (k := 1) (m := 1) (.inr ⟨false, rfl, rfl, rfl, rfl⟩)
      (.cons (j := 1) (k := 0) (.inr ⟨true, rfl, rfl, rfl, rfl⟩) (.nil 2))
  have h2 : WSteps (whole (fun _ _ _ => False) fun i => L (g ^^ i) i) 2 0 2 := by
    have := congrFun₃ hg 2 0 2
    exact this.mpr h1
  have inv : ∀ {k : ℕ} {a c : Fin 3}, WSteps (whole (fun _ _ _ => False) fun i => L (g ^^ i) i) k a c →
      a.val ≤ (if g then 1 else 0) → c.val ≤ if g then 1 else 0 := by
    intro k a c w
    induction w with
    | nil => exact id
    | cons e _ ih =>
      refine fun ha => ih ?_
      obtain ⟨i, hi, -, rfl, rfl⟩ := e.resolve_left id
      cases g <;> cases i <;> simp_all
  have := inv h2 (by simp)
  cases g <;> simp at this

theorem map_route_eq {V S Cfg : Type} {C : WRel V} {In Face : V → Prop} {P : Cfg → WRel (V × S)} (s : Cfg → S)
    (μ : PMF Cfg) (hP : ∀ g ∈ μ.support, PartOf (P g) (In ·.1) (Face ·.1)) (hC : CtxOf C In) :
    μ.map (fun g k (a c : {x // ¬ In x}) => ∃ t, WSteps (union (still C) (P g)) k (a.1, s g) (c.1, t)) =
      (μ.map fun g => {l | Performs (Trav (P g) (Face ·.1)) l (s g)}).map
        fun L k (a c : {x // ¬ In x}) => ∃ l ∈ L, Thread C l k a.1 c.1 :=
  map_eq_of_support μ fun g hg => by
    funext k a c
    exact propext (route_iff_performs (hP g hg) hC a.2 c.2 (s g))

end Cascade.Excursion.Hiding.RouteLaws
