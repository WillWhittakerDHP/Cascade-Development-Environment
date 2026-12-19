import COMMISSIONS.«LIB-P01».bridge.CascadeBridge.FiniteDepthObstruction

/-! CE-05 critic-1: audit of BRG-0002 (claim revision c-2f2affebd8de) against b731277. -/

namespace CascadeBridge.Critic1CE05

open CascadeCompanion.Refinement
open Cascade.Agreement
open CascadeBridge.FiniteDepthObstruction

variable {M L : Type}

/-- Headline as a single proposition: Counter.CT is not image-finite, and for every
`ι α : Type`, no omega-coarse (hence no finite-depth) language has (P) at `p = ⊤`. -/
theorem headline :
    ¬ ImageFinite Counter.CT ∧
    (∀ (ι α : Type) (obs : ι → Counter.St → α),
      OmegaCoarse Counter.CT ⊤ obs → ¬ AgreeIsBisimilarity Counter.CT ⊤ obs) ∧
    (∀ (ι α : Type) (obs : ι → Counter.St → α),
      FiniteDepth Counter.CT ⊤ obs → ¬ AgreeIsBisimilarity Counter.CT ⊤ obs) :=
  ⟨Counter.not_imageFinite, fun _ _ obs h => no_omegaCoarse_language obs h,
    fun _ _ obs h => no_finiteDepth_language obs h⟩

/-- "Infinitely branching" read literally: the state `s` has infinitely many successors. -/
theorem counter_infinitely_branching :
    ¬ Set.Finite {x' | Counter.CT.step () Counter.St.s x'} := by
  intro h
  have hinj : Function.Injective Counter.St.node := fun a b h => by cases h; rfl
  apply Set.infinite_range_of_injective hinj
  apply h.subset
  rintro _ ⟨n, rfl⟩
  exact Counter.Step.s_node n

/-- "The depth language being a witness whenever one exists", in full: it is finite-depth, and it
has (P) whenever any finite-depth language does (the omega-coarse case is `depthLanguage_witness`). -/
theorem depth_witness_full (T : LTS M L) (p : Setoid M) :
    FiniteDepth T p (depthLanguage T p) ∧
    ((∃ (ι α : Type) (obs : ι → M → α), FiniteDepth T p obs ∧ AgreeIsBisimilarity T p obs) →
      AgreeIsBisimilarity T p (depthLanguage T p)) :=
  ⟨depthLanguage_finiteDepth T p, fun ⟨ι, α, obs, h, hP⟩ =>
    depthLanguage_witness T p ⟨ι, α, obs, finiteDepth_omegaCoarse T p obs h, hP⟩⟩

/-- "A particular language in S may fail P on a system with no such pair": the complete graph with
`p = ⊥` has no bad pair, yet the constant (finite-depth) language fails (P). -/
theorem particular_may_fail :
    (∀ m m', omegaApprox completeGraph ⊥ m m' → Bisimilar completeGraph ⊥ m m') ∧
    FiniteDepth completeGraph ⊥ (fun (_ : Unit) (_ : ℕ) => ()) ∧
    ¬ AgreeIsBisimilarity completeGraph ⊥ (fun (_ : Unit) (_ : ℕ) => ()) := by
  refine ⟨fun m m' h => ?_, fun _ => ⟨0, fun _ _ _ => rfl⟩, fun hP => ?_⟩
  · have h0 : (⊥ : Setoid ℕ) m m' := (omegaApprox_iff _ _ _ _).1 h 0
    exact ⟨fun x y => (⊥ : Setoid ℕ) x y,
      ⟨fun _ _ _ _ => ⟨fun x' _ => ⟨x', trivial, (⊥ : Setoid ℕ).refl' x'⟩,
        fun y' _ => ⟨y', trivial, (⊥ : Setoid ℕ).refl' y'⟩⟩, fun _ _ h => h⟩, h0⟩
  · obtain ⟨R, ⟨_, hp⟩, hR⟩ := (hP 0 1).1 (fun _ => rfl)
    have h01 : (⊥ : Setoid ℕ) 0 1 := hp _ _ hR
    rw [Setoid.bot_def] at h01
    exact absurd h01 (by decide)

/-- The complete-graph sentence does not depend on `p = ⊤`: for every initial partition the depth
language has (P) on the complete graph. -/
theorem completeGraph_every_p (p : Setoid ℕ) :
    AgreeIsBisimilarity completeGraph p (depthLanguage completeGraph p) :=
  depth_P_of_no_pair completeGraph p fun _ _ h =>
    ⟨fun x y => p x y, ⟨fun _ _ _ _ => ⟨fun x' _ => ⟨x', trivial, p.refl' x'⟩,
      fun y' _ => ⟨y', trivial, p.refl' y'⟩⟩, fun _ _ h => h⟩,
      (omegaApprox_iff _ _ _ _).1 h 0⟩

/-- The complete graph's definition: every state steps to every state, itself included. -/
theorem completeGraph_def (a : Unit) (m m' : ℕ) : completeGraph.step a m m' := trivial

/-- Strict inclusion on Counter.CT, packaged. -/
theorem strict_inclusion :
    (∀ (ι α : Type) (obs : ι → Counter.St → α),
      FiniteDepth Counter.CT ⊤ obs → OmegaCoarse Counter.CT ⊤ obs) ∧
    ∃ (ι α : Type) (obs : ι → Counter.St → α),
      OmegaCoarse Counter.CT ⊤ obs ∧ ¬ FiniteDepth Counter.CT ⊤ obs :=
  ⟨fun _ _ obs h => finiteDepth_omegaCoarse _ _ obs h,
    ⟨Unit, Prop, CounterStrict.isInfQuestion, finiteDepth_strict_on_counter⟩⟩

end CascadeBridge.Critic1CE05
