import COMMISSIONS.«LIB-P01».bridge.CascadeBridge.FiniteDepthObstruction

/-! CE-04 critic-2: statement audit of BRG-0002 (claim revision c-4b1695413e42).
Restates each sentence of the statement in Lean and discharges it from the named declarations. -/

namespace CascadeBridge.Critic2CE04

open CascadeCompanion.Refinement Cascade.Agreement CascadeBridge.FiniteDepthObstruction

-- Headline, as one proposition: there is an LTS (Counter.CT, p = ⊤), not image-finite, on which
-- no ω-coarse (hence no finite-depth) language has P.
theorem headline :
    ¬ ImageFinite Counter.CT ∧
    (∀ (ι α : Type) (obs : ι → Counter.St → α),
        OmegaCoarse Counter.CT ⊤ obs → ¬ AgreeIsBisimilarity Counter.CT ⊤ obs) ∧
    (∀ (ι α : Type) (obs : ι → Counter.St → α),
        FiniteDepth Counter.CT ⊤ obs → ¬ AgreeIsBisimilarity Counter.CT ⊤ obs) :=
  ⟨Counter.not_imageFinite, fun _ _ obs h => no_omegaCoarse_language obs h,
    fun _ _ obs h => no_finiteDepth_language obs h⟩

-- "Agreement at least as coarse as the ω-intersection" is OmegaCoarse, read literally.
example {M L : Type} (T : LTS M L) (p : Setoid M) {ι α : Type} (obs : ι → M → α) :
    OmegaCoarse T p obs ↔ ∀ m m', (∀ n, approx T p n m m') → Agree obs m m' := by
  unfold OmegaCoarse
  exact forall₂_congr fun m m' => by rw [omegaApprox_iff]

-- "the depth language being a witness whenever one exists": exists-in-S ⇒ depthLanguage has P.
theorem depth_witness_whenever {M L : Type} (T : LTS M L) (p : Setoid M)
    (h : ∃ (ι α : Type) (obs : ι → M → α), OmegaCoarse T p obs ∧ AgreeIsBisimilarity T p obs) :
    FiniteDepth T p (depthLanguage T p) ∧ AgreeIsBisimilarity T p (depthLanguage T p) :=
  ⟨depthLanguage_finiteDepth T p,
    depth_P_of_no_pair T p ((exists_omegaCoarse_P_iff_no_pair T p).1 h)⟩

-- "a particular language in S may fail P on a system with no such pair": witness on the
-- complete graph with p = ⊥ (no bad pair), the constant language is FiniteDepth but not P.
theorem particular_may_fail :
    (∀ m m', omegaApprox completeGraph ⊥ m m' → Bisimilar completeGraph ⊥ m m') ∧
    FiniteDepth completeGraph ⊥ (fun (_ : Unit) (_ : ℕ) => (0 : ℕ)) ∧
    ¬ AgreeIsBisimilarity completeGraph ⊥ (fun (_ : Unit) (_ : ℕ) => (0 : ℕ)) := by
  refine ⟨fun m m' h => ?_, fun _ => ⟨0, fun _ _ _ => rfl⟩, fun hP => ?_⟩
  · have h0 : (⊥ : Setoid ℕ) m m' := (omegaApprox_iff completeGraph ⊥ m m').1 h 0
    have : m = m' := h0
    subst this
    exact ⟨fun a b => a = b, ⟨fun x y hxy _ => by
      subst hxy
      exact ⟨fun x' hx => ⟨x', hx, rfl⟩, fun y' hy => ⟨y', hy, rfl⟩⟩, fun x y h => h⟩, rfl⟩
  · obtain ⟨R, ⟨_, hp⟩, h01⟩ := (hP 0 1).1 (fun _ => rfl)
    have e : (0 : ℕ) = 1 := hp _ _ h01
    exact absurd e (by decide)

-- Strictness sentence, as a proposition about the classes on Counter.CT at p = ⊤.
theorem strict_inclusion :
    (∀ (ι α : Type) (obs : ι → Counter.St → α),
        FiniteDepth Counter.CT ⊤ obs → OmegaCoarse Counter.CT ⊤ obs) ∧
    ∃ (ι α : Type) (obs : ι → Counter.St → α),
        OmegaCoarse Counter.CT ⊤ obs ∧ ¬ FiniteDepth Counter.CT ⊤ obs :=
  ⟨fun _ _ obs h => finiteDepth_omegaCoarse _ _ obs h,
    ⟨Unit, Prop, CounterStrict.isInfQuestion, finiteDepth_strict_on_counter⟩⟩

end CascadeBridge.Critic2CE04
