import Cascade.Agreement
import CascadeCompanion.Refinement

/-!
# CascadeBridge.FiniteDepthObstruction — what finite-depth questions cannot reach (LIB-P01)

Meets canonical Cascade (the release pinned in `bridge/lakefile.toml`; `Cascade.Agreement`,
Book I §6.2) and the companion
`CascadeCompanion.Refinement`.

**Kind: obstruction**, with its class and property stated explicitly.

* **(S)** — translations of a labelled transition system with initial partition `p` into a Book I
  question language: families `obs : ι → M → α` (any `ι α : Type`) whose agreement **contains the
  ω-intersection of the splitting iterates** (`OmegaCoarse`): languages that cannot separate what
  every finite stage of refinement leaves together.  Its motivating subclass is `FiniteDepth`: every
  observation is constant on the blocks of some finite stage `approx T p k` — the languages the
  splitting procedure produces stage by stage, and their unions (`finiteDepth_omegaCoarse`).
* **(P)** — agreement on the language coincides with bisimilarity relative to `p`.

`no_omegaCoarse_language` proves that **no** language in (S) has (P) for the counterexample system
`Counter.CT` (not image-finite).  The obstruction is sharp in two directions:

* `depthLanguage` is in (S), and for **image-finite** systems it has (P) (`depth_agree_iff_bisimilar`).
* (P) alone is always attainable by a language outside (S): one observation returning a state's
  bisimilarity class (`bisimilar_is_agreement`).  So the obstruction is not that Book I's agreement
  cannot express bisimilarity — every equivalence is agreement on some language — but that on
  **some** infinitely branching systems (`Counter.CT`) bisimilarity cannot be **generated** by
  finitely deep questions.  Infinite branching alone is not enough: what defeats every language in
  (S) is a pair of states that every finite stage keeps together but that are not bisimilar.
-/

namespace CascadeBridge.FiniteDepthObstruction

open CascadeCompanion.Refinement
open Cascade.Agreement

variable {M L : Type}

/-- **(S)**: every observation is invariant under some finite stage of the splitting iteration. -/
def FiniteDepth (T : LTS M L) (p : Setoid M) {ι α : Type} (obs : ι → M → α) : Prop :=
  ∀ i, ∃ k, ∀ m m', approx T p k m m' → obs i m = obs i m'

/-- **(S)**: agreement contains the ω-intersection of the iterates. -/
def OmegaCoarse (T : LTS M L) (p : Setoid M) {ι α : Type} (obs : ι → M → α) : Prop :=
  ∀ m m', omegaApprox T p m m' → Agree obs m m'

/-- Finite-depth languages are ω-coarse. -/
theorem finiteDepth_omegaCoarse (T : LTS M L) (p : Setoid M) {ι α : Type} (obs : ι → M → α)
    (h : FiniteDepth T p obs) : OmegaCoarse T p obs := by
  intro m m' hm i
  obtain ⟨k, hk⟩ := h i
  exact hk m m' ((omegaApprox_iff T p m m').1 hm k)

/-- **(P)**: agreement on the language is bisimilarity relative to `p`. -/
def AgreeIsBisimilarity (T : LTS M L) (p : Setoid M) {ι α : Type} (obs : ι → M → α) : Prop :=
  ∀ m m', Agree obs m m' ↔ Bisimilar T p m m'

/-- **The obstruction**: on the counterexample system, no ω-coarse question language has agreement
equal to bisimilarity.  (Strengthened from the finite-depth class at the suggestion of the
independent critic `LIB-P01 critic-1`.) -/
theorem no_omegaCoarse_language {ι α : Type} (obs : ι → Counter.St → α)
    (hS : OmegaCoarse Counter.CT ⊤ obs) : ¬ AgreeIsBisimilarity Counter.CT ⊤ obs := by
  intro hP
  apply Counter.s_t_not_bisimilar
  rw [← hP]
  exact hS _ _ ((omegaApprox_iff _ _ _ _).2 Counter.s_t_every_stage)

/-- In particular no finite-depth question language has agreement equal to bisimilarity. -/
theorem no_finiteDepth_language {ι α : Type} (obs : ι → Counter.St → α)
    (hS : FiniteDepth Counter.CT ⊤ obs) : ¬ AgreeIsBisimilarity Counter.CT ⊤ obs :=
  no_omegaCoarse_language obs (finiteDepth_omegaCoarse _ _ obs hS)

/-- The depth-`k` observation: a state's block at stage `k`. -/
def depthLanguage (T : LTS M L) (p : Setoid M) : ℕ → M → Set M :=
  fun k m => {m' | approx T p k m m'}

theorem depthLanguage_finiteDepth (T : LTS M L) (p : Setoid M) :
    FiniteDepth T p (depthLanguage T p) := by
  intro k
  refine ⟨k, fun m m' h => ?_⟩
  ext z
  exact ⟨fun hz => (approx T p k).trans' ((approx T p k).symm' h) hz,
    fun hz => (approx T p k).trans' h hz⟩

theorem agree_depth_iff (T : LTS M L) (p : Setoid M) (m m' : M) :
    Agree (depthLanguage T p) m m' ↔ ∀ k, approx T p k m m' := by
  constructor
  · intro h k
    have : m' ∈ depthLanguage T p k m := by rw [h k]; exact (approx T p k).refl' m'
    exact this
  · intro h k
    ext z
    exact ⟨fun hz => (approx T p k).trans' ((approx T p k).symm' (h k)) hz,
      fun hz => (approx T p k).trans' (h k) hz⟩

/-- **Sharpness (image-finite)**: the depth language is in (S) and has (P). -/
theorem depth_agree_iff_bisimilar (T : LTS M L) (hT : ImageFinite T) (p : Setoid M) :
    AgreeIsBisimilarity T p (depthLanguage T p) := by
  intro m m'
  rw [agree_depth_iff, bisimilar_iff_csr, ← omegaApprox_eq_csr T hT, omegaApprox_iff]

/-- **(P) without (S)**: bisimilarity is always agreement on a one-question language. -/
theorem bisimilar_is_agreement (T : LTS M L) (p : Setoid M) :
    AgreeIsBisimilarity T p (fun (_ : Unit) (m : M) => {m' | Bisimilar T p m m'}) := by
  intro m m'
  simp only [bisimilar_iff_csr]
  constructor
  · intro h
    have h1 : {m'' | coarsestStableRefinement T p m m''} =
        {m'' | coarsestStableRefinement T p m' m''} := h ()
    have : m' ∈ {m'' | coarsestStableRefinement T p m m''} := by
      rw [h1]; exact (coarsestStableRefinement T p).refl' m'
    exact this
  · intro h _
    ext z
    exact ⟨fun hz => (coarsestStableRefinement T p).trans'
        ((coarsestStableRefinement T p).symm' h) hz,
      fun hz => (coarsestStableRefinement T p).trans' h hz⟩

end CascadeBridge.FiniteDepthObstruction
