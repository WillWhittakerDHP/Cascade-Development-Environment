import Cascade.Agreement
import COMMISSIONS.«LIB-P01».CascadeCompanion.Refinement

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

**Exactness** (CE-03 critic-4, moved here by CE-04).  `exists_omegaCoarse_P_iff_no_pair`: for every
system `T` and partition `p`, some language in (S) has (P) **iff** every pair kept together by all
finite stages is bisimilar; the same holds for the finite-depth subclass
(`exists_finiteDepth_P_iff_no_pair`), and `depthLanguage` is a witness whenever one exists
(`depthLanguage_witness`).  `completeGraph_witness`: the complete graph on `ℕ` with loops is not
image-finite, yet a finite-depth language on it has (P).
`finiteDepth_strict_on_counter`: on `Counter.CT` the class `FiniteDepth` is strictly smaller than
`OmegaCoarse` (the one-question language "is this state `inf`?").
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

/-! ### Exactness: when a language in (S) can have (P) -/

/-- Bisimilarity is always below the ω-intersection. -/
theorem bisimilar_omegaApprox (T : LTS M L) (p : Setoid M) {m m' : M} (h : Bisimilar T p m m') :
    omegaApprox T p m m' :=
  csr_le_omegaApprox T p ((bisimilar_iff_csr T p m m').1 h)

/-- The depth language has (P) as soon as no pair is kept together by every finite stage without
being bisimilar. -/
theorem depth_P_of_no_pair (T : LTS M L) (p : Setoid M)
    (h : ∀ m m', omegaApprox T p m m' → Bisimilar T p m m') :
    AgreeIsBisimilarity T p (depthLanguage T p) := by
  intro m m'
  rw [agree_depth_iff, ← omegaApprox_iff]
  exact ⟨h m m', bisimilar_omegaApprox T p⟩

/-- **Exact characterization**: a language in (S) with (P) exists iff no pair is kept together by
every finite stage without being bisimilar. -/
theorem exists_omegaCoarse_P_iff_no_pair (T : LTS M L) (p : Setoid M) :
    (∃ (ι α : Type) (obs : ι → M → α), OmegaCoarse T p obs ∧ AgreeIsBisimilarity T p obs) ↔
      ∀ m m', omegaApprox T p m m' → Bisimilar T p m m' := by
  constructor
  · rintro ⟨ι, α, obs, hS, hP⟩ m m' h
    exact (hP m m').1 (hS m m' h)
  · intro h
    exact ⟨ℕ, Set M, depthLanguage T p,
      finiteDepth_omegaCoarse T p _ (depthLanguage_finiteDepth T p), depth_P_of_no_pair T p h⟩

/-- **The depth language is a witness whenever one exists**: if some language in (S) has (P), the
depth language (which is finite-depth) has (P). -/
theorem depthLanguage_witness (T : LTS M L) (p : Setoid M)
    (h : ∃ (ι α : Type) (obs : ι → M → α), OmegaCoarse T p obs ∧ AgreeIsBisimilarity T p obs) :
    AgreeIsBisimilarity T p (depthLanguage T p) :=
  depth_P_of_no_pair T p ((exists_omegaCoarse_P_iff_no_pair T p).1 h)

/-- The same characterization for the finite-depth subclass: it attains (P) exactly when (S) does. -/
theorem exists_finiteDepth_P_iff_no_pair (T : LTS M L) (p : Setoid M) :
    (∃ (ι α : Type) (obs : ι → M → α), FiniteDepth T p obs ∧ AgreeIsBisimilarity T p obs) ↔
      ∀ m m', omegaApprox T p m m' → Bisimilar T p m m' := by
  constructor
  · rintro ⟨ι, α, obs, hS, hP⟩
    exact (exists_omegaCoarse_P_iff_no_pair T p).1
      ⟨ι, α, obs, finiteDepth_omegaCoarse T p obs hS, hP⟩
  · intro h
    exact ⟨ℕ, Set M, depthLanguage T p, depthLanguage_finiteDepth T p, depth_P_of_no_pair T p h⟩

/-- `Counter.CT` has such a pair (consistency with `no_omegaCoarse_language`). -/
theorem counter_has_pair :
    ¬ ∀ m m', omegaApprox Counter.CT ⊤ m m' → Bisimilar Counter.CT ⊤ m m' :=
  fun h => Counter.s_t_not_bisimilar
    (h _ _ ((omegaApprox_iff _ _ _ _).2 Counter.s_t_every_stage))

/-- The complete graph on `ℕ` with loops and one label: every state steps to every state, itself
included. -/
def completeGraph : LTS ℕ Unit := ⟨fun _ _ _ => True⟩

theorem completeGraph_not_imageFinite : ¬ ImageFinite completeGraph := by
  intro h
  exact Set.infinite_univ (h () 0)

theorem completeGraph_bisimilar (m m' : ℕ) : Bisimilar completeGraph ⊤ m m' :=
  ⟨fun _ _ => True, ⟨fun _ _ _ _ => ⟨fun x' _ => ⟨x', trivial, trivial⟩,
    fun y' _ => ⟨y', trivial, trivial⟩⟩, fun _ _ _ => trivial⟩, trivial⟩

/-- **Infinite branching is not enough**: an infinitely branching system on which a finite-depth
(hence ω-coarse) language has agreement equal to bisimilarity. -/
theorem completeGraph_witness :
    ¬ ImageFinite completeGraph ∧ FiniteDepth completeGraph ⊤ (depthLanguage completeGraph ⊤) ∧
      AgreeIsBisimilarity completeGraph ⊤ (depthLanguage completeGraph ⊤) :=
  ⟨completeGraph_not_imageFinite, depthLanguage_finiteDepth completeGraph ⊤,
    depth_P_of_no_pair completeGraph ⊤ fun m m' _ => completeGraph_bisimilar m m'⟩

/-! ### Strictness of `FiniteDepth` inside `OmegaCoarse` on `Counter.CT` -/

namespace CounterStrict

open Counter

/-- `node n` is separated from `inf` at stage `n + 1`. -/
theorem node_sep : ∀ n, ¬ approx CT ⊤ (n + 1) (St.node n) St.inf
  | 0 => by
    intro h
    rw [approx_succ, split_apply] at h
    obtain ⟨x', hx, _⟩ := (h.2 ()).2 St.inf Step.inf_inf
    cases hx
  | n + 1 => by
    intro h
    rw [approx_succ, split_apply] at h
    obtain ⟨x', hx, hr⟩ := (h.2 ()).2 St.inf Step.inf_inf
    cases hx
    exact node_sep n hr

theorem s_sep : ¬ approx CT ⊤ 2 St.s St.inf := by
  intro h
  rw [approx_succ, split_apply] at h
  obtain ⟨y', hy, hr⟩ := (h.2 ()).1 (St.node 0) (Step.s_node 0)
  cases hy
  exact node_sep 0 hr

theorem t_sep : ¬ approx CT ⊤ 2 St.t St.inf := by
  intro h
  rw [approx_succ, split_apply] at h
  obtain ⟨y', hy, hr⟩ := (h.2 ()).1 (St.node 0) (Step.t_node 0)
  cases hy
  exact node_sep 0 hr

/-- Every state other than `inf` is separated from `inf` at some finite stage. -/
theorem sep_inf : ∀ x, x ≠ St.inf → ∃ k, ¬ approx CT ⊤ k x St.inf
  | .s, _ => ⟨2, s_sep⟩
  | .t, _ => ⟨2, t_sep⟩
  | .inf, h => absurd rfl h
  | .node n, _ => ⟨n + 1, node_sep n⟩

/-- The one question "is this state `inf`?". -/
def isInfQuestion : Unit → St → Prop := fun _ x => x = St.inf

theorem omega_eq_inf {m m' : St} (h : omegaApprox CT ⊤ m m') (hm : m = St.inf) : m' = St.inf := by
  by_contra hne
  obtain ⟨k, hk⟩ := sep_inf m' hne
  subst hm
  exact hk ((approx CT ⊤ k).symm' ((omegaApprox_iff CT ⊤ _ _).1 h k))

end CounterStrict

section
open Counter CounterStrict

/-- **Strictness on `Counter.CT`**: an ω-coarse language that is not finite-depth. -/
theorem finiteDepth_strict_on_counter :
    OmegaCoarse Counter.CT ⊤ CounterStrict.isInfQuestion ∧
      ¬ FiniteDepth Counter.CT ⊤ CounterStrict.isInfQuestion := by
  refine ⟨fun m m' h _ => propext ⟨fun hm => omega_eq_inf h hm,
    fun hm' => omega_eq_inf ((omegaApprox CT ⊤).symm' h) hm'⟩, ?_⟩
  intro h
  obtain ⟨k, hk⟩ := h ()
  have hk' := hk _ _ (node_inf k k le_rfl)
  have e : St.node k = St.inf := by
    change (St.node k = St.inf) = (St.inf = St.inf) at hk'
    rw [hk']
  cases e

end

end CascadeBridge.FiniteDepthObstruction
