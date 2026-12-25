import Cascade.Agreement
import CascadeMemory.Dynamics.Bisimulation.CoarsestStableRefinement

/-!
# Question languages of finite depth, and bisimilarity as agreement

For a labelled transition system `T` with initial partition `p`, consider question languages `obs : ι → M → α` with
`ι α : Type`.

* **(S)** `OmegaCoarse`: agreement on `obs` contains the ω-intersection of the splitting iterates.  Its subclass
  `FiniteDepth`: every observation is constant on the blocks of some finite stage `approx T p k`
  (`finiteDepth_omegaCoarse`).
* **(P)** `AgreeIsBisimilarity`: agreement on `obs` coincides with bisimilarity relative to `p`.

Results:

* `depth_agree_iff_bisimilar`: for image-finite systems `depthLanguage`, which is in (S), has (P).
* `bisimilar_is_agreement`: for every system, the one observation returning a state's bisimilarity class has (P).
* `exists_omegaCoarse_P_iff_no_pair`: for every `T` and `p`, some language in (S) has (P) iff every pair kept together
  by all finite stages is bisimilar; the same holds for the finite-depth subclass
  (`exists_finiteDepth_P_iff_no_pair`), and `depthLanguage` is a witness whenever one exists
  (`depthLanguage_witness`).
* `counter_has_pair`: the system `Examples.Counter.CT`, which is not image-finite, has a pair kept together by all
  finite stages that is not bisimilar; so no language in (S) has (P) for it.
* `completeGraph_every_p`: the complete graph on `ℕ` with loops is not image-finite, yet `depthLanguage` has (P) on it
  for every initial partition.
* `universal_exactness_fails`: a language in (S) need not have (P) where some language in (S) has it.  On the complete
  graph with the discrete initial partition a language of one constant question is in (S) (`constLang_finiteDepth`) and
  lacks (P) (`constLang_not_P`).
* `finiteDepth_strict_on_counter`: on `Examples.Counter.CT` the class `FiniteDepth` is strictly smaller than
  `OmegaCoarse`.
-/

namespace Cascade.Dynamics.Bisimulation.FiniteDepth

open Bisimulation
open Cascade.Agreement

variable {M L : Type}

/-- The finite-depth subclass of **(S)**: every observation is invariant under some finite stage of the splitting
iteration. -/
def FiniteDepth (T : LTS M L) (p : Setoid M) {ι α : Type} (obs : ι → M → α) : Prop :=
  ∀ i, ∃ k, ∀ m m', approx T p k m m' → obs i m = obs i m'

/-- **(S)**: agreement contains the ω-intersection of the iterates. -/
def OmegaCoarse (T : LTS M L) (p : Setoid M) {ι α : Type} (obs : ι → M → α) : Prop :=
  ∀ m m', omegaApprox T p m m' → Agree obs m m'

theorem finiteDepth_omegaCoarse (T : LTS M L) (p : Setoid M) {ι α : Type} (obs : ι → M → α)
    (h : FiniteDepth T p obs) : OmegaCoarse T p obs := by
  intro m m' hm i
  obtain ⟨k, hk⟩ := h i
  exact hk m m' ((omegaApprox_iff T p m m').1 hm k)

/-- **(P)**: agreement on the language is bisimilarity relative to `p`. -/
def AgreeIsBisimilarity (T : LTS M L) (p : Setoid M) {ι α : Type} (obs : ι → M → α) : Prop :=
  ∀ m m', Agree obs m m' ↔ Bisimilar T p m m'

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

theorem bisimilar_omegaApprox (T : LTS M L) (p : Setoid M) {m m' : M} (h : Bisimilar T p m m') :
    omegaApprox T p m m' :=
  csr_le_omegaApprox T p ((bisimilar_iff_csr T p m m').1 h)

theorem depth_P_of_no_pair (T : LTS M L) (p : Setoid M)
    (h : ∀ m m', omegaApprox T p m m' → Bisimilar T p m m') :
    AgreeIsBisimilarity T p (depthLanguage T p) := by
  intro m m'
  rw [agree_depth_iff, ← omegaApprox_iff]
  exact ⟨h m m', bisimilar_omegaApprox T p⟩

theorem depth_agree_iff_bisimilar (T : LTS M L) (hT : ImageFinite T) (p : Setoid M) :
    AgreeIsBisimilarity T p (depthLanguage T p) :=
  depth_P_of_no_pair T p fun _ _ h => (bisimilar_iff_csr T p _ _).2 (omegaApprox_eq_csr T hT p ▸ h)

theorem exists_omegaCoarse_P_iff_no_pair (T : LTS M L) (p : Setoid M) :
    (∃ (ι α : Type) (obs : ι → M → α), OmegaCoarse T p obs ∧ AgreeIsBisimilarity T p obs) ↔
      ∀ m m', omegaApprox T p m m' → Bisimilar T p m m' := by
  constructor
  · rintro ⟨ι, α, obs, hS, hP⟩ m m' h
    exact (hP m m').1 (hS m m' h)
  · intro h
    exact ⟨ℕ, Set M, depthLanguage T p,
      finiteDepth_omegaCoarse T p _ (depthLanguage_finiteDepth T p), depth_P_of_no_pair T p h⟩

theorem depthLanguage_witness (T : LTS M L) (p : Setoid M)
    (h : ∃ (ι α : Type) (obs : ι → M → α), OmegaCoarse T p obs ∧ AgreeIsBisimilarity T p obs) :
    AgreeIsBisimilarity T p (depthLanguage T p) :=
  depth_P_of_no_pair T p ((exists_omegaCoarse_P_iff_no_pair T p).1 h)

theorem exists_finiteDepth_P_iff_no_pair (T : LTS M L) (p : Setoid M) :
    (∃ (ι α : Type) (obs : ι → M → α), FiniteDepth T p obs ∧ AgreeIsBisimilarity T p obs) ↔
      ∀ m m', omegaApprox T p m m' → Bisimilar T p m m' := by
  constructor
  · rintro ⟨ι, α, obs, hS, hP⟩
    exact (exists_omegaCoarse_P_iff_no_pair T p).1
      ⟨ι, α, obs, finiteDepth_omegaCoarse T p obs hS, hP⟩
  · intro h
    exact ⟨ℕ, Set M, depthLanguage T p, depthLanguage_finiteDepth T p, depth_P_of_no_pair T p h⟩

theorem counter_has_pair :
    ¬ ∀ m m', omegaApprox Examples.Counter.CT ⊤ m m' → Bisimilar Examples.Counter.CT ⊤ m m' :=
  fun h => Examples.Counter.s_t_not_bisimilar
    (h _ _ ((omegaApprox_iff _ _ _ _).2 Examples.Counter.s_t_every_stage))

/-- The complete graph on `ℕ` with loops and one label: every state steps to every state, itself
included. -/
def completeGraph : LTS ℕ Unit := ⟨fun _ _ _ => True⟩

theorem completeGraph_not_imageFinite : ¬ ImageFinite completeGraph := by
  intro h
  exact Set.infinite_univ (h () 0)

theorem completeGraph_bisimilar (p : Setoid ℕ) (m m' : ℕ) : Bisimilar completeGraph p m m' ↔ p m m' :=
  ⟨fun ⟨_, ⟨_, hp⟩, h⟩ => hp _ _ h, fun h => ⟨fun x y => p x y, ⟨fun _ _ _ _ =>
    ⟨fun x' _ => ⟨x', trivial, p.refl' x'⟩, fun y' _ => ⟨y', trivial, p.refl' y'⟩⟩, fun _ _ h => h⟩, h⟩⟩

theorem completeGraph_every_p (p : Setoid ℕ) : AgreeIsBisimilarity completeGraph p (depthLanguage completeGraph p) :=
  depth_P_of_no_pair completeGraph p fun _ _ h => (completeGraph_bisimilar p _ _).2 ((omegaApprox_iff _ _ _ _).1 h 0)

/-- One question with one answer. -/
def constLang : Unit → ℕ → Unit := fun _ _ => ()

theorem constLang_finiteDepth : FiniteDepth completeGraph ⊥ constLang :=
  fun _ => ⟨0, fun _ _ _ => rfl⟩

theorem constLang_not_P : ¬ AgreeIsBisimilarity completeGraph ⊥ constLang := fun hP =>
  have h : (0 : ℕ) = 1 := (completeGraph_bisimilar ⊥ 0 1).1 ((hP 0 1).1 fun _ => rfl)
  absurd h (by decide)

theorem universal_exactness_fails :
    ¬ ∀ (M L : Type) (T : LTS M L) (p : Setoid M) (ι α : Type) (obs : ι → M → α),
        OmegaCoarse T p obs →
          (AgreeIsBisimilarity T p obs ↔ ∀ m m', omegaApprox T p m m' → Bisimilar T p m m') :=
  fun h => constLang_not_P ((h ℕ Unit completeGraph ⊥ Unit Unit constLang
    (finiteDepth_omegaCoarse _ _ _ constLang_finiteDepth)).2
    ((exists_finiteDepth_P_iff_no_pair _ _).1 ⟨_, _, _, depthLanguage_finiteDepth _ _, completeGraph_every_p ⊥⟩))

/-! ### Strictness of `FiniteDepth` inside `OmegaCoarse` on `Examples.Counter.CT` -/

namespace Examples.StrictInclusion

open Examples.Counter

theorem node_sep : ∀ n, ¬ approx Examples.Counter.CT ⊤ (n + 1) (Examples.Counter.St.node n) Examples.Counter.St.inf
  | 0 => by
    intro h
    rw [approx_succ, split_apply] at h
    obtain ⟨x', hx, _⟩ := (h.2 ()).2 Examples.Counter.St.inf Examples.Counter.Step.inf_inf
    cases hx
  | n + 1 => by
    intro h
    rw [approx_succ, split_apply] at h
    obtain ⟨x', hx, hr⟩ := (h.2 ()).2 Examples.Counter.St.inf Examples.Counter.Step.inf_inf
    cases hx
    exact node_sep n hr

theorem s_sep : ¬ approx Examples.Counter.CT ⊤ 2 Examples.Counter.St.s Examples.Counter.St.inf := by
  intro h
  rw [approx_succ, split_apply] at h
  obtain ⟨y', hy, hr⟩ := (h.2 ()).1 (Examples.Counter.St.node 0) (Examples.Counter.Step.s_node 0)
  cases hy
  exact node_sep 0 hr

theorem t_sep : ¬ approx Examples.Counter.CT ⊤ 2 Examples.Counter.St.t Examples.Counter.St.inf := by
  intro h
  rw [approx_succ, split_apply] at h
  obtain ⟨y', hy, hr⟩ := (h.2 ()).1 (Examples.Counter.St.node 0) (Examples.Counter.Step.t_node 0)
  cases hy
  exact node_sep 0 hr

theorem sep_inf : ∀ x, x ≠ Examples.Counter.St.inf → ∃ k, ¬ approx Examples.Counter.CT ⊤ k x Examples.Counter.St.inf
  | .s, _ => ⟨2, s_sep⟩
  | .t, _ => ⟨2, t_sep⟩
  | .inf, h => absurd rfl h
  | .node n, _ => ⟨n + 1, node_sep n⟩

/-- The one question "is this state `inf`?". -/
def isInfQuestion : Unit → Examples.Counter.St → Prop := fun _ x => x = Examples.Counter.St.inf

theorem omega_eq_inf {m m' : Examples.Counter.St} (h : omegaApprox Examples.Counter.CT ⊤ m m')
    (hm : m = Examples.Counter.St.inf) : m' = Examples.Counter.St.inf := by
  by_contra hne
  obtain ⟨k, hk⟩ := sep_inf m' hne
  subst hm
  exact hk ((approx Examples.Counter.CT ⊤ k).symm' ((omegaApprox_iff Examples.Counter.CT ⊤ _ _).1 h k))

end Examples.StrictInclusion

section
open Examples.Counter Examples.StrictInclusion

theorem finiteDepth_strict_on_counter :
    OmegaCoarse Examples.Counter.CT ⊤ Examples.StrictInclusion.isInfQuestion ∧
      ¬ FiniteDepth Examples.Counter.CT ⊤ Examples.StrictInclusion.isInfQuestion := by
  refine ⟨fun m m' h _ => propext ⟨fun hm => omega_eq_inf h hm,
    fun hm' => omega_eq_inf ((omegaApprox Examples.Counter.CT ⊤).symm' h) hm'⟩, ?_⟩
  intro h
  obtain ⟨k, hk⟩ := h ()
  have hk' := hk _ _ (Examples.Counter.node_inf k k le_rfl)
  have e : Examples.Counter.St.node k = Examples.Counter.St.inf := by
    change (Examples.Counter.St.node k = Examples.Counter.St.inf) =
      (Examples.Counter.St.inf = Examples.Counter.St.inf) at hk'
    rw [hk']
  cases e

end

end Cascade.Dynamics.Bisimulation.FiniteDepth
