import CascadeMemory.Observation.Recovery.LinearCriterion
import CascadeMemory.Observation.Recovery.StableGains

/-!
# Recovery and estimation when the input is unread

For `x' = A x + B u` read through `C` with `u` unknown, the whole output record recovers a linear target of the
initial state iff the target vanishes on the weakly unobservable subspace (`resolves_unknown_input_iff`).  In finite
dimension, over a state space with a Hausdorff topology in which addition is continuous, a linear recursive observer
driven by the readings alone, the current one included, can estimate the current state with error tending to `0` iff
zero readings throughout force the state to tend to `0` and no input moves the state without moving the next reading
(`estimates_necessary`, `exists_unknown_input_observer`).  The first condition does not imply the second: a state that
is `0` whenever all readings are can still have no such observer (`exists_zero_readings_force_zero_no_observer`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.UnknownInputs

open Filter Topology Observers Inquiry.DisturbingTests

variable {K V W U S Y : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] [AddCommGroup S] [Module K S] [AddCommGroup Y] [Module K Y]

/-- The state at time `n` as a linear function of the initial state and the input sequence. -/
def trajMap (A : Module.End K V) (B : U →ₗ[K] V) : ℕ → V × (ℕ → U) →ₗ[K] V
  | 0 => LinearMap.fst K V (ℕ → U)
  | n + 1 => A ∘ₗ trajMap A B n + B ∘ₗ LinearMap.proj n ∘ₗ LinearMap.snd K V (ℕ → U)

theorem trajMap_apply (A : Module.End K V) (B : U →ₗ[K] V) (p : V × (ℕ → U)) (n : ℕ) :
    trajMap A B n p = traj A B p.2 p.1 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [trajMap, traj, ih]

/-- The initial states from which some input keeps every reading at `0`. -/
def weaklyUnobservable (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W) : Submodule K V :=
  (LinearMap.ker (LinearMap.pi fun n => C ∘ₗ trajMap A B n)).map (LinearMap.fst K V (ℕ → U))

theorem mem_weaklyUnobservable {A : Module.End K V} {B : U →ₗ[K] V} {C : V →ₗ[K] W} {x : V} :
    x ∈ weaklyUnobservable A B C ↔ ∃ u, ∀ n, C (traj A B u x n) = 0 := by
  simp [weaklyUnobservable, funext_iff, trajMap_apply]

theorem resolves_unknown_input_iff (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W) (F : V →ₗ[K] Y) :
    Resolves Set.univ (fun (p : V × (ℕ → U)) n => C (traj A B p.2 p.1 n)) (fun p => F p.1) ↔
      weaklyUnobservable A B C ≤ LinearMap.ker F := by
  rw [weaklyUnobservable, Submodule.map_le_iff_le_comap, ← LinearMap.ker_comp,
    ← LinearCriterion.resolves_univ_iff_ker_le]
  simp only [← trajMap_apply]
  rfl

/-- The observer `s' = N s + J y`, driven by the readings alone, estimates `F x` by `G s + E y` with error tending
to `0`, for every initial state, input sequence and observer start. -/
def Estimates [TopologicalSpace Y] (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W) (F : V →ₗ[K] Y)
    (N : Module.End K S) (J : W →ₗ[K] S) (G : S →ₗ[K] Y) (E : W →ₗ[K] Y) : Prop :=
  ∀ (u : ℕ → U) (x : V) (s : S), Tendsto (fun n => G (zObs N J 0 A B C u x s n) +
    E (C (traj A B u x n)) - F (traj A B u x n)) atTop (𝓝 0)

theorem estimates_necessary [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y] {A : Module.End K V}
    {B : U →ₗ[K] V} {C : V →ₗ[K] W} {F : V →ₗ[K] Y} {N : Module.End K S} {J : W →ₗ[K] S} {G : S →ₗ[K] Y}
    {E : W →ₗ[K] Y} (h : Estimates A B C F N J G E) :
    (∀ u x, (∀ n, C (traj A B u x n) = 0) → Tendsto (fun n => F (traj A B u x n)) atTop (𝓝 0)) ∧
      LinearMap.ker (C ∘ₗ B) ≤ LinearMap.ker (F ∘ₗ B) := by
  constructor
  · intro u x hC
    have hz : ∀ n, zObs N J 0 A B C u x 0 n = 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp [zObs, ih, hC]
    simpa [hz, hC] using (h u x 0).neg
  · intro v hv
    by_contra hF
    have hCv : C (B v) = 0 := hv
    obtain ⟨O, hO, hsep⟩ := exists_nhds_half_neg (isOpen_compl_singleton.mem_nhds (Ne.symm hF) :
      {(F ∘ₗ B) v}ᶜ ∈ 𝓝 (0 : Y))
    -- after each step one of the inputs `0`, `v` leaves an error outside `O`
    let step : U → V × S → V × S := fun c p => (A p.1 + B c, N p.2 + J (C p.1))
    let err : V × S → Y := fun p => G p.2 + E (C p.1) - F p.1
    have hstep : ∀ p, ∃ c, err (step c p) ∉ O := by
      intro p
      by_contra hn
      push Not at hn
      refine hsep _ (hn 0) _ (hn v) ?_
      simp [err, step, hCv]
    choose c hc using hstep
    let st : ℕ → V × S := fun n => (fun p => step (c p) p)^[n] (0, 0)
    have hst : ∀ n, st (n + 1) = step (c (st n)) (st n) := fun n => Function.iterate_succ_apply' _ _ _
    have key : ∀ n, traj A B (fun n => c (st n)) 0 n = (st n).1 ∧
        zObs N J 0 A B C (fun n => c (st n)) 0 0 n = (st n).2 := fun n => by
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih => rw [hst]; simp [traj, zObs, ih.1, ih.2, step]
    obtain ⟨n, hn⟩ := eventually_atTop.1 ((h (fun n => c (st n)) 0 0).eventually hO)
    have := hn (n + 1) (Nat.le_succ n)
    rw [(key _).1, (key _).2, hst] at this
    exact hc _ this

theorem exists_unknown_input_observer [FiniteDimensional K V] [TopologicalSpace V] (A : Module.End K V)
    (B : U →ₗ[K] V) (C : V →ₗ[K] W)
    (h : ∀ u x, (∀ n, C (traj A B u x n) = 0) → Tendsto (traj A B u x) atTop (𝓝 0))
    (hB : LinearMap.ker (C ∘ₗ B) ≤ LinearMap.ker B) :
    ∃ (N : Module.End K V) (J E : W →ₗ[K] V), Estimates A B C LinearMap.id N J LinearMap.id E := by
  -- `E` recovers the effect of the input from the next reading
  obtain ⟨R, hR⟩ := (LinearCriterion.exists_linear_recovery_iff (C ∘ₗ B) B.rangeRestrict).2
    (by rwa [LinearMap.ker_rangeRestrict])
  let E : W →ₗ[K] V := B.range.subtype ∘ₗ R
  have hE : (LinearMap.id - E ∘ₗ C) ∘ₗ B = 0 := LinearMap.ext fun v => by
    have := congrArg Subtype.val (LinearMap.congr_fun hR v)
    simpa [E, sub_eq_zero] using this.symm
  obtain ⟨L, hL⟩ := (exists_gain_tendsto_iff (A - E ∘ₗ C ∘ₗ A) C LinearMap.id).2 (by
    intro x hx
    choose g hg using fun w => (R w).2
    have ht : ∀ n, traj A B (fun n => -g (C (A (((A - E ∘ₗ C ∘ₗ A) ^ n) x)))) x n =
        ((A - E ∘ₗ C ∘ₗ A) ^ n) x := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [traj, ih, pow_succ', Module.End.mul_apply, map_neg, hg]; simp [E, sub_eq_add_neg]
    exact (h _ x fun n => by rw [ht]; exact mem_neverSeen.1 hx n).congr ht)
  refine ⟨A - E ∘ₗ C ∘ₗ A - L ∘ₗ C, L + (A - E ∘ₗ C ∘ₗ A - L ∘ₗ C) ∘ₗ E, E, fun u x s => ?_⟩
  have := Exactness.feedthrough_observer_error A B C LinearMap.id E (A - E ∘ₗ C ∘ₗ A - L ∘ₗ C)
    (L + (A - E ∘ₗ C ∘ₗ A - L ∘ₗ C) ∘ₗ E) (LinearMap.ext fun x => by simp; abel) u x s
  rw [hE] at this
  exact (hL _).congr fun n => (this n).symm

theorem exists_zero_readings_force_zero_no_observer :
    ∃ (A : Module.End ℝ (ℝ × ℝ)) (B : ℝ →ₗ[ℝ] ℝ × ℝ) (C : ℝ × ℝ →ₗ[ℝ] ℝ),
      (∀ u x, (∀ n, C (traj A B u x n) = 0) → ∀ n, traj A B u x n = 0) ∧
        ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (N : Module.End ℝ S) (J : ℝ →ₗ[ℝ] S) (G : S →ₗ[ℝ] ℝ × ℝ)
          (E : ℝ →ₗ[ℝ] ℝ × ℝ), ¬ Estimates A B C LinearMap.id N J G E := by
  -- the input enters the first coordinate and is read, through the second, one step late
  refine ⟨LinearMap.inr ℝ ℝ ℝ ∘ₗ LinearMap.fst ℝ ℝ ℝ, LinearMap.inl ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ,
    fun u x h n => Prod.ext ?_ (h n), fun S _ _ N J G E h => ?_⟩
  · simpa [traj] using h (n + 1)
  · have := (estimates_necessary h).2 (show (1 : ℝ) ∈ _ by simp)
    simp at this

def functional_unknown_input_observer_iff : Cascade.Wanted :=
  ⟨∀ (n m p q : ℕ) (A : Module.End ℝ (Fin n → ℝ)) (B : (Fin m → ℝ) →ₗ[ℝ] Fin n → ℝ)
    (C : (Fin n → ℝ) →ₗ[ℝ] Fin p → ℝ) (F : (Fin n → ℝ) →ₗ[ℝ] Fin q → ℝ),
    (∃ (r : ℕ) (N : Module.End ℝ (Fin r → ℝ)) (J : (Fin p → ℝ) →ₗ[ℝ] Fin r → ℝ)
      (G : (Fin r → ℝ) →ₗ[ℝ] Fin q → ℝ) (E : (Fin p → ℝ) →ₗ[ℝ] Fin q → ℝ), Estimates A B C F N J G E) ↔
      (∀ u k, (∀ j ≤ k, C (traj A B u 0 j) = 0) → F (traj A B u 0 k) = 0) ∧
        ∀ u x, (∀ k, C (traj A B u x k) = 0) → Tendsto (fun k => F (traj A B u x k)) atTop (𝓝 0)⟩

end Cascade.Observation.Recovery.UnknownInputs
