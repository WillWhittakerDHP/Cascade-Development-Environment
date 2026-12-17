import COMMISSIONS.«B3-A09».inquiry.LinearRecovery
import COMMISSIONS.«B3-A09».inquiry.Observers
import COMMISSIONS.«B3-A09».inquiry.Experiments
import COMMISSIONS.«B3-A09».inquiry.InformationStates

/-!
# B3-A09 independent critic's probe (on locked N-r2; nothing here is adopted)

Each section answers one challenge in `CRITIC.md`.

1. **PBH exactness** (`pbh_iff_span`, `pbh_exact_for_all_targets_iff`, `pbh_sound_of_le`,
   `diag_neverSeen_le_pbhSpan`).  The eigenvector test is exact for *every* target exactly when the
   never-seen subspace is spanned by unobserved eigenvectors; diagonalizability matters only through
   that.  Over `ℝ` the investigator's eigenvector form quantifies over real eigenvalues only and is
   vacuous for a hidden rotation (`rot_pbh_vacuous_not_fo`).
2. **Observer gain cannot act on the never-seen subspace** (`gain_invisible_on_neverSeen`,
   `observer_error_on_neverSeen`): the general form of `no_gain_defeats_unstable_hidden_mode`,
   covering complex and defective modes.
3. **Darouach's observer has a feedthrough** (`darouach_iff_feedthrough`,
   `feedthrough_observer_error`): the kernel condition of `darouach_closure_iff` is exactly the
   existence of PNAS's observer `ẇ = N w + J y + H u`, `ẑ = w + E y`.  It is *not* an instance of
   A06's set-valued view lumpability (`darouach_not_view_lumpable`).
4. **Canonical summary** (`fut_answers`, `fut_self`, `refines_fut`, `fut_not_self_of_refines`,
   `image_update_as_summary`): `summary_filter_iff` is a restatement of `resolves_iff_factor`; the
   substantive companion is the Nerode-type theorem that the future-answer map is the coarsest
   self-updating summary answering `q`.
5. **Nonstrict budgets** (`nonstrict_budget_fails`, `nonstrict_budget_iff_of_finite`): the
   Bertsekas–Rhodes set is nonstrict (`≤ 1`); without attainment the cost-to-arrive's nonstrict
   sublevel set strictly exceeds the set of states reachable within budget.
6. **Stability is not all-or-nothing** (`cube_holder`, `exp_resolves_no_modulus`).
7. **Structural definitions on the source's own example** (`zfd_realization_fo`,
   `zfd_realization_not_fo`).
8. **Unknown inputs** (`unknown_input_hides`, `known_input_resolves`).
-/

namespace B3A09.Critic

open Cascade.Observation B3A09.LinearRecovery

/-! ## 1. PBH: exactly when the eigenvector test is exact -/

section PBH

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

/-- Span of the eigenvectors (eigenvalues in `K`) that the reading misses. -/
def pbhSpan (A : Module.End K V) (C : V →ₗ[K] W) : Submodule K V :=
  ⨆ μ : K, A.eigenspace μ ⊓ LinearMap.ker C

/-- The eigenvector (kernel) form of the PBH test, eigenvalues ranging over `K`. -/
def PBH (A : Module.End K V) (C : V →ₗ[K] W) (F : V →ₗ[K] Z) : Prop :=
  ∀ (μ : K) (v : V), A v = μ • v → C v = 0 → F v = 0

theorem pbh_iff_span (A : Module.End K V) (C : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    PBH A C F ↔ pbhSpan A C ≤ LinearMap.ker F := by
  constructor
  · intro h
    refine iSup_le fun μ => ?_
    rintro v ⟨hE, hC⟩
    exact h μ v (Module.End.mem_eigenspace_iff.1 hE) hC
  · intro h μ v hv hC
    exact h (Submodule.mem_iSup_of_mem μ ⟨Module.End.mem_eigenspace_iff.2 hv, hC⟩)

/-- Unobserved eigenvectors are never seen. -/
theorem pbhSpan_le_neverSeen (A : Module.End K V) (C : V →ₗ[K] W) :
    pbhSpan A C ≤ neverSeen A C := by
  have h := pbh_necessary A C (neverSeen A C).mkQ (by rw [Submodule.ker_mkQ])
  refine iSup_le fun μ => ?_
  rintro v ⟨hE, hC⟩
  have := h μ v (Module.End.mem_eigenspace_iff.1 hE) hC
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this

/-- **If the never-seen subspace is spanned by unobserved eigenvectors, PBH is sufficient for every
target.** -/
theorem pbh_sound_of_le {A : Module.End K V} {C : V →ₗ[K] W} (h : neverSeen A C ≤ pbhSpan A C)
    (F : V →ₗ[K] Z) (hF : PBH A C F) : neverSeen A C ≤ LinearMap.ker F :=
  h.trans ((pbh_iff_span A C F).1 hF)

/-- **…and that is exactly when PBH is sufficient for every target.**  The quotient by `pbhSpan`
passes the test; it is functionally observable iff `neverSeen ≤ pbhSpan`. -/
theorem pbh_exact_for_all_targets_iff (A : Module.End K V) (C : V →ₗ[K] W) :
    (∀ F : V →ₗ[K] (V ⧸ pbhSpan A C), PBH A C F → neverSeen A C ≤ LinearMap.ker F) ↔
      neverSeen A C ≤ pbhSpan A C := by
  constructor
  · intro h
    have := h (pbhSpan A C).mkQ ((pbh_iff_span A C _).2 (by rw [Submodule.ker_mkQ]))
    rwa [Submodule.ker_mkQ] at this
  · exact fun h F hF => pbh_sound_of_le h F hF

/-- Diagonalizability (over `K`) acts only through this inclusion. -/
theorem diag_neverSeen_le_pbhSpan [FiniteDimensional K V] (A : Module.End K V) (C : V →ₗ[K] W)
    (hdiag : ⨆ μ, A.eigenspace μ = ⊤) : neverSeen A C ≤ pbhSpan A C := by
  have := pbh_sufficient_of_diagonalizable A C (pbhSpan A C).mkQ hdiag
    ((pbh_iff_span A C _).2 (by rw [Submodule.ker_mkQ]))
  rwa [Submodule.ker_mkQ] at this

end PBH

/-- Rotation of the plane by a quarter turn. -/
def rot : Module.End ℝ (ℝ × ℝ) where
  toFun v := (-v.2, v.1)
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c x := by ext <;> simp

/-- **Over `ℝ` the eigenvector form is vacuous for a hidden rotation.**  With no reading at all,
the real eigenvector test passes for the full-state target, which is never recovered.  The source
quantifies over `λ ∈ ℂ`; the investigator's `K`-form is the source's test only for `K = ℂ` (or
when every eigenvalue lies in `K`). -/
theorem rot_pbh_vacuous_not_fo :
    PBH rot (0 : ℝ × ℝ →ₗ[ℝ] ℝ) LinearMap.id ∧
      ¬ neverSeen rot (0 : ℝ × ℝ →ₗ[ℝ] ℝ) ≤ LinearMap.ker LinearMap.id := by
  refine ⟨fun μ v hv _ => ?_, fun h => ?_⟩
  · have h1 : -v.2 = μ * v.1 := by
      have := congrArg Prod.fst hv; simpa [rot] using this
    have h2 : v.1 = μ * v.2 := by
      have := congrArg Prod.snd hv; simpa [rot] using this
    have hb : v.2 = 0 := by nlinarith [sq_nonneg μ, sq_nonneg v.2, sq_nonneg v.1]
    have ha : v.1 = 0 := by rw [h2, hb, mul_zero]
    exact Prod.ext ha hb
  · have hx : ((1, 0) : ℝ × ℝ) ∈ neverSeen rot (0 : ℝ × ℝ →ₗ[ℝ] ℝ) :=
      mem_neverSeen.2 fun _ => rfl
    have := h hx
    simp at this

/-! ## 2. No observer gain acts on the never-seen subspace -/

section Gain

variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]

theorem gain_invisible_on_neverSeen (A : Module.End K V) (C : V →ₗ[K] W) (L : W →ₗ[K] V) :
    ∀ (n : ℕ) (x : V), x ∈ neverSeen A C → ((A - L.comp C) ^ n) x = (A ^ n) x := by
  intro n
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have hC : C x = 0 := by simpa using (mem_neverSeen.1 hx) 0
    rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply]
    have : (A - L.comp C) x = A x := by simp [hC]
    rw [this, ih _ (neverSeen_invariant A C x hx)]

/-- **Every Luenberger observer's error on a never-seen initial error evolves by `A` alone**, so
convergence for such errors requires `A^n x → 0` there: detectability is necessary for every mode,
real, complex or defective. -/
theorem observer_error_on_neverSeen (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W)
    (L : W →ₗ[K] V) (u : ℕ → U) (x₀ xh₀ : V) (h : x₀ - xh₀ ∈ neverSeen A C) (n : ℕ) :
    Observers.traj A B u x₀ n - Observers.est A B C L u x₀ xh₀ n = (A ^ n) (x₀ - xh₀) := by
  rw [Observers.observer_error, gain_invisible_on_neverSeen A C L n _ h]

end Gain

/-! ## 3. Darouach's observer: feedthrough, and the limits of the lumpability analogy -/

section Darouach

variable {K V W U Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z]

/-- **The kernel condition of `darouach_closure_iff` is exactly the existence of an observer with
feedthrough**: `w` tracks `(F - E C) x` and the estimate is `w + E y`. -/
theorem darouach_iff_feedthrough (A : Module.End K V) (C : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    (∃ (N : Module.End K Z) (J₁ J₂ : W →ₗ[K] Z),
        F.comp A = N.comp F + J₁.comp C + J₂.comp (C.comp A)) ↔
      ∃ (E : W →ₗ[K] Z) (N : Module.End K Z) (J : W →ₗ[K] Z),
        (F - E.comp C).comp A = N.comp (F - E.comp C) + J.comp C := by
  constructor
  · rintro ⟨N, J₁, J₂, h⟩
    refine ⟨J₂, N, J₁ + N.comp J₂, LinearMap.ext fun x => ?_⟩
    have := LinearMap.congr_fun h x
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at this
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, map_sub, this]
    abel
  · rintro ⟨E, N, J, h⟩
    refine ⟨N, J - N.comp E, E, LinearMap.ext fun x => ?_⟩
    have := LinearMap.congr_fun h x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, map_sub] at this
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply]
    rw [sub_eq_iff_eq_add] at this
    rw [this]
    abel

/-- **The feedthrough observer's estimate error.** -/
theorem feedthrough_observer_error (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W)
    (F : V →ₗ[K] Z) (E : W →ₗ[K] Z) (N : Module.End K Z) (J : W →ₗ[K] Z)
    (hclose : (F - E.comp C).comp A = N.comp (F - E.comp C) + J.comp C) (u : ℕ → U) (x₀ : V)
    (w₀ : Z) (n : ℕ) :
    Observers.zObs N J ((F - E.comp C).comp B) A B C u x₀ w₀ n
        + E (C (Observers.traj A B u x₀ n)) - F (Observers.traj A B u x₀ n) =
      (N ^ n) (w₀ - (F - E.comp C) x₀) := by
  rw [← Observers.functional_observer_error A B C (F - E.comp C) N J _ hclose rfl u x₀ w₀ n]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  abel

end Darouach

/-- **Darouach closure is not A06's set-valued view lumpability.**  For the zero target the
closure holds trivially, yet the (constant) view of the compatible set is not lumpable for the
observation-conditioned step: the set filter tracks *consistency of the record*, which a point
observer presupposes. -/
theorem darouach_not_view_lumpable :
    (∃ (N : Module.End ℚ ℚ) (J₁ J₂ : ℚ →ₗ[ℚ] ℚ),
        (0 : ℚ →ₗ[ℚ] ℚ).comp (LinearMap.id : ℚ →ₗ[ℚ] ℚ) =
          N.comp (0 : ℚ →ₗ[ℚ] ℚ) + J₁.comp (LinearMap.id : ℚ →ₗ[ℚ] ℚ) +
            J₂.comp ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).comp (LinearMap.id : ℚ →ₗ[ℚ] ℚ))) ∧
      ¬ ∀ m m' : ℚ, (fun _ => ()) m = (fun _ => ()) m' →
        (fun _ : ℚ => ()) '' B3A06.Filter.post (fun a b => b = a ∧ b = 0) {m} =
          (fun _ : ℚ => ()) '' B3A06.Filter.post (fun a b => b = a ∧ b = 0) {m'} := by
  refine ⟨⟨0, 0, 0, by ext; simp⟩, fun h => ?_⟩
  have h1 : () ∈ (fun _ : ℚ => ()) '' B3A06.Filter.post (fun a b => b = a ∧ b = 0) {0} :=
    ⟨0, ⟨0, rfl, rfl, rfl⟩, rfl⟩
  rw [h 0 1 rfl] at h1
  obtain ⟨b, ⟨m, hm, hb, hb0⟩, -⟩ := h1
  rw [Set.mem_singleton_iff] at hm
  subst hm
  rw [hb] at hb0
  norm_num at hb0

/-! ## 4. The canonical summary: future answers -/

section Nerode

variable {I O S : Type}

/-- Run a record of updates. -/
def runU (U : O → I → I) : List O → I → I
  | [], Γ => Γ
  | y :: ys, Γ => runU U ys (U y Γ)

/-- The future-answer map: the answer to `q` after every possible future record. -/
def fut (q : I → S) (U : O → I → I) (Γ : I) : List O → S := fun ys => q (runU U ys Γ)

theorem fut_answers (𝓕 : Set I) (q : I → S) (U : O → I → I) : Resolves 𝓕 (fut q U) q :=
  fun _ _ _ _ h => congrFun h []

theorem fut_self (𝓕 : Set I) (q : I → S) (U : O → I → I) (y : O) :
    Resolves 𝓕 (fut q U) (fut q U ∘ U y) :=
  fun _ _ _ _ h => funext fun ys => congrFun h (y :: ys)

/-- **Every self-updating summary that answers `q` on a closed collection refines the
future-answer map.**  With `fut_answers` and `fut_self`, `fut q U` is the coarsest exact
recursive summary answering `q` (Nerode / minimal realization). -/
theorem refines_fut {𝓕 : Set I} {q : I → S} {U : O → I → I} {T : Type} {σ : I → T}
    (hclosed : ∀ y, ∀ Γ ∈ 𝓕, U y Γ ∈ 𝓕) (hq : Resolves 𝓕 σ q)
    (hself : ∀ y, Resolves 𝓕 σ (σ ∘ U y)) : Resolves 𝓕 σ (fut q U) := by
  intro Γ hΓ Γ' hΓ' hσ
  funext ys
  induction ys generalizing Γ Γ' with
  | nil => exact hq Γ hΓ Γ' hΓ' hσ
  | cons y ys ih =>
    exact ih (U y Γ) (hclosed y Γ hΓ) (U y Γ') (hclosed y Γ' hΓ') (hself y Γ hΓ Γ' hΓ' hσ)

/-- **Resolving every future answer does not give an exact update.**  Here `q` is constant, so
every summary resolves `fut`, but `σ` does not resolve its own successor. -/
theorem fut_not_self_of_refines :
    let U : Unit → Fin 3 → Fin 3 := fun _ m => if m = 0 then 0 else 2
    let σ : Fin 3 → Bool := fun m => decide (m = 2)
    Resolves Set.univ σ (fut (fun _ => ()) U) ∧ ¬ Resolves Set.univ σ (σ ∘ U ()) := by
  intro U σ
  refine ⟨fun _ _ _ _ _ => rfl, fun h => ?_⟩
  have := h 0 trivial 1 trivial rfl
  simp [σ, U] at this

/-- **Book I's `image_update_iff` is `summary_filter_iff` at the image summary.** -/
theorem image_update_as_summary {M V : Type} (D : Set M) (α : M → V) (e : M → Prop) :
    Resolves {Γ | Γ ⊆ D} (fun Γ => α '' Γ) ((fun Γ => α '' Γ) ∘ fun Γ => Cascade.Family.restrict Γ e)
      ↔ Cascade.Sufficiency.Recognizes D α e := by
  rw [← B3A09.InformationStates.summary_filter_iff]
  exact Cascade.Sufficiency.image_update_iff D α e

end Nerode

/-! ## 5. Nonstrict budgets need attainment -/

section Budget

open scoped ENNReal
open B3A09.InformationStates

/-- **Without attainment the nonstrict sublevel set overshoots.**  Initial costs `1/n`, free
moves: the cost-to-arrive at time `1` is `0`, but no history costs `≤ 0`. -/
theorem nonstrict_budget_fails :
    costToArrive (fun n : ℕ => (n : ℝ≥0∞)⁻¹) (fun _ _ => 0) (fun _ (_ : Unit) => 0) (fun _ => ()) 1 0
        ≤ 0 ∧
      ¬ ∃ x : ℕ → ℕ, x 1 = 0 ∧
        pathCost (fun n : ℕ => (n : ℝ≥0∞)⁻¹) (fun _ _ => 0) (fun _ (_ : Unit) => 0) (fun _ => ()) x 1
          ≤ 0 := by
  refine ⟨?_, ?_⟩
  · show (⨅ m : ℕ, ((m : ℝ≥0∞)⁻¹ + 0) + 0) + 0 ≤ 0
    simp only [add_zero]
    refine le_of_eq ?_
    rw [← bot_eq_zero, iInf_eq_bot]
    intro b hb
    exact ENNReal.exists_inv_nat_lt (ne_of_gt (bot_eq_zero (α := ℝ≥0∞) ▸ hb))
  · rintro ⟨x, -, hx⟩
    simp only [pathCost, add_zero, nonpos_iff_eq_zero, ENNReal.inv_eq_zero] at hx
    exact ENNReal.natCast_ne_top _ hx

variable {M O : Type} {J₀ : M → ℝ≥0∞} {w : M → M → ℝ≥0∞} {v : M → O → ℝ≥0∞} {y : ℕ → O}

theorem costToArrive_attained [Finite M] [Nonempty M] :
    ∀ (k : ℕ) (m : M), ∃ x : ℕ → M, x k = m ∧
      pathCost J₀ w v y x k ≤ costToArrive J₀ w v y k m := by
  intro k
  induction k with
  | zero => intro m; exact ⟨fun _ => m, rfl, le_rfl⟩
  | succ k ih =>
    intro m
    obtain ⟨m₀, hm₀⟩ := Finite.exists_min (fun m' => costToArrive J₀ w v y k m' + w m' m)
    obtain ⟨x, hxk, hx⟩ := ih m₀
    let x' : ℕ → M := fun i => if i = k + 1 then m else x i
    have hagree : ∀ i ≤ k, x' i = x i := fun i hi => by simp [x', show i ≠ k + 1 by omega]
    refine ⟨x', by simp [x'], ?_⟩
    show pathCost J₀ w v y x' k + w (x' k) (x' (k + 1)) + v (x' (k + 1)) (y (k + 1)) ≤
      (⨅ m', costToArrive J₀ w v y k m' + w m' m) + v m (y (k + 1))
    have hm : x' (k + 1) = m := by simp [x']
    rw [pathCost_congr hagree, hagree k le_rfl, hxk, hm]
    gcongr
    exact le_iInf fun m' => (add_le_add hx le_rfl).trans (hm₀ m')

/-- **Under attainment (here: a finite carrier) the nonstrict budget set is the nonstrict
sublevel set**, as in Bertsekas–Rhodes's `≤ 1`. -/
theorem nonstrict_budget_iff_of_finite [Finite M] [Nonempty M] (k : ℕ) (m : M) (b : ℝ≥0∞) :
    costToArrive J₀ w v y k m ≤ b ↔ ∃ x : ℕ → M, x k = m ∧ pathCost J₀ w v y x k ≤ b := by
  constructor
  · intro h
    obtain ⟨x, hx, hc⟩ := costToArrive_attained (J₀ := J₀) (w := w) (v := v) (y := y) k m
    exact ⟨x, hx, hc.trans h⟩
  · rintro ⟨x, hx, hc⟩
    rw [costToArrive_eq_iInf]
    exact (iInf₂_le x hx).trans hc

end Budget

/-! ## 6. Stability is graded, not all-or-nothing -/

/-- **`x³` is Hölder-stable**: `|x - x'|³ ≤ 4 |x³ - x'³|`.  `cube_resolves_not_stable` refutes only a
Lipschitz constant. -/
theorem cube_holder (x x' : ℝ) : |x - x'| ^ 3 ≤ 4 * |x ^ 3 - x' ^ 3| := by
  have hq : 0 ≤ x ^ 2 + x * x' + x' ^ 2 := by nlinarith [sq_nonneg (x + x'), sq_nonneg (x - x')]
  have h : x ^ 3 - x' ^ 3 = (x - x') * (x ^ 2 + x * x' + x' ^ 2) := by ring
  rw [h, abs_mul, abs_of_nonneg hq]
  have hs : |x - x'| ^ 2 = (x - x') ^ 2 := sq_abs _
  have ha := abs_nonneg (x - x')
  have : |x - x'| ^ 3 = |x - x'| * (x - x') ^ 2 := by rw [← hs]; ring
  rw [this]
  nlinarith [sq_nonneg (x + x'), mul_nonneg ha (sq_nonneg (x + x'))]

/-- **Exact recovery with no modulus of continuity at all.**  `exp` resolves `x` on the line, but
readings arbitrarily close together leave targets a unit apart. -/
theorem exp_resolves_no_modulus :
    Resolves Set.univ Real.exp id ∧
      ∀ δ > 0, ∃ x x' : ℝ, |x - x'| = 1 ∧ |Real.exp x - Real.exp x'| < δ := by
  refine ⟨fun x _ x' _ h => Real.exp_injective h, fun δ hδ => ?_⟩
  refine ⟨Real.log δ, Real.log δ - 1, by norm_num, ?_⟩
  rw [Real.exp_sub, Real.exp_log hδ]
  have he : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
  have hpos : 0 < δ / Real.exp 1 := by positivity
  have hlt : δ / Real.exp 1 < δ := div_lt_self hδ he
  rw [abs_of_pos (by linarith)]
  linarith

/-! ## 7. Zhang–Fernando–Darouach Example 1, on `Resolves` -/

section ZFD

/-- `A`: every coordinate copies the fourth. -/
def zA (x : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ := (x.2.2.2, x.2.2.2, x.2.2.2, x.2.2.2)

/-- `C` with second row `(p, 1, q, 0)`. -/
def zC (p q : ℚ) (x : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (x.1 + x.2.1 + x.2.2.1, p * x.1 + x.2.1 + q * x.2.2.1, x.2.2.2)

def zHist (p q : ℚ) (N : ℕ) (x : ℚ × ℚ × ℚ × ℚ) : Fin N → ℚ × ℚ × ℚ :=
  fun k => zC p q (zA^[k] x)

/-- **ZFD's printed realization (`p = 2`, `q = 1`) recovers `x₁` from one reading.** -/
theorem zfd_realization_fo (N : ℕ) (hN : 1 ≤ N) : Resolves Set.univ (zHist 2 1 N) Prod.fst := by
  intro x _ x' _ h
  have := congrFun h ⟨0, hN⟩
  simp only [zHist, Function.iterate_zero, id, zC, Prod.mk.injEq] at this
  linarith [this.1, this.2.1]

/-- **The same all-nonzero pattern with `q = 2` never recovers `x₁`, at any horizon.** -/
theorem zfd_realization_not_fo (N : ℕ) : ¬ Resolves Set.univ (zHist 2 2 N) Prod.fst := by
  intro h
  have h0 : zA (0, 0, 0, 0) = (0, 0, 0, 0) := rfl
  have hw : zA (1, 0, -1, 0) = (0, 0, 0, 0) := rfl
  have := h (1, 0, -1, 0) trivial (0, 0, 0, 0) trivial (by
    funext k
    rcases k with ⟨_ | k, hk⟩
    · simp [zHist, zC]
    · simp only [zHist, Function.iterate_succ_apply, hw, h0, Function.iterate_fixed h0])
  norm_num at this

end ZFD

/-! ## 8. Unknown inputs: `linear_input_independent` needs the input known -/

section UnknownInput

/-- `x⁺ = (x₂ + u, 0)`. -/
def uA : Module.End ℚ (ℚ × ℚ) where
  toFun x := (x.2, 0)
  map_add' x y := by simp
  map_smul' c x := by simp

def uB : ℚ →ₗ[ℚ] ℚ × ℚ := LinearMap.inl ℚ ℚ ℚ

/-- **With the input known, two readings recover `x₂`.** -/
theorem known_input_resolves (u : ℕ → ℚ) :
    Resolves Set.univ (fun x (k : Fin 2) => (Experiments.traj uA uB u x k).1) Prod.snd := by
  intro x _ x' _ h
  have := congrFun h 1
  simpa [Experiments.traj, uA, uB] using this

/-- **With the input unknown (part of the carrier), no record length recovers `x₂`.** -/
theorem unknown_input_hides (N : ℕ) :
    ¬ Resolves Set.univ (fun (p : (ℚ × ℚ) × (ℕ → ℚ)) (k : Fin N) =>
      (Experiments.traj uA uB p.2 p.1 k).1) (fun p => p.1.2) := by
  intro h
  let u' : ℕ → ℚ := fun n => if n = 0 then 1 else 0
  have key : ∀ k, Experiments.traj uA uB (fun _ => 0) (0, 1) (k + 1) =
      Experiments.traj uA uB u' (0, 0) (k + 1) := by
    intro k
    induction k with
    | zero => simp [Experiments.traj, uA, uB, u']
    | succ k ih =>
      show uA (Experiments.traj uA uB (fun _ => 0) (0, 1) (k + 1)) + uB 0 =
        uA (Experiments.traj uA uB u' (0, 0) (k + 1)) + uB (u' (k + 1))
      rw [ih]; simp [u']
  have := h ((0, 1), fun _ => 0) trivial ((0, 0), u') trivial (by
    funext k
    rcases k with ⟨_ | k, hk⟩
    · rfl
    · simp only; rw [key k])
  simp at this

end UnknownInput

end B3A09.Critic
