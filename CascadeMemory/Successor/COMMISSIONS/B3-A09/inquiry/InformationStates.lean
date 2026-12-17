import COMMISSIONS.«B3-A06».observability.Filter
import Cascade.Observation
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# What an inquiry retains: information states, summaries and cost-to-arrive (B3-A09, on N-r2)

Nothing here is adopted.  A06 proved the exact recursion of compatible sets
(`B3A06.Filter.consistent_eq_filt`) and, through its critic, the one-step criterion for filtering a
*view* of them.  This module organizes those results around Book I's `Resolves`, applied one level up, to
information states.

**1. Summaries and their successors** (`summary_filter_iff`).  For any admissible collection `𝓕` of
information states, an update `U` and a summary `σ`, an exact update of the summary exists on `𝓕`
iff `σ` resolves `σ ∘ U` on `𝓕`.  As the critic observed, this is `resolves_iff_factor` restated
(their `image_update_as_summary` derives N-r2's `image_update_iff` from it); its value is to make
the *collection* `𝓕` an explicit premise.  Taking `𝓕` = all subfamilies of `D` and `σ` = image under
a view recovers the A06 critic's pointwise criterion (`pointwise_of_all_subfamilies`).  Iterating
needs `𝓕` closed under the updates (`summary_filter_iter`).  On the information states an inquiry
actually reaches, filtering can be exact although two different reachable states share a summary
and pointwise lumpability fails (`reachable_shared_view_exact`).  *What* must be retained is the
critic's theorem: the future-answer map is the coarsest exact recursive summary answering a
question (`B3A09.Critic.refines_fut`, a Nerode-type minimal-realization statement).

**2. Summed uncertainty: the cost-to-arrive is the retained object.**  With per-step costs, the
minimum cost of reaching a condition obeys the dynamic-programming recursion
(`costToArrive_eq_iInf`).  Its strict sublevel set is exactly the set of conditions reachable
within a strict budget (`strict_budget_iff`); a non-strict budget needs attainment of the infimum
(the critic's `nonstrict_budget_fails` and `nonstrict_budget_iff_of_finite`).  The set-membership
recursion is its `0/∞` shadow (`indicator_strict_sublevel_eq_filt`, reusing A06's
`consistent_eq_filt` by proof term).  This is an abstract dynamic-programming analogue of
Bertsekas–Rhodes's reduction to a (backward, linear–quadratic) tracking problem; their own
non-strict ellipsoid relies on attainment supplied by coercive quadratics.
A06's summed-budget counterexample shows that the *sublevel set alone* can lose the residual budget;
the cost-to-arrive keeps it.

**3. When the sublevel set suffices.**  For a positive-definite, 2-homogeneous cost `Q`, the set
`{ξ | Q(ξ - c) + d ≤ 1}` determines its centre in every real vector space and its offset whenever
the space is nontrivial (`ellipsoid_determines`) — the A06 critic's one-dimensional
`sublevel_determines`, generalized.  In a zero-dimensional space the offset is invisible
(`ellipsoid_offset_invisible`), a degenerate but genuine boundary of the claim.

**4. Forward sufficiency is not sufficiency for the past** (`filt_future_eq`, `merge_loses_past`,
`past_eq_preimage_of_injective`).
-/

namespace B3A09.InformationStates

open Cascade.Observation Cascade.Family B3A06.Filter

/-! ## 1. Summaries resolve their successors -/

section Summary

variable {I S : Type}

/-- **Exact summary update ⇔ the summary resolves its successor on the admitted information
states.** -/
theorem summary_filter_iff [Nonempty S] (𝓕 : Set I) (U : I → I) (σ : I → S) :
    (∃ Ψ : S → S, ∀ Γ ∈ 𝓕, Ψ (σ Γ) = σ (U Γ)) ↔ Resolves 𝓕 σ (σ ∘ U) := by
  rw [resolves_iff_factor]
  exact ⟨fun ⟨Ψ, h⟩ => ⟨Ψ, fun Γ hΓ => (h Γ hΓ).symm⟩, fun ⟨Ψ, h⟩ => ⟨Ψ, fun Γ hΓ => (h Γ hΓ).symm⟩⟩

/-- **Iteration on a closed collection.**  If each observation's update keeps `𝓕` and has an exact
summary update, the summary after any record is the iterated summary update. -/
theorem summary_filter_iter {O : Type} (𝓕 : Set I) (U : O → I → I) (σ : I → S) (Ψ : O → S → S)
    (hclosed : ∀ y, ∀ Γ ∈ 𝓕, U y Γ ∈ 𝓕) (hΨ : ∀ y, ∀ Γ ∈ 𝓕, Ψ y (σ Γ) = σ (U y Γ)) :
    ∀ (ys : List O) (Γ : I), Γ ∈ 𝓕 →
      ys.foldl (fun s y => Ψ y s) (σ Γ) = σ (ys.foldl (fun Γ y => U y Γ) Γ) := by
  intro ys
  induction ys with
  | nil => intro Γ _; rfl
  | cons y ys ih =>
    intro Γ hΓ
    simp only [List.foldl_cons]
    rw [hΨ y Γ hΓ]
    exact ih (U y Γ) (hclosed y Γ hΓ)

end Summary

variable {M O V : Type}

/-- The observation-conditioned update of a compatible set. -/
def condUpdate (R : M → M → Prop) (Obs : M → O → Prop) (y : O) (Γ : Set M) : Set M :=
  restrict (post R Γ) (fun m => Obs m y)

/-- **The A06 critic's criterion is the all-subfamilies instance.** -/
theorem pointwise_of_all_subfamilies (D : Set M) (R : M → M → Prop) (Obs : M → O → Prop)
    (α : M → V) (y : O) :
    Resolves {Γ | Γ ⊆ D} (fun Γ => α '' Γ) ((fun Γ => α '' Γ) ∘ condUpdate R Obs y) ↔
      ∀ m ∈ D, ∀ m' ∈ D, α m = α m' →
        α '' post (fun a b => R a b ∧ Obs b y) {m} = α '' post (fun a b => R a b ∧ Obs b y) {m'} := by
  have e : ∀ Γ, condUpdate R Obs y Γ = post (fun a b => R a b ∧ Obs b y) Γ := by
    intro Γ; ext m'
    exact ⟨fun ⟨⟨m, hm, hr⟩, ho⟩ => ⟨m, hm, hr, ho⟩, fun ⟨m, hm, hr, ho⟩ => ⟨⟨m, hm, hr⟩, ho⟩⟩
  rw [← summary_filter_iff]
  simp only [e]
  exact post_image_update_iff D _ α

/-! ### Reachable information states can make filtering exact where lumpability fails

States `0, 1, 2`; `0` stays, `1 ↦ 2`; the view merges `0, 1` and separates `2`.  Pointwise
lumpability fails, but from `Γ₀ = {0}` the only reachable information state is `{0}`. -/

def rα : Fin 3 → Bool := ![false, false, true]
def rR (m m' : Fin 3) : Prop := (m = 0 ∧ m' = 0) ∨ (m = 1 ∧ m' = 2)
def rObs (_ : Fin 3) (_ : Unit) : Prop := True

theorem reachable_closed :
    ∀ y, ∀ Γ ∈ ({{0}} : Set (Set (Fin 3))), condUpdate rR rObs y Γ ∈ ({{0}} : Set (Set (Fin 3))) := by
  intro y Γ hΓ
  rw [Set.mem_singleton_iff] at hΓ ⊢
  subst hΓ
  ext m
  fin_cases m <;> simp [condUpdate, restrict, post, rR, rObs]

theorem reachable_exact_not_pointwise :
    Resolves ({{0}} : Set (Set (Fin 3))) (fun Γ => rα '' Γ)
        ((fun Γ => rα '' Γ) ∘ condUpdate rR rObs ()) ∧
      ¬ ∀ m ∈ (Set.univ : Set (Fin 3)), ∀ m' ∈ (Set.univ : Set (Fin 3)), rα m = rα m' →
        rα '' post (fun a b => rR a b ∧ rObs b ()) {m} =
          rα '' post (fun a b => rR a b ∧ rObs b ()) {m'} := by
  refine ⟨fun Γ hΓ Γ' hΓ' _ => ?_, fun h => ?_⟩
  · rw [Set.mem_singleton_iff] at hΓ hΓ'; rw [hΓ, hΓ']
  · have := h 0 trivial 1 trivial rfl
    have h2 : true ∈ rα '' post (fun a b => rR a b ∧ rObs b ()) {1} :=
      ⟨2, ⟨1, rfl, Or.inr ⟨rfl, rfl⟩, trivial⟩, rfl⟩
    rw [← this] at h2
    obtain ⟨x, ⟨m, hm, hr, -⟩, hx⟩ := h2
    rw [Set.mem_singleton_iff] at hm; subst hm
    rcases hr with ⟨-, rfl⟩ | ⟨h, -⟩
    · exact absurd hx (by decide)
    · exact absurd h (by decide)


/-! ### Reachability doing real work

States `0, 1` share a view; `0 ↦ 2 or 3`, `1 ↦ 3`; `2, 3` stay put and are separated by the view.
Pointwise lumpability fails (`{0}` and `{1}` have different successor views).  The reachable
information states `{0}`, `{0, 1}`, `{2, 3}` are closed under the update, and the two *different*
states `{0}` and `{0, 1}` share a view and also share a successor, so the view filter is exact on
what the inquiry can reach. -/

def sα : Fin 4 → Fin 3 := ![0, 0, 1, 2]
def sR (m m' : Fin 4) : Prop :=
  (m = 0 ∧ (m' = 2 ∨ m' = 3)) ∨ (m = 1 ∧ m' = 3) ∨ (m = 2 ∧ m' = 2) ∨ (m = 3 ∧ m' = 3)
def sObs (_ : Fin 4) (_ : Unit) : Prop := True

/-- The reachable information states. -/
def sReach : Set (Set (Fin 4)) := {{0}, {0, 1}, {2, 3}}

theorem s_update_0 : condUpdate sR sObs () {0} = {2, 3} := by
  ext m; fin_cases m <;> simp [condUpdate, restrict, post, sR, sObs]

theorem s_update_01 : condUpdate sR sObs () {0, 1} = {2, 3} := by
  ext m; fin_cases m <;> simp [condUpdate, restrict, post, sR, sObs]

theorem s_update_23 : condUpdate sR sObs () {2, 3} = {2, 3} := by
  ext m; fin_cases m <;> simp [condUpdate, restrict, post, sR, sObs]

theorem reachable_shared_view_exact :
    (∀ y, ∀ Γ ∈ sReach, condUpdate sR sObs y Γ ∈ sReach) ∧
      ({0} : Set (Fin 4)) ≠ {0, 1} ∧ sα '' ({0} : Set (Fin 4)) = sα '' {0, 1} ∧
      Resolves sReach (fun Γ => sα '' Γ) ((fun Γ => sα '' Γ) ∘ condUpdate sR sObs ()) ∧
      ¬ ∀ m ∈ (Set.univ : Set (Fin 4)), ∀ m' ∈ (Set.univ : Set (Fin 4)), sα m = sα m' →
        sα '' post (fun a b => sR a b ∧ sObs b ()) {m} =
          sα '' post (fun a b => sR a b ∧ sObs b ()) {m'} := by
  have hU : ∀ Γ ∈ sReach, condUpdate sR sObs () Γ = {2, 3} := by
    intro Γ hΓ
    simp only [sReach, Set.mem_insert_iff, Set.mem_singleton_iff] at hΓ
    rcases hΓ with rfl | rfl | rfl
    · exact s_update_0
    · exact s_update_01
    · exact s_update_23
  refine ⟨fun y Γ hΓ => ?_, ?_, ?_, fun Γ hΓ Γ' hΓ' _ => ?_, fun h => ?_⟩
  · cases y; rw [hU Γ hΓ]; simp [sReach]
  · intro h
    have : (1 : Fin 4) ∈ ({0} : Set (Fin 4)) := by rw [h]; simp
    simp at this
  · ext v; simp [sα]
  · simp only [Function.comp, hU Γ hΓ, hU Γ' hΓ']
  · have := h 0 trivial 1 trivial rfl
    have h2 : (1 : Fin 3) ∈ sα '' post (fun a b => sR a b ∧ sObs b ()) {0} :=
      ⟨2, ⟨0, rfl, Or.inl ⟨rfl, Or.inl rfl⟩, trivial⟩, rfl⟩
    rw [this] at h2
    obtain ⟨x, ⟨m, hm, hr, -⟩, hx⟩ := h2
    rw [Set.mem_singleton_iff] at hm; subst hm
    simp only [sR] at hr
    rcases hr with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact absurd hx (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)

/-! ## 2. Cost-to-arrive -/

section Cost

open scoped ENNReal

variable (J₀ : M → ℝ≥0∞) (w : M → M → ℝ≥0∞) (v : M → O → ℝ≥0∞) (y : ℕ → O)

/-- Accumulated cost of a trajectory up to time `k`: initial, transition and reading costs. -/
noncomputable def pathCost (x : ℕ → M) : ℕ → ℝ≥0∞
  | 0 => J₀ (x 0) + v (x 0) (y 0)
  | k + 1 => pathCost x k + w (x k) (x (k + 1)) + v (x (k + 1)) (y (k + 1))

/-- The dynamic-programming recursion for the minimum cost of arriving at each condition. -/
noncomputable def costToArrive : ℕ → M → ℝ≥0∞
  | 0, m => J₀ m + v m (y 0)
  | k + 1, m' => (⨅ m, costToArrive k m + w m m') + v m' (y (k + 1))

variable {J₀ w v y}

theorem pathCost_congr {x x' : ℕ → M} {k : ℕ} (h : ∀ i ≤ k, x i = x' i) :
    pathCost J₀ w v y x k = pathCost J₀ w v y x' k := by
  induction k with
  | zero => simp [pathCost, h 0 le_rfl]
  | succ k ih =>
    simp only [pathCost]
    rw [ih fun i hi => h i (Nat.le_succ_of_le hi), h k (Nat.le_succ k), h (k + 1) le_rfl]

/-- **Dynamic programming is exact.** -/
theorem costToArrive_eq_iInf (k : ℕ) (m : M) :
    costToArrive J₀ w v y k m = ⨅ (x : ℕ → M) (_ : x k = m), pathCost J₀ w v y x k := by
  induction k generalizing m with
  | zero =>
    apply le_antisymm
    · refine le_iInf₂ fun x hx => ?_
      show J₀ m + v m (y 0) ≤ J₀ (x 0) + v (x 0) (y 0)
      rw [hx]
    · exact (iInf_le _ (fun _ => m)).trans (iInf_le _ rfl)
  | succ k ih =>
    apply le_antisymm
    · refine le_iInf₂ fun x hx => ?_
      show (⨅ m', costToArrive J₀ w v y k m' + w m' m) + v m (y (k + 1)) ≤
        pathCost J₀ w v y x k + w (x k) (x (k + 1)) + v (x (k + 1)) (y (k + 1))
      rw [hx]
      calc (⨅ m', costToArrive J₀ w v y k m' + w m' m) + v m (y (k + 1))
          ≤ (costToArrive J₀ w v y k (x k) + w (x k) m) + v m (y (k + 1)) := by
            gcongr; exact iInf_le (fun m' => costToArrive J₀ w v y k m' + w m' m) (x k)
        _ ≤ (pathCost J₀ w v y x k + w (x k) m) + v m (y (k + 1)) := by
            gcongr
            rw [ih]
            exact (iInf_le _ x).trans (iInf_le (fun (_ : x k = x k) => pathCost J₀ w v y x k) rfl)
    · show (⨅ x, ⨅ (_ : x (k + 1) = m), pathCost J₀ w v y x (k + 1)) ≤
        (⨅ m', costToArrive J₀ w v y k m' + w m' m) + v m (y (k + 1))
      rw [ENNReal.iInf_add]
      refine le_iInf fun m₀ => ?_
      rw [ih m₀, ENNReal.iInf_add, ENNReal.iInf_add]
      refine le_iInf fun x => ?_
      rw [ENNReal.iInf_add, ENNReal.iInf_add]
      refine le_iInf fun hx => ?_
      let x' : ℕ → M := fun i => if i = k + 1 then m else x i
      have hx'k : x' (k + 1) = m := by simp [x']
      have hagree : ∀ i ≤ k, x' i = x i := fun i hi => by simp [x', show i ≠ k + 1 by omega]
      refine (iInf_le _ x').trans ((iInf_le _ hx'k).trans ?_)
      show pathCost J₀ w v y x' k + w (x' k) (x' (k + 1)) + v (x' (k + 1)) (y (k + 1)) ≤ _
      rw [pathCost_congr hagree, hagree k le_rfl, hx, hx'k]

/-- **Strict budgets are strict sublevel sets of the cost-to-arrive.** -/
theorem strict_budget_iff (k : ℕ) (m : M) (b : ℝ≥0∞) :
    costToArrive J₀ w v y k m < b ↔ ∃ x : ℕ → M, x k = m ∧ pathCost J₀ w v y x k < b := by
  rw [costToArrive_eq_iInf]
  simp only [iInf_lt_iff]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩⟩

end Cost

/-! ### The set-membership recursion is the `0/∞` shadow -/

section Shadow

open scoped ENNReal
open Classical

/-- `0` if the proposition holds, `∞` otherwise. -/
noncomputable def ind (p : Prop) : ℝ≥0∞ := if p then 0 else ⊤

theorem ind_eq_zero {p : Prop} : ind p = 0 ↔ p := by
  unfold ind; split_ifs with h <;> simp [h]

theorem ind_zero_or_top (p : Prop) : ind p = 0 ∨ ind p = ⊤ := by
  unfold ind; split_ifs <;> simp

variable (R : M → M → Prop) (Obs : M → O → Prop) (Γ₀ : Set M) (y : ℕ → O)

theorem indPath_zero_or_top (x : ℕ → M) (k : ℕ) :
    pathCost (fun m => ind (m ∈ Γ₀)) (fun a b => ind (R a b)) (fun m o => ind (Obs m o)) y x k = 0 ∨
      pathCost (fun m => ind (m ∈ Γ₀)) (fun a b => ind (R a b)) (fun m o => ind (Obs m o)) y x k
        = ⊤ := by
  induction k with
  | zero =>
    simp only [pathCost]
    rcases ind_zero_or_top (x 0 ∈ Γ₀) with h | h <;> rcases ind_zero_or_top (Obs (x 0) (y 0))
      with h' | h' <;> simp [h, h']
  | succ k ih =>
    simp only [pathCost]
    rcases ih with h | h <;> rcases ind_zero_or_top (R (x k) (x (k + 1))) with h1 | h1 <;>
      rcases ind_zero_or_top (Obs (x (k + 1)) (y (k + 1))) with h2 | h2 <;> simp [h, h1, h2]

theorem indPath_eq_zero_iff (x : ℕ → M) (k : ℕ) :
    pathCost (fun m => ind (m ∈ Γ₀)) (fun a b => ind (R a b)) (fun m o => ind (Obs m o)) y x k = 0 ↔
      x 0 ∈ Γ₀ ∧ (∀ i < k, R (x i) (x (i + 1))) ∧ (∀ i ≤ k, Obs (x i) (y i)) := by
  induction k with
  | zero =>
    simp only [pathCost, add_eq_zero, ind_eq_zero]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨h0, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun i hi => by rw [Nat.le_zero.1 hi]; exact h1⟩
    · rintro ⟨h0, -, h1⟩; exact ⟨h0, h1 0 le_rfl⟩
  | succ k ih =>
    simp only [pathCost, add_eq_zero, ind_eq_zero, ih]
    constructor
    · rintro ⟨⟨⟨h0, hR, hO⟩, hr⟩, ho⟩
      refine ⟨h0, fun i hi => ?_, fun i hi => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hR i hi
        · exact hr
      · rcases Nat.le_succ_iff.1 hi with hi | rfl
        · exact hO i hi
        · exact ho
    · rintro ⟨h0, hR, hO⟩
      exact ⟨⟨⟨h0, fun i hi => hR i (Nat.lt_succ_of_lt hi), fun i hi => hO i (Nat.le_succ_of_le hi)⟩,
        hR k (Nat.lt_succ_self k)⟩, hO (k + 1) le_rfl⟩

/-- **The set-membership filter is the strict unit-budget sublevel set of the `0/∞`
cost-to-arrive** (A06's `consistent_eq_filt`, reused). -/
theorem indicator_strict_sublevel_eq_filt (k : ℕ) :
    {m | costToArrive (fun m => ind (m ∈ Γ₀)) (fun a b => ind (R a b)) (fun m o => ind (Obs m o)) y
        k m < 1} = filt R Obs Γ₀ y k := by
  rw [← consistent_eq_filt]
  ext m
  simp only [Set.mem_ofPred_eq, strict_budget_iff]
  constructor
  · rintro ⟨x, hx, hlt⟩
    rcases indPath_zero_or_top R Obs Γ₀ y x k with h | h
    · obtain ⟨h0, hR, hO⟩ := (indPath_eq_zero_iff R Obs Γ₀ y x k).1 h
      exact ⟨x, h0, hR, hO, hx⟩
    · rw [h] at hlt; exact absurd hlt (by simp)
  · rintro ⟨x, h0, hR, hO, hx⟩
    exact ⟨x, hx, by rw [(indPath_eq_zero_iff R Obs Γ₀ y x k).2 ⟨h0, hR, hO⟩]; simp⟩

end Shadow

/-! ## 3. When the sublevel set suffices: ellipsoids with known shape -/

section Ellipsoid

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The set `{ξ | Q (ξ - c) + d ≤ 1}`. -/
def ell (Q : E → ℝ) (c : E) (d : ℝ) : Set E := {ξ | Q (ξ - c) + d ≤ 1}

variable {Q : E → ℝ}

theorem Q_zero (hhom : ∀ (t : ℝ) v, Q (t • v) = t ^ 2 * Q v) : Q 0 = 0 := by
  have := hhom 0 0; simpa using this

theorem Q_neg (hhom : ∀ (t : ℝ) v, Q (t • v) = t ^ 2 * Q v) (v : E) : Q (-v) = Q v := by
  have := hhom (-1) v; simpa using this

/-- **A known positive-definite shape lets the set determine its centre, and (in a nontrivial
space) its offset.** -/
theorem ellipsoid_determines (hpos : ∀ v, v ≠ 0 → 0 < Q v)
    (hhom : ∀ (t : ℝ) v, Q (t • v) = t ^ 2 * Q v) {c c' : E} {d d' : ℝ} (hd : d ≤ 1)
    (hd' : d' ≤ 1) (h : ell Q c d = ell Q c' d') :
    c = c' ∧ ((∃ v : E, v ≠ 0) → d = d') := by
  have sym : ∀ {c : E} {d : ℝ} {ξ : E}, ξ ∈ ell Q c d → (2 : ℝ) • c - ξ ∈ ell Q c d := by
    intro c d ξ hξ
    simp only [ell, Set.mem_ofPred_eq] at hξ ⊢
    have : (2 : ℝ) • c - ξ - c = -(ξ - c) := by rw [two_smul]; abel
    rwa [this, Q_neg hhom]
  have hc : c ∈ ell Q c d := by simp [ell, Q_zero hhom, hd]
  have hcen : c = c' := by
    by_contra hne
    set δ := c' - c with hδ
    have hδ0 : δ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    -- translation invariance: ξ ∈ S → ξ - 2δ ∈ S
    have shift : ∀ ξ ∈ ell Q c d, ξ - (2 : ℝ) • δ ∈ ell Q c d := by
      intro ξ hξ
      have h1 : (2 : ℝ) • c' - ξ ∈ ell Q c d := by rw [h] at hξ ⊢; exact sym hξ
      have h2 := sym h1
      have : (2 : ℝ) • c - ((2 : ℝ) • c' - ξ) = ξ - (2 : ℝ) • δ := by
        rw [hδ, smul_sub]; abel
      rwa [this] at h2
    have iter : ∀ n : ℕ, c - ((2 : ℝ) * n) • δ ∈ ell Q c d := by
      intro n
      induction n with
      | zero => simpa using hc
      | succ n ih =>
        have := shift _ ih
        have e : c - ((2 : ℝ) * n) • δ - (2 : ℝ) • δ = c - ((2 : ℝ) * (n + 1 : ℕ)) • δ := by
          push_cast; rw [mul_add, add_smul, mul_one]; abel
        rwa [e] at this
    have hQδ := hpos δ hδ0
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 - d) / (4 * Q δ))
    have hmem := iter n
    simp only [ell, Set.mem_ofPred_eq] at hmem
    have e : c - ((2 : ℝ) * n) • δ - c = (-(2 : ℝ) * n) • δ := by
      rw [neg_mul, neg_smul]; abel
    rw [e, hhom] at hmem
    have hn' : 1 - d < 4 * Q δ * n := by
      rwa [div_lt_iff₀ (by positivity), mul_comm] at hn
    have hn1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
        nlinarith
    nlinarith
  refine ⟨hcen, fun ⟨v, hv⟩ => ?_⟩
  subst hcen
  have hQv := hpos v hv
  -- the boundary point `c + t v` with `t² Q v = 1 - d` lies in the first set
  have bound : ∀ {d₁ d₂ : ℝ}, d₁ ≤ 1 → ell Q c d₁ = ell Q c d₂ → d₂ ≤ d₁ := by
    intro d₁ d₂ hd₁ he
    set t := Real.sqrt ((1 - d₁) / Q v)
    have ht : t ^ 2 = (1 - d₁) / Q v := Real.sq_sqrt (div_nonneg (by linarith) hQv.le)
    have hmem : c + t • v ∈ ell Q c d₁ := by
      simp only [ell, Set.mem_ofPred_eq, add_sub_cancel_left, hhom, ht]
      rw [div_mul_cancel₀ _ hQv.ne']; linarith
    rw [he] at hmem
    simp only [ell, Set.mem_ofPred_eq, add_sub_cancel_left, hhom, ht] at hmem
    rw [div_mul_cancel₀ _ hQv.ne'] at hmem
    linarith
  exact le_antisymm (bound hd' h.symm) (bound hd h)

/-- **In a zero-dimensional space the offset is invisible.** -/
theorem ellipsoid_offset_invisible [Subsingleton E] (hhom : ∀ (t : ℝ) v, Q (t • v) = t ^ 2 * Q v)
    (c : E) {d d' : ℝ} (hd : d ≤ 1) (hd' : d' ≤ 1) : ell Q c d = ell Q c d' := by
  ext ξ
  simp only [ell, Set.mem_ofPred_eq, Subsingleton.elim (ξ - c) 0, Q_zero hhom, zero_add]
  exact ⟨fun _ => hd', fun _ => hd⟩

end Ellipsoid

/-! ## 4. Forward sufficiency is not sufficiency for the past

The compatible current set is sufficient for every *future* filtered set (`filt_future_eq`).  It
need not determine which *initial* conditions remain compatible: merging dynamics erase the past
(`merge_loses_past`).  With deterministic dynamics that are injective, the current set together with
the known model does recover the compatible past (`past_eq_preimage_of_injective`).  What a summary
must retain therefore depends on whether the inquiry will ask as-of or revision questions — a
connection to A10. -/

section Past

variable (R : M → M → Prop) (Obs : M → O → Prop)

/-- Initial conditions that begin some compatible history up to time `k`. -/
def pastCompat (Γ₀ : Set M) (y : ℕ → O) (k : ℕ) : Set M :=
  {m₀ | ∃ x : ℕ → M, x 0 = m₀ ∧ x 0 ∈ Γ₀ ∧ (∀ i < k, R (x i) (x (i + 1))) ∧
    ∀ i ≤ k, Obs (x i) (y i)}

/-- **The current set is sufficient for the future.** -/
theorem filt_future_eq {Γ₀ Γ₀' : Set M} {y : ℕ → O} {k : ℕ}
    (h : filt R Obs Γ₀ y k = filt R Obs Γ₀' y k) : ∀ j, filt R Obs Γ₀ y (k + j) = filt R Obs Γ₀' y (k + j) := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih => rw [← Nat.add_assoc]; show restrict (post R (filt R Obs Γ₀ y (k + j))) _ = _; rw [ih]; rfl

/-- **Merging dynamics: same present and same future, different past.** -/
theorem merge_loses_past :
    let R : Bool → Bool → Prop := fun _ m' => m' = false
    let Obs : Bool → Unit → Prop := fun _ _ => True
    filt R Obs Set.univ (fun _ => ()) 1 = filt R Obs {false} (fun _ => ()) 1 ∧
      pastCompat R Obs Set.univ (fun _ => ()) 1 ≠ pastCompat R Obs {false} (fun _ => ()) 1 := by
  intro R Obs
  refine ⟨?_, fun h => ?_⟩
  · ext m
    simp only [filt, restrict, post, Set.mem_ofPred_eq, Set.mem_univ, Set.mem_singleton_iff, R, Obs,
      and_true, true_and]
    constructor
    · rintro ⟨_, rfl⟩; exact ⟨false, rfl, rfl⟩
    · rintro ⟨_, -, rfl⟩; exact ⟨false, rfl⟩
  · have ht : true ∈ pastCompat R Obs Set.univ (fun _ => ()) 1 :=
      ⟨fun i => if i = 0 then true else false, rfl, trivial,
        fun i hi => by simp [R, show i = 0 by omega], fun _ _ => trivial⟩
    rw [h] at ht
    obtain ⟨x, hx0, hΓ, -, -⟩ := ht
    rw [hx0] at hΓ
    exact absurd hΓ (by simp)

/-- **Deterministic injective dynamics: the present set recovers the compatible past.** -/
theorem past_eq_preimage_of_injective (f : M → M) (hf : Function.Injective f) (Γ₀ : Set M)
    (y : ℕ → O) (k : ℕ) :
    pastCompat (fun m m' => m' = f m) Obs Γ₀ y k =
      {m₀ | f^[k] m₀ ∈ filt (fun m m' => m' = f m) Obs Γ₀ y k} := by
  rw [← consistent_eq_filt]
  have traj : ∀ (x : ℕ → M) (k : ℕ), (∀ i < k, x (i + 1) = f (x i)) → ∀ i ≤ k, x i = f^[i] (x 0) := by
    intro x k hx i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [hx i (by omega), ih (by omega), Function.iterate_succ_apply']
  ext m₀
  constructor
  · rintro ⟨x, hx0, hΓ, hR, hO⟩
    refine ⟨x, hΓ, hR, hO, ?_⟩
    rw [traj x k hR k le_rfl, hx0]
  · rintro ⟨x, hΓ, hR, hO, hxk⟩
    have hx0 : x 0 = m₀ := by
      have := traj x k hR k le_rfl
      rw [this] at hxk
      exact (Function.Injective.iterate hf k) hxk
    exact ⟨x, hx0, hΓ, hR, hO⟩

end Past

end B3A09.InformationStates
