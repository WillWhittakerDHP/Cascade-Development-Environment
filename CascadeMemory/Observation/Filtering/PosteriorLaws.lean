import Cascade.Answer.Field
import CascadeMemory.Observation.Filtering.BayesSupport

/-!
# When filtered weights are a posterior, and what a support leaves out

With normalized weights the factorized joint law of states and readings is a law (`sum_pathLaw`), and the filtered
weight of a state is the joint weight of the readings with the paths that end there (`bayes_eq_sum_paths`).  The weights
that an unnormalized likelihood gives need not be the posteriors of any joint law with the same prior
(`unnormalized_likelihood_no_law`).

Under a fair prior, a copied report and an independent one with the same law leave the same support, and two positive
reports give the posteriors `9/10` and `81/82` (`copy_vs_independent_posterior`).  The posterior does not determine the
posterior after one source is withdrawn or corrected (`source_revision_not_from_posterior`).

Passing from a family with at least two cases to a nonempty one turns no underdetermined question into a determined
one iff no case is dropped (`never_settles_iff_subset`).  For an update of weights that is the condition that the
likelihood vanishes at no possible case (`update_never_settles_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Filtering

open Cascade.Answer
open Function (support)
open scoped NNReal BigOperators

variable {M O : Type} [Fintype M]

/-- Weights divided by their total.  Zero total weight, the inconsistent record, gives the zero function and no
posterior. -/
noncomputable def normalized (p : M → ℝ≥0) (m : M) : ℝ≥0 := p m / ∑ m', p m'

omit [Fintype M] in
/-- The factorized joint weight of a state path and its readings: Markov steps, and each reading depending on the
rest only through the state it reads. -/
def pathLaw (T : M → M → ℝ≥0) (L : M → O → ℝ≥0) (p₀ : M → ℝ≥0) {k : ℕ}
    (x : Fin (k + 1) → M) (y : Fin (k + 1) → O) : ℝ≥0 :=
  p₀ (x 0) * L (x 0) (y 0) * ∏ i : Fin k, T (x i.castSucc) (x i.succ) * L (x i.succ) (y i.succ)

omit [Fintype M] in
theorem pathLaw_snoc (T : M → M → ℝ≥0) (L : M → O → ℝ≥0) (p₀ : M → ℝ≥0) {k : ℕ}
    (x : Fin (k + 1) → M) (m : M) (y : Fin (k + 1) → O) (o : O) :
    pathLaw T L p₀ (Fin.snoc x m : Fin (k + 2) → M) (Fin.snoc y o : Fin (k + 2) → O) =
      pathLaw T L p₀ x y * (T (x (Fin.last k)) m * L m o) := by
  have h0 : (0 : Fin (k + 2)) = Fin.castSucc 0 := rfl
  simp only [pathLaw, Fin.prod_univ_castSucc (n := k), Fin.succ_last, Fin.snoc_last, ← Fin.castSucc_succ, h0,
    Fin.snoc_castSucc, mul_assoc]

theorem bayes_eq_sum_paths [DecidableEq M] (T : M → M → ℝ≥0) (L : M → O → ℝ≥0) (p₀ : M → ℝ≥0) (y : ℕ → O) (k : ℕ)
    (m : M) :
    bayes T L p₀ y k m =
      ∑ x : Fin (k + 1) → M with x (Fin.last k) = m, pathLaw T L p₀ x (fun i => y i) := by
  induction k generalizing m with
  | zero =>
    rw [Finset.sum_filter, ← (Equiv.funUnique (Fin 1) M).symm.sum_comp]
    simp [pathLaw, bayes, update]
  | succ k ih =>
    have hy : (fun i : Fin (k + 2) => y i) = Fin.snoc (fun i : Fin (k + 1) => y i) (y (k + 1)) := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [Finset.sum_filter, ← (Fin.snocEquiv fun _ : Fin (k + 2) => M).sum_comp, Fintype.sum_prod_type, hy]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_last, pathLaw_snoc]
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]
    simp only [bayes, update, predict, ih, if_true, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by simp [mul_assoc]

theorem sum_pathLaw [Fintype O] (T : M → M → ℝ≥0) (L : M → O → ℝ≥0) (p₀ : M → ℝ≥0)
    (hp : ∑ m, p₀ m = 1) (hT : ∀ m, ∑ m', T m m' = 1) (hL : ∀ m, ∑ o, L m o = 1) (k : ℕ) :
    ∑ y : Fin (k + 1) → O, ∑ x : Fin (k + 1) → M, pathLaw T L p₀ x y = 1 := by
  induction k with
  | zero =>
    rw [Finset.sum_comm, ← (Equiv.funUnique (Fin 1) M).symm.sum_comp]
    simp_rw [← (Equiv.funUnique (Fin 1) O).symm.sum_comp]
    simp [pathLaw, ← Finset.mul_sum, hL, hp]
  | succ k ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (k + 2) => O).sum_comp, Fintype.sum_prod_type_right, ← ih]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [← (Fin.snocEquiv fun _ : Fin (k + 2) => M).sum_comp, Fintype.sum_prod_type_right]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, pathLaw_snoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hL, hT]

/-- The likelihood `1` at `true` and `1/2` at `false`, whatever is read. -/
noncomputable def lopsided (m _ : Bool) : ℝ≥0 := if m then 1 else 1 / 2

theorem unnormalized_likelihood_no_law :
    ¬ ∃ J : Bool → Bool → ℝ≥0, (∀ m, ∑ o, J m o = 1 / 2) ∧
      ∀ m o, J m o = normalized (update lopsided o fun _ => 1 / 2) m * ∑ m', J m' o := by
  rintro ⟨J, hp, hJ⟩
  have h1 := hp true
  have h2 := hp false
  have h3 := hJ true true
  have h4 := hJ true false
  simp only [normalized, update, lopsided, Fintype.sum_bool, ← NNReal.coe_inj] at h1 h2 h3 h4
  push_cast at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  linarith

/-! ## Copies and sources -/

/-- A report on a two-valued question, correct with probability `9/10`. -/
noncomputable def report (m r : Bool) : ℝ≥0 := if r = m then 9 / 10 else 1 / 10

/-- Fair prior and two reports: the second repeats the first, or is another reading independent of it given `m`. -/
noncomputable def twoReports (copy : Bool) (m r r' : Bool) : ℝ≥0 :=
  1 / 2 * report m r * if copy then (if r' = r then 1 else 0) else report m r'

theorem copy_vs_independent_posterior :
    (∀ c m r', ∑ r, twoReports c m r r' = 1 / 2 * report m r') ∧
    (∀ c, support (fun m => twoReports c m true true) = Set.univ) ∧
    (fun m => twoReports true m true true) = update report true (fun _ => 1 / 2) ∧
    (fun m => twoReports false m true true) = update report true (update report true fun _ => 1 / 2) ∧
    normalized (fun m => twoReports true m true true) true = 9 / 10 ∧
    normalized (fun m => twoReports false m true true) true = 81 / 82 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c m r'
    rw [← NNReal.coe_inj]
    cases c <;> cases m <;> cases r' <;> norm_num [twoReports, report]
  · intro c; ext m; cases c <;> cases m <;> norm_num [support, twoReports, report]
  · funext m; simp [twoReports, update]
  · funext m; simp [twoReports, update]
  all_goals rw [← NNReal.coe_inj]; norm_num [normalized, twoReports, report]

/-- Weights from two independent sources under a fair prior, where `none` is a source that is silent or withdrawn. -/
noncomputable def fromSources (s : Bool → Option Bool) (m : Bool) : ℝ≥0 := ∏ i, (s i).elim 1 (report m)

theorem source_revision_not_from_posterior (r : Option Bool) :
    ¬ ∃ F : (Bool → ℝ≥0) → Bool → ℝ≥0, ∀ s,
      normalized (fromSources (Function.update s true r)) = F (normalized (fromSources s)) := by
  rintro ⟨F, hF⟩
  have h1 := hF fun i => if i then some true else none
  have h2 := hF fun i => if i then none else some true
  have h : fromSources (fun i => if i then some true else none) =
      fromSources (fun i => if i then none else some true) := by
    funext m; simp [fromSources, mul_comm]
  rw [h, ← h2] at h1
  have := congrFun h1 true
  rw [← NNReal.coe_inj] at this
  rcases r with _ | _ | _ <;> norm_num [normalized, fromSources, report] at this

/-! ## Grades and underdetermination -/

omit [Fintype M] in
theorem never_settles_iff_subset {Γ Γ' : Set M} (h : Γ.Nontrivial) (h' : Γ'.Nonempty) :
    (∀ (q : M → Prop) (a : Prop), Field.Underdetermined Γ q → ¬ Field.Determined Γ' q a) ↔ Γ ⊆ Γ' := by
  constructor
  · intro H m hm
    by_contra hn
    obtain ⟨m', hm', hne⟩ := h.exists_ne m
    exact H (· = m) False ⟨m, hm, m', hm', by simp [hne]⟩
      ⟨h', fun x hx => eq_false fun hx' => hn (hx' ▸ hx)⟩
  · rintro H q a ⟨m, hm, m', hm', hne⟩ ⟨-, hd⟩
    exact hne ((hd m (H hm)).trans (hd m' (H hm')).symm)

omit [Fintype M] in
theorem update_never_settles_iff (L : M → O → ℝ≥0) (y : O) {p : M → ℝ≥0} (h : (support p).Nontrivial)
    (h' : (support (update L y p)).Nonempty) :
    (∀ (q : M → Prop) (a : Prop), Field.Underdetermined (support p) q →
      ¬ Field.Determined (support (update L y p)) q a) ↔ ∀ m ∈ support p, L m y ≠ 0 := by
  rw [never_settles_iff_subset h h', supp_update]
  exact ⟨fun H m hm => (H hm).2, fun H m hm => ⟨hm, H m hm⟩⟩

end Cascade.Observation.Filtering
