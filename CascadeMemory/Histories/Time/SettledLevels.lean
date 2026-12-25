import CascadeMemory.Assembly.Ports.UnilateralContacts
import CascadeMemory.Histories.Time.ResponseRates

/-!
# Levels settled by a load, and which constitutions can follow the same load

A constitution `b` responds to the level `s` by `F b s`, an increasing bijection of the line, and the level settles
where the response equals the load.  So the level at the load `u` is `(F b).symm u`, and the values are pairs `(b, u)`
as in `ResponseRates.lean`.  Along a segment the constitution is kept, the load changes at most at the rate `Λ` and the
level at most at the rate `ρ` (`ratedLaw`).  The operation `o` changes the constitution `b` to `upd o b` and keeps the
load, and the level settles anew (`editKeepingLoad`).

* Every load that changes at most at the rate `Λ > 0` gives a level that changes at most at the rate `ρ` exactly when
  `Λ * (t - s) ≤ ρ * (F t - F s)` for `s ≤ t` (`settled_rate_iff`).
* Let `g` read the constitution, and let each value that `g` takes be taken at a constitution with this property.  Every
  history can be repeated, with its loads and its readings of `g` at every instant, from every start with the same load
  and the same reading exactly when all constitutions have the property and the reading before an operation determines
  the one after it (`hist_replay_load_iff`).
* Consider the operations between levels at most `θ`.  If one is possible from some such level, it is from every such
  level of the same constitution, exactly when no operation lowers the response at `θ` (`stepLifts_upper_iff`).  Between
  levels at least `θ` the condition is that none raises it (`stepLifts_lower_iff`).
* One-sided contacts with stiffnesses `k i ≥ 0` and gaps `g i`, which together respond by `pooled k g`, beside a linear
  member with stiffness `C > 0` (`unilateral`), have the property for `ρ ≥ 0` exactly when `Λ ≤ ρ * C`
  (`unilateral_rate_iff`).  Two such responses are equal exactly when the linear members have the same stiffness and the
  contacts the same total stiffness at each gap (`unilateral_eq_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set
open Assembly.Ports (pooled pooled_ext_iff contactLoad_of_ge)

variable {B O K : Type*} {Λ ρ θ : ℝ}

theorem symm_rate_iff (F : ℝ ≃o ℝ) : (∀ s t, s ≤ t → Λ * |F.symm t - F.symm s| ≤ ρ * (t - s)) ↔
    ∀ s t, s ≤ t → Λ * (t - s) ≤ ρ * (F t - F s) := by
  constructor
  · intro H s t hst
    have := H _ _ (F.monotone hst)
    rwa [F.symm_apply_apply, F.symm_apply_apply, abs_of_nonneg (sub_nonneg.2 hst)] at this
  · intro H s t hst
    have h := F.symm.monotone hst
    have := H _ _ h
    rwa [F.apply_symm_apply, F.apply_symm_apply, ← abs_of_nonneg (sub_nonneg.2 h)] at this

theorem settled_rate_iff (F : ℝ ≃o ℝ) (hΛ : 0 < Λ) :
    (∀ a c u, a ≤ c → (rateAtMost Λ).Adm a c u → (rateAtMost ρ).Adm a c fun t => F.symm (u t)) ↔
      ∀ s t, s ≤ t → Λ * (t - s) ≤ ρ * (F t - F s) := by
  rcases lt_or_ge ρ 0 with hρ | hρ
  · refine ⟨fun H => ?_, fun H => ?_⟩
    · have := rate_adm_iff.1 (H 0 1 (fun _ => 0) zero_le_one (rate_adm_iff.2 fun s _ t _ hst => by
        simpa using mul_nonneg hΛ.le (sub_nonneg.2 hst))) 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
      simp only [sub_self, abs_zero, sub_zero, mul_one] at this
      exact absurd hρ this.not_gt
    · nlinarith [H 0 1 zero_le_one, F.strictMono (zero_lt_one (α := ℝ))]
  have key := rate_on_iff (S := univ) (f := F.symm) (neg_le_self hΛ.le) hρ
  rw [abs_neg, max_self, abs_of_pos hΛ] at key
  simp only [mem_univ, implies_true, subset_univ, true_imp_iff] at key
  exact key.trans (symm_rate_iff F)

section System
variable {F : B → ℝ ≃o ℝ} {upd : O → B → B} {o : O}

theorem hist_replay_load_iff {g : B → K} (hΛ : 0 < Λ)
    (hg : ∀ b, ∃ b₀, g b₀ = g b ∧ ∀ s t, s ≤ t → Λ * (t - s) ≤ ρ * (F b₀ t - F b₀ s)) :
    let π (x : B × ℝ) : K × ℝ := (g x.1, x.2)
    let D := ratedLaw (loadLaw (-Λ) Λ) (fun _ => True) (fun b u => (F b).symm u) ρ
    let Ev := editKeepingLoad (fun _ : B × ℝ => True) fun o b b' => b' = upd o b
    (∀ (a c : ℝ) (x y : B × ℝ) (h : Hist D Ev a c x y) (x' : B × ℝ), π x' = π x →
      ∃ y', ∃ h' : Hist D Ev a c x' y',
        h'.stepList.map (Step.map π) = h.stepList.map (Step.map π) ∧
        (∀ t k, (∃ v, h'.Visits t v ∧ π v = k) ↔ ∃ v, h.Visits t v ∧ π v = k) ∧ π y' = π y) ↔
      (∀ b s t, s ≤ t → Λ * (t - s) ≤ ρ * (F b t - F b s)) ∧
        ∀ o b b', g b = g b' → g (upd o b) = g (upd o b') := by
  intro π D Ev
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b⟩⟩
  · exact iff_of_true (fun _ _ x => hB.elim x.1) ⟨fun b => hB.elim b, fun _ b => hB.elim b⟩
  have hρ : 0 ≤ ρ := by
    obtain ⟨b₀, -, h⟩ := hg b
    by_contra! hρ
    nlinarith [h 0 1 zero_le_one, (F b₀).strictMono (zero_lt_one (α := ℝ))]
  have hm : max |-Λ| |Λ| = Λ := by rw [abs_neg, max_self, abs_of_pos hΛ]
  have key := hist_replay_rate_iff (C := fun _ => True) (R := fun o b b' => b' = upd o b)
    (f := fun b u => (F b).symm u) (k := g) (neg_le_self hΛ.le) hρ (fun _ _ _ _ _ => trivial) fun b =>
      (hg b).imp fun b₀ h => ⟨h.1, fun s t hst _ => hm.symm ▸ (symm_rate_iff (F b₀)).2 h.2 s t hst⟩
  simp only [hm, implies_true, true_imp_iff, symm_rate_iff] at key
  refine key.trans (and_congr_right' (forall_congr' fun o => ⟨fun H b b' h => ?_, ?_⟩))
  · obtain ⟨_, rfl, h'⟩ := H b _ rfl ⟨0, trivial, trivial⟩ b' h.symm
    exact h'.symm
  · rintro H b _ rfl - b' h
    exact ⟨_, rfl, H _ _ h⟩

theorem stepLifts_load_le_iff {U : Type*} [LinearOrder U] {m : B → U} :
    StepLifts (fun x => x.2 ≤ m x.1) (editKeepingLoad (fun x => x.2 ≤ m x.1) (fun o b b' => b' = upd o b) o) Prod.fst ↔
      ∀ b, m b ≤ m (upd o b) := by
  constructor
  · intro H b
    obtain ⟨⟨_, _⟩, ⟨-, hy, rfl, rfl⟩, -⟩ := H (x := (b, min (m b) (m (upd o b))))
      (y := (upd o b, min (m b) (m (upd o b)))) ⟨min_le_left _ _, min_le_right _ _, rfl, rfl⟩ (b, m b) le_rfl rfl
    exact hy
  · rintro H ⟨b, _⟩ ⟨_, _⟩ ⟨-, -, rfl, -⟩ ⟨_, u⟩ hx rfl
    exact ⟨(upd o _, u), ⟨hx, hx.trans (H _), rfl, rfl⟩, hx.trans (H _), rfl⟩

theorem stepLifts_upper_iff :
    StepLifts (fun x => (F x.1).symm x.2 ≤ θ)
        (editKeepingLoad (fun x => (F x.1).symm x.2 ≤ θ) (fun o b b' => b' = upd o b) o) Prod.fst ↔
      ∀ b, F b θ ≤ F (upd o b) θ := by
  simp only [OrderIso.symm_apply_le]
  exact stepLifts_load_le_iff (m := fun b => F b θ)

theorem stepLifts_lower_iff :
    StepLifts (fun x => θ ≤ (F x.1).symm x.2)
        (editKeepingLoad (fun x => θ ≤ (F x.1).symm x.2) (fun o b b' => b' = upd o b) o) Prod.fst ↔
      ∀ b, F (upd o b) θ ≤ F b θ := by
  simp only [OrderIso.le_symm_apply]
  exact stepLifts_load_le_iff (U := ℝᵒᵈ) (m := fun b => F b θ)

end System

section Unilateral
variable {ι : Type*} [Fintype ι] {C : ℝ} {k : ι → ℝ}

theorem unilateral_slope (hk : ∀ i, 0 ≤ k i) (g : ι → ℝ) {s t : ℝ} (hst : s ≤ t) :
    C * (t - s) ≤ (C * t + pooled k g t) - (C * s + pooled k g s) := by
  have : pooled k g s ≤ pooled k g t := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right hst _) le_rfl) (hk i)
  linarith

/-- A linear member of stiffness `C` beside members that respond only above their gaps `g i`, with stiffness `k i`. -/
noncomputable def unilateral (hC : 0 < C) (hk : ∀ i, 0 ≤ k i) (g : ι → ℝ) : ℝ ≃o ℝ :=
  have h : Feedback.Balance.SlopeAgg (fun s => C * s + pooled k g s) C :=
    ⟨hC, by unfold pooled Assembly.Ports.contactLoad; fun_prop, fun _ _ => unilateral_slope hk g⟩
  h.strictMono.orderIsoOfSurjective _ h.surjective

theorem unilateral_apply (hC : 0 < C) (hk : ∀ i, 0 ≤ k i) (g : ι → ℝ) (s : ℝ) :
    unilateral hC hk g s = C * s + pooled k g s := rfl

theorem unilateral_eq_iff {κ : Type*} [Fintype κ] {C' : ℝ} {k' : κ → ℝ} (hC : 0 < C) (hk : ∀ i, 0 ≤ k i)
    (g : ι → ℝ) (hC' : 0 < C') (hk' : ∀ j, 0 ≤ k' j)
    (g' : κ → ℝ) : unilateral hC hk g = unilateral hC' hk' g' ↔
      C = C' ∧ ∀ r, ∑ i with g i = r, k i = ∑ j with g' j = r, k' j := by
  rw [← pooled_ext_iff]
  constructor
  · intro h
    have h s : C * s + pooled k g s = C' * s + pooled k' g' s := DFunLike.congr_fun h s
    obtain ⟨m, hm⟩ := ((finite_range g).union (finite_range g')).bddBelow
    have hs : min m (-1) < 0 := (min_le_right _ _).trans_lt (by norm_num)
    have e := h (min m (-1))
    rw [pooled, pooled, Finset.sum_eq_zero fun i _ => contactLoad_of_ge ((min_le_left _ _).trans (hm (.inl ⟨i, rfl⟩))),
      Finset.sum_eq_zero fun j _ => contactLoad_of_ge ((min_le_left _ _).trans (hm (.inr ⟨j, rfl⟩))), add_zero,
      add_zero] at e
    obtain rfl := mul_right_cancel₀ hs.ne e
    exact ⟨rfl, funext fun s => add_left_cancel (h s)⟩
  · rintro ⟨rfl, h⟩
    exact DFunLike.ext _ _ fun s => by rw [unilateral_apply, unilateral_apply, h]

theorem unilateral_rate_iff (hC : 0 < C) (hk : ∀ i, 0 ≤ k i) (g : ι → ℝ) (hρ : 0 ≤ ρ) :
    (∀ s t, s ≤ t → Λ * (t - s) ≤ ρ * (unilateral hC hk g t - unilateral hC hk g s)) ↔ Λ ≤ ρ * C := by
  constructor
  · intro H
    obtain ⟨m, hm⟩ := (finite_range g).bddBelow
    have hz s (hs : s ≤ m) : unilateral hC hk g s = C * s := by
      rw [unilateral_apply, add_eq_left]
      exact Finset.sum_eq_zero fun i _ => contactLoad_of_ge (hs.trans (hm ⟨i, rfl⟩))
    have := H (m - 1) m (by linarith)
    rw [hz _ le_rfl, hz _ (by linarith)] at this
    linarith
  · intro H s t hst
    exact (mul_le_mul_of_nonneg_right H (sub_nonneg.2 hst)).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (unilateral_slope hk g hst) hρ))

end Unilateral

end Cascade.Histories.Time
