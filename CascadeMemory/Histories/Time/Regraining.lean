import CascadeMemory.Form.Splits.FiniteChanges
import CascadeMemory.Histories.RunGrouping.Windows
import CascadeMemory.Histories.Time.Durations
import Mathlib.MeasureTheory.Measure.Basic

/-!
# Changes of time resolution

Merging each `k` consecutive occasions into one by a rule (`regrain`), for `k ≥ 2` and at least two merged occasions,
the durations before determine those after only if the rule is constant (`regrained_profile_determined_iff`).  A window
merged into a single occasion needs only a rule that ignores order (`regrained_profile_determined_one_iff`), and for
`k = 1` any rule will do (`regrained_profile_determined_single`).

Let a monotone `φ` send each time to the coarse time it falls in, coarse times being of any lengths, and let each coarse
time where the condition holds, or fails, contain a fine one where it does.  Then there are at most as many episodes as
before (`encard_runs_regrain_le`), and there may be fewer (`regrain_fewer_episodes`).  `episodes` counts the runs that
meet the window, one under way at its first occasion included (`episodes_eq_encard_runs`).

If the gaps `g i` between the episodes that make up `F` are filled, the durations of the gaps add to the time in the
condition (`measure_fill_gaps`), so if that time is finite, all durations are kept exactly when every filled gap has
zero duration (`fill_gaps_keeps_iff`).  With `n` filled gaps of duration at most `d` the time in the condition within
any window grows by at most `n * d` (`measure_fill_gaps_le`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.Durations

open Set RunGrouping

/-- The window of `m` occasions obtained from `m * k` by reading each block of `k` consecutive ones by the rule `f`. -/
def regrain {V V' : Type} {m k : ℕ} (f : (Fin k → V) → V') (x : Fin (m * k) → V) (i : Fin m) : V' :=
  f fun j => x (finProdFinEquiv (i, j))

theorem regrained_profile_determined_iff {V V' : Type} [DecidableEq V] [DecidableEq V'] {m k : ℕ} (hm : 2 ≤ m)
    (hk : 2 ≤ k) (f : (Fin k → V) → V') :
    (∀ x y : Fin (m * k) → V, profile x = profile y → profile (regrain f x) = profile (regrain f y)) ↔
      ∀ u v, f u = f v := by
  refine ⟨fun H => ?_, fun h x y _ => by rw [show regrain f x = regrain f y from funext fun i => h _ _]⟩
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi : i₁ ≠ i₀ := by simp [i₀, i₁]
  -- Two blocks with `a, a` and `b, b` at the places `p, q` can be rearranged into two with `a, b`.
  have key : ∀ (u : Fin k → V) (p q : Fin k), p ≠ q → ∀ a b, let w a b := Function.update (Function.update u p a) q b
      f (w a a) = f (w a b) ∧ f (w b b) = f (w a b) := by
    intro u p q hpq a b w
    let x : Fin (m * k) → V := fun l =>
      if (finProdFinEquiv.symm l).1 = i₀ then w a a (finProdFinEquiv.symm l).2 else w b b (finProdFinEquiv.symm l).2
    let σ := Equiv.swap (finProdFinEquiv (i₀, q)) (finProdFinEquiv (i₁, p))
    have hv : ∀ i j, x (finProdFinEquiv (i, j)) = if i = i₀ then w a a j else w b b j := fun i j => by
      simp only [x, Equiv.symm_apply_apply]
    have hx : ∀ i, regrain f x i = if i = i₀ then f (w a a) else f (w b b) := fun i => by
      simp only [regrain, hv]
      split_ifs <;> rfl
    have hy : ∀ i, regrain f (x ∘ σ) i = if i = i₀ ∨ i = i₁ then f (w a b) else f (w b b) := by
      intro i
      have e : ∀ j, (x ∘ σ) (finProdFinEquiv (i, j)) =
          if i = i₀ ∧ j = q then b else if i = i₁ ∧ j = p then a else x (finProdFinEquiv (i, j)) := fun j => by
        simp only [Function.comp, σ, Equiv.swap_apply_def, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
        split_ifs <;> simp [hv, w, hi, hpq]
      simp only [regrain, e]
      split_ifs with h
      · refine congrArg f (funext fun j => ?_)
        rcases h with rfl | rfl
        · by_cases hq : j = q <;> simp [hv, w, hq, hi.symm]
        · by_cases hp : j = p
          · subst hp; simp [w, hi, hpq]
          · by_cases hq : j = q <;> simp [hv, w, hq, hp, hi, hpq.symm]
      · push Not at h
        exact congrArg f (funext fun j => by simp [hv, h.1, h.2])
    have hc := congrFun (H _ _ (profile_perm x σ)) (f (w a b))
    simp only [profile, timeIn, Fintype.card_subtype, hx, hy] at hc
    have he := Finset.eq_of_subset_of_card_le (fun i hi' => ?_) hc.le
    · have h0 := Finset.ext_iff.1 he i₀
      have h1 := Finset.ext_iff.1 he i₁
      simp [hi] at h0 h1
      exact ⟨h0, h1⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      split_ifs at hi' ⊢ <;> first | rfl | exact hi' | tauto
  have one : ∀ u p a, f (Function.update u p a) = f u := fun u p a => by
    obtain ⟨q, hq⟩ := exists_ne p
    have h := fun a => (key u p q hq.symm a (u q)).2
    have e : ∀ a, Function.update (Function.update u p a) q (u q) = Function.update u p a := fun a => by
      conv_lhs => rw [← Function.update_of_ne hq a u, Function.update_eq_self]
    simp only [e] at h
    rw [← h a, h (u p), Function.update_eq_self]
  exact fun u v => Form.Splits.ProfileTrees.eq_of_finite_ne (toFinite _) fun p u =>
    (one u p _).trans (one u p _).symm

theorem regrained_profile_determined_one_iff {V V' : Type} [DecidableEq V] [DecidableEq V'] {k : ℕ}
    (f : (Fin k → V) → V') :
    (∀ x y : Fin (1 * k) → V, profile x = profile y → profile (regrain f x) = profile (regrain f y)) ↔
      ∀ u (σ : Equiv.Perm (Fin k)), f (u ∘ σ) = f u := by
  let e : Fin k ≃ Fin (1 * k) := (Equiv.uniqueProd (Fin k) (Fin 1)).symm.trans finProdFinEquiv
  have he : ∀ (x : Fin (1 * k) → V) i, regrain f x i = f (x ∘ e) := fun x i => by
    rw [Subsingleton.elim i default]; rfl
  constructor
  · intro H u σ
    have h := congrFun (H (u ∘ e.symm) ((u ∘ e.symm) ∘ (e.symm.trans (σ.trans e))) (profile_perm _ _).symm) (f u)
    have h1 : (u ∘ e.symm) ∘ e = u := by ext; simp
    have h2 : ((u ∘ e.symm) ∘ (e.symm.trans (σ.trans e))) ∘ e = u ∘ σ := by ext; simp
    simp only [profile, timeIn, he, h1, h2] at h
    by_contra hne
    simp [hne] at h
  · intro H x y h
    obtain ⟨σ, rfl⟩ := exists_perm_of_profile_eq h
    congr 1
    funext i
    rw [he, he, ← H (y ∘ e) (e.trans (σ.trans e.symm))]
    congr 1
    ext; simp

theorem regrained_profile_determined_single {V V' : Type} [DecidableEq V] [DecidableEq V'] {m : ℕ}
    (f : (Fin 1 → V) → V') {x y : Fin (m * 1) → V} (h : profile x = profile y) :
    profile (regrain f x) = profile (regrain f y) := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_profile_eq h
  let e : Fin m ≃ Fin (m * 1) := (Equiv.prodUnique (Fin m) (Fin 1)).symm.trans finProdFinEquiv
  have he : ∀ (z : Fin (m * 1) → V) i, regrain f z i = f fun _ => z (e i) := fun z i =>
    congrArg f (funext fun j => by rw [Subsingleton.elim j default]; rfl)
  have : regrain f (y ∘ σ) = regrain f y ∘ (e.trans (σ.trans e.symm)) := funext fun i => by simp [he]
  rw [this, profile_perm]

theorem encard_runs_regrain_le {T S : Type*} [LinearOrder T] [LinearOrder S] {φ : T → S} (hφ : Monotone φ) {U : Set T}
    {U' : Set S} (hon : ∀ s ∈ U', ∃ x ∈ U, φ x = s) (hoff : ∀ s ∉ U', ∃ x ∉ U, φ x = s) :
    (runs U').encard ≤ (runs U).encard := by
  rcases (runs U').eq_empty_or_nonempty with he | ⟨_, s₀, hs₀, -⟩
  · simp [he]
  have : Nonempty S := ⟨s₀⟩
  have : Nonempty T := ⟨(hon s₀ hs₀).choose⟩
  choose! g hgU hg using hon
  have key : ∀ s ∈ U', ∀ s' ∈ U', g s' ∈ U.ordConnectedComponent (g s) → s' ∈ U'.ordConnectedComponent s := by
    intro s hs s' hs' h z hz
    by_contra hzU
    obtain ⟨x, hxU, rfl⟩ := hoff z hzU
    refine hxU (h ?_)
    have lt : ∀ r ∈ U', (φ x ≤ r → x ≤ g r) ∧ (r ≤ φ x → g r ≤ x) := fun r hr =>
      ⟨fun h => le_of_lt (hφ.reflect_lt (by rw [hg r hr]; exact h.lt_of_ne fun e => hzU (e ▸ hr))),
        fun h => le_of_lt (hφ.reflect_lt (by rw [hg r hr]; exact h.lt_of_ne fun e => hzU (e ▸ hr)))⟩
    rw [mem_uIcc] at hz ⊢
    exact hz.imp (fun h => ⟨(lt s hs).2 h.1, (lt s' hs').1 h.2⟩) fun h => ⟨(lt s' hs').2 h.1, (lt s hs).1 h.2⟩
  choose! p hp using fun r (hr : r ∈ runs U') => hr
  refine encard_le_encard_of_injOn (f := fun r => U.ordConnectedComponent (g (p r)))
    (fun r hr => ⟨_, hgU _ (hp r hr).1, rfl⟩) fun r hr s hs e => ?_
  rw [← (hp r hr).2, ← (hp s hs).2]
  refine ordConnectedComponent_eq (key _ (hp r hr).1 _ (hp s hs).1 ?_)
  dsimp only at e
  exact e ▸ self_mem_ordConnectedComponent.2 (hgU _ (hp s hs).1)

theorem episodes_eq_encard_runs (x : W) (P : ℕ → Prop) [DecidablePred P] :
    (episodes x P : ℕ∞) = (runs {i | P (x i)}).encard := by
  rw [encard_runs_eq_onsets, encard_eq_coe_toFinset_card, episodes, Fintype.card_subtype]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_toFinset, mem_ofPred_eq, Fin.covBy_iff,
    Nat.covBy_iff_add_one_eq]
  exact and_congr_right fun _ => or_iff_right_of_imp fun h j hj => by simp [h] at hj

theorem regrain_fewer_episodes :
    (runs {i | regrain (m := 2) (k := 2) (fun b => ∃ j, b j = 1) ![1, 0, 1, 0] i}).encard = 1 ∧
      (runs {i | ![1, 0, 1, 0] i = 1}).encard = 2 := by
  constructor
  · rw [show {i | _} = univ from eq_univ_of_forall (by simp only [mem_ofPred_eq, regrain]; decide)]
    simp [runs]
  · exact (episodes_eq_encard_runs ![1, 0, 1, 0] (· = 1)).symm.trans (by rw [episodes_not_invariant.1]; rfl)

section Gaps
open MeasureTheory
variable {T ι : Type*} [MeasurableSpace T] {μ : Measure T} {F : Set T} {s : Finset ι} {g : ι → Set T}

theorem measure_fill_gaps (hF : ∀ i ∈ s, Disjoint F (g i)) (hd : (s : Set ι).PairwiseDisjoint g)
    (hg : ∀ i ∈ s, MeasurableSet (g i)) : μ (F ∪ ⋃ i ∈ s, g i) = μ F + ∑ i ∈ s, μ (g i) := by
  rw [measure_union (by simpa using hF) (s.measurableSet_biUnion hg), measure_biUnion_finset hd hg]

theorem measure_fill_gaps_le {d : ENNReal} (hd : ∀ i ∈ s, μ (g i) ≤ d) (W : Set T) :
    μ ((F ∪ ⋃ i ∈ s, g i) ∩ W) ≤ μ (F ∩ W) + s.card * d := by
  rw [union_inter_distrib_right]
  refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
  refine (measure_mono inter_subset_left).trans ((measure_biUnion_finset_le s g).trans ?_)
  simpa using Finset.sum_le_card_nsmul s _ d hd

theorem fill_gaps_keeps_iff (hF : ∀ i ∈ s, Disjoint F (g i)) (hd : (s : Set ι).PairwiseDisjoint g)
    (hg : ∀ i ∈ s, MeasurableSet (g i)) (hfin : μ F ≠ ⊤) :
    (∀ W, μ ((F ∪ ⋃ i ∈ s, g i) ∩ W) = μ (F ∩ W)) ↔ ∀ i ∈ s, μ (g i) = 0 := by
  constructor
  · intro h
    have := h univ
    rw [inter_univ, inter_univ, measure_fill_gaps hF hd hg] at this
    exact Finset.sum_eq_zero_iff.1 ((ENNReal.add_right_inj hfin).1 (this.trans (add_zero _).symm))
  · intro h W
    have h0 : μ (⋃ i ∈ s, g i) = 0 := (measure_biUnion_null_iff s.countable_toSet).2 h
    rw [union_inter_distrib_right]
    refine le_antisymm ((measure_union_le _ _).trans ?_) (measure_mono subset_union_left)
    rw [measure_mono_null inter_subset_left h0, add_zero]

end Gaps

end Cascade.Histories.Time.Durations
