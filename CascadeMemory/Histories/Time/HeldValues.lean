import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Values held over an interval: change points and stabilization

A history on `[a, c)` that is constant between finitely many dates has a least set of such dates, its change points
(`constBetween_iff`), and is determined by its values at `a` and at them (`eqOn_of_changePoints`).  A reading at one
instant does not show that a value is held over a window (`point_reading_leaves_window_open`).  Suppose that
every instant lies in an interval `[a, a + δ)`, with `δ > 0`, on which the value is constant, so that a new value is
already taken at the date of change.  If there are two values, equal readings at `s` and `t` show in every such history
that the value is held between them exactly when `t - s ≤ δ` (`equal_readings_held_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

section ChangePoints
variable {T V : Type*} [LinearOrder T] {x y : T → V} {a c : T}

/-- `x` is constant on each interval into which the dates in `P` cut `[a, c)`, every date belonging to the interval
that it begins. -/
def ConstBetween (x : T → V) (a c : T) (P : Set T) : Prop :=
  ∀ s t, a ≤ s → s ≤ t → t < c → Disjoint P (Ioc s t) → x s = x t

/-- The dates in `(a, c)` at which `x` differs from values it takes arbitrarily close before. -/
def changePoints (x : T → V) (a c : T) : Set T :=
  {t ∈ Ioo a c | ∀ s ∈ Ico a t, ∃ r ∈ Ico s t, x r ≠ x t}

theorem changePoints_subset {P : Set T} (hP : P.Finite) (h : ConstBetween x a c P) : changePoints x a c ⊆ P := by
  rintro t ⟨⟨hat, htc⟩, ht⟩
  by_contra hn
  obtain ⟨s, ⟨hs, hst⟩, hmax⟩ := ((hP.inter_of_left (Ico a t)).insert a).exists_maximal (insert_nonempty _ _) |>.imp
    fun s hs => (⟨by rcases hs.1 with rfl | h <;> [exact ⟨le_rfl, hat⟩; exact h.2], fun u hu => hs.not_gt hu⟩ :
      s ∈ Ico a t ∧ ∀ u ∈ insert a (P ∩ Ico a t), ¬ s < u)
  obtain ⟨r, ⟨hsr, hrt⟩, hne⟩ := ht s ⟨hs, hst⟩
  refine hne (h r t (hs.trans hsr) hrt.le htc (disjoint_left.2 fun p hp hpr => ?_))
  have hpt : p < t := lt_of_le_of_ne hpr.2 fun e => hn (e ▸ hp)
  exact hmax p (.inr ⟨hp, hs.trans (hsr.trans hpr.1.le), hpt⟩) (hsr.trans_lt hpr.1)

theorem constBetween_changePoints {Q : Set T} (hQ : Q.Finite) (h : ConstBetween x a c Q) :
    ConstBetween x a c (changePoints x a c) := by
  intro s t has hst htc hd
  induction hn : (Q ∩ Ioc s t).ncard using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    rcases (Q ∩ Ioc s t).eq_empty_or_nonempty with he | hne
    · exact h s t has hst htc (disjoint_iff_inter_eq_empty.2 he)
    obtain ⟨q, ⟨hqQ, hsq, hqt⟩, hq⟩ := (hQ.inter_of_left _).exists_maximal hne
    have hxq : x q = x t := h q t (has.trans hsq.le) hqt htc
      (disjoint_left.2 fun p hp hpq => hpq.1.not_ge (hq ⟨hp, hsq.trans hpq.1, hpq.2⟩ hpq.1.le))
    have hqJ : q ∉ changePoints x a c := fun hj => disjoint_left.1 hd hj ⟨hsq, hqt⟩
    simp only [changePoints, mem_ofPred_eq, not_and, not_forall, not_exists, not_not] at hqJ
    obtain ⟨u, hu, hux⟩ := hqJ ⟨has.trans_lt hsq, hqt.trans_lt htc⟩
    have hrq : max s u < q := max_lt hsq hu.2
    rw [← hxq, ← hux _ ⟨le_max_right _ _, hrq⟩]
    refine ih _ ?_ _ (le_max_left _ _) (hrq.trans_le hqt |>.trans htc)
      (hd.mono_right (Ioc_subset_Ioc_right (hrq.le.trans hqt))) rfl
    rw [← hn]
    exact ncard_lt_ncard ⟨inter_subset_inter_right _ (Ioc_subset_Ioc_right (hrq.le.trans hqt)),
      fun hs => (hs ⟨hqQ, hsq, hqt⟩).2.2.not_gt hrq⟩ (hQ.inter_of_left _)

theorem constBetween_iff {P Q : Set T} (hQ : Q.Finite) (h : ConstBetween x a c Q) (hP : P.Finite) :
    ConstBetween x a c P ↔ changePoints x a c ⊆ P :=
  ⟨changePoints_subset hP, fun hs s t h₁ h₂ h₃ hd =>
    constBetween_changePoints hQ h s t h₁ h₂ h₃ (hd.mono_left hs)⟩

theorem eqOn_of_changePoints {P Q : Set T} (hP : P.Finite) (hx : ConstBetween x a c P) (hQ : Q.Finite)
    (hy : ConstBetween y a c Q) (hJ : changePoints x a c = changePoints y a c) (ha : x a = y a)
    (he : EqOn x y (changePoints x a c)) : EqOn x y (Ico a c) := by
  rintro t ⟨hat, htc⟩
  have hf := (((hP.subset (changePoints_subset hP hx)).inter_of_left (Iic t)).insert a)
  obtain ⟨p, hp, hmax⟩ := hf.exists_maximal (insert_nonempty _ _)
  have hap : a ≤ p := hp.elim (fun e => e.ge) fun h => h.1.1.1.le
  have hpt : p ≤ t := hp.elim (fun e => e.le.trans hat) fun h => h.2
  have hd : Disjoint (changePoints x a c) (Ioc p t) :=
    disjoint_left.2 fun u hu hut => hut.1.not_ge (hmax (.inr ⟨hu, hut.2⟩) hut.1.le)
  rw [← constBetween_changePoints hP hx p t hap hpt htc hd,
    ← constBetween_changePoints hQ hy p t hap hpt htc (hJ ▸ hd)]
  exact hp.elim (fun e => e ▸ ha) fun h => he h.1

end ChangePoints

theorem point_reading_leaves_window_open {s e : ℝ} (h : s < e) (t : ℝ) :
    ∃ p q : ℝ → ℝ, Continuous p ∧ Continuous q ∧ p t = q t ∧
      (∀ u ∈ Icc s e, p u = p t) ∧ ¬ ∃ v, ∀ u ∈ Icc s e, q u = v :=
  ⟨fun _ => 0, fun u => u - t, continuous_const, by fun_prop, by simp, fun _ _ => rfl, fun ⟨v, hv⟩ => by
    linarith [hv s ⟨le_rfl, h.le⟩, hv e ⟨h.le, le_rfl⟩]⟩

/-- Every instant lies in an interval `[a, a + δ)`, its first date included and its end not, on which `x` is constant.
So each value is held for at least `δ` and a new one is already taken at the date of change; a history whose new value
begins only just after that date is excluded, however long it holds its values. -/
def Dwells {V : Type*} (δ : ℝ) (x : ℝ → V) : Prop :=
  ∀ u, ∃ a, u ∈ Ico a (a + δ) ∧ ∀ r ∈ Ico a (a + δ), x r = x u

theorem equal_readings_held_iff {V : Type*} [Nontrivial V] {δ s t : ℝ} (hδ : 0 < δ) :
    (∀ x : ℝ → V, Dwells δ x → x s = x t → ∀ u ∈ Icc s t, x u = x s) ↔ t - s ≤ δ := by
  constructor
  · intro H
    by_contra! hlt
    obtain ⟨v, w, hvw⟩ := exists_pair_ne V
    refine hvw ?_
    have := H (fun u => if u ∈ Ico (t - δ) t then w else v) (fun u => ?_) ?_ (t - δ) ⟨by linarith, by linarith⟩
    · simpa [hδ, show ¬ t - δ ≤ s by linarith] using this.symm
    · by_cases h₁ : t ≤ u
      · refine ⟨u, ⟨le_rfl, by linarith⟩, fun r hr => ?_⟩
        simp [h₁.not_gt, (h₁.trans hr.1).not_gt]
      by_cases h₂ : t - δ ≤ u
      · exact ⟨t - δ, ⟨h₂, by linarith⟩, fun r hr => by
          beta_reduce; rw [if_pos ⟨hr.1, by linarith [hr.2]⟩, if_pos ⟨h₂, not_le.1 h₁⟩]⟩
      · refine ⟨min u (t - δ - δ), ⟨min_le_left _ _, ?_⟩, fun r hr => ?_⟩
        · rcases min_cases u (t - δ - δ) with h | h <;> linarith
        · have : r < t - δ := by linarith [hr.2, min_le_right u (t - δ - δ)]
          simp [this.not_ge, h₂]
    · simp [show ¬ t - δ ≤ s by linarith]
  · intro hle x hx he u hu
    obtain ⟨a, ha, hc⟩ := hx u
    by_cases h : a ≤ s
    · exact (hc s ⟨h, hu.1.trans_lt ha.2⟩).symm
    · rw [he]
      exact (hc t ⟨ha.1.trans hu.2, by linarith⟩).symm

end Cascade.Histories.Time
