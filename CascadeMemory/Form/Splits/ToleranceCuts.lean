import CascadeMemory.Form.Splits.Closure.ExclusiveOrTree

/-!
# Tolerance and balance criteria across a cut

With partners in `[0,1]` the states `a` of a tolerance criterion `|a + b - t| ≤ ε`, `0 ≤ ε`, fall into three kinds: no
partner fits, every partner fits, or the profile determines `a` (`restrictedProf_eq_iff`).  So the
profile determines every `a` that some partner fits iff `2 * ε ≤ 1` (`restrictedProf_injOn_iff`).

A condition on the sum of finitely many summands from an abelian group, neither always nor never met, is no
conjunction or disjunction of conditions on two or more groups of summands (`prime_sum`), and an exclusive or only if
two changes of the sum never interact (`xorSplits_sum`).  So balance and tolerance (`0 ≤ ε`) of real summands have
none of the three gates (`tolerance_prime`).  For two bits, balance is the exclusive or (`bits_balance`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.ProfileTrees

variable {t ε : ℝ}

theorem restrictedProf_yes_iff {a : ℝ} :
    (∀ b, restrictedProf t ε a b) ↔ a ∈ Set.Icc (t - ε) (t + ε - 1) := by
  simp only [restrictedProf, tol, abs_le, Set.mem_Icc]
  constructor
  · intro h
    have h0 := h ⟨0, by norm_num⟩
    have h1 := h ⟨1, by norm_num⟩
    constructor <;> linarith [h0.1, h1.2]
  · rintro ⟨h0, h1⟩ ⟨b, hb0, hb1⟩
    constructor <;> simp only <;> linarith

theorem restrictedProf_eq_iff (hε : 0 ≤ ε) {a a' : ℝ} :
    restrictedProf t ε a = restrictedProf t ε a' ↔ a = a' ∨ (windowMisses t ε a ∧ windowMisses t ε a') ∨
      a ∈ Set.Icc (t - ε) (t + ε - 1) ∧ a' ∈ Set.Icc (t - ε) (t + ε - 1) := by
  constructor
  · suffices key : ∀ a a', a < a' → restrictedProf t ε a = restrictedProf t ε a' →
        (windowMisses t ε a ∧ windowMisses t ε a') ∨
          a ∈ Set.Icc (t - ε) (t + ε - 1) ∧ a' ∈ Set.Icc (t - ε) (t + ε - 1) by
      intro h
      rcases lt_trichotomy a a' with hl | hl | hl
      · exact .inr (key a a' hl h)
      · exact .inl hl
      · exact .inr ((key a' a hl h.symm).imp And.symm And.symm)
    intro a a' hl h
    have H (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) : (-ε ≤ a + b - t ∧ a + b - t ≤ ε) ↔
        (-ε ≤ a' + b - t ∧ a' + b - t ≤ ε) := by
      simpa only [restrictedProf, tol, abs_le] using iff_of_eq (congrFun h ⟨b, h0, h1⟩)
    have no (c : ℝ) (hc : windowMisses t ε c) (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 1) :
        ¬ (-ε ≤ c + b - t ∧ c + b - t ≤ ε) := by
      simpa only [restrictedProf, tol, abs_le] using restricted_profile_no t ε c hc ⟨b, h0, h1⟩
    have low (c : ℝ) (hc : ¬ windowMisses t ε c) : max 0 (t - c - ε) ≤ 1 ∧
        (-ε ≤ c + max 0 (t - c - ε) - t ∧ c + max 0 (t - c - ε) - t ≤ ε) := by
      simp only [windowMisses, not_or, not_lt] at hc
      rcases max_cases 0 (t - c - ε) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
        refine ⟨?_, ?_, ?_⟩ <;> linarith [hc.1, hc.2]
    by_cases hm : windowMisses t ε a <;> by_cases hm' : windowMisses t ε a'
    · exact .inl ⟨hm, hm'⟩
    · have := low a' hm'
      exact (no a hm _ (le_max_left _ _) this.1 ((H _ (le_max_left _ _) this.1).2 this.2)).elim
    · have := low a hm
      exact (no a' hm' _ (le_max_left _ _) this.1 ((H _ (le_max_left _ _) this.1).1 this.2)).elim
    · have h1 := low a' hm'
      have h2 := ((H _ (le_max_left _ _) h1.1).2 h1.2).1
      simp only [windowMisses, not_or, not_lt] at hm hm'
      have h3 := ((H (min 1 (t - a + ε)) (le_min zero_le_one hm.1) (min_le_left _ _)).1
        ⟨by rcases min_cases 1 (t - a + ε) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith [hm.2],
          by linarith [min_le_right 1 (t - a + ε)]⟩).2
      have h4 : t - a - ε ≤ 0 := by
        rcases max_cases 0 (t - a' - ε) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h2 <;> linarith
      have h5 : 1 ≤ t - a' + ε := by
        rcases min_cases 1 (t - a + ε) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h3 <;> linarith
      exact .inr ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro (rfl | ⟨h, h'⟩ | ⟨h, h'⟩)
    · rfl
    · exact restricted_profile_collapse t ε a a' h h'
    · exact funext fun b => propext (iff_of_true (restrictedProf_yes_iff.2 h b) (restrictedProf_yes_iff.2 h' b))

theorem restrictedProf_injOn_iff (hε : 0 ≤ ε) :
    Set.InjOn (restrictedProf t ε) {a | ¬ windowMisses t ε a} ↔ 2 * ε ≤ 1 := by
  constructor
  · intro h
    by_contra! hlt
    have hw {a : ℝ} (ha : a ∈ Set.Icc (t - ε) (t + ε - 1)) : a ∈ {a | ¬ windowMisses t ε a} := fun hm =>
      restricted_profile_no t ε a hm ⟨0, by norm_num⟩ (restrictedProf_yes_iff.2 ha _)
    have h1 : t - ε ∈ Set.Icc (t - ε) (t + ε - 1) := ⟨le_rfl, by linarith⟩
    have h2 : t + ε - 1 ∈ Set.Icc (t - ε) (t + ε - 1) := ⟨by linarith, le_rfl⟩
    linarith [h (hw h1) (hw h2) ((restrictedProf_eq_iff hε).2 (.inr (.inr ⟨h1, h2⟩)))]
  · intro h a ha a' _ e
    rcases (restrictedProf_eq_iff hε).1 e with e | e | ⟨h1, h2⟩
    · exact e
    · exact (ha e.1).elim
    · linarith [h1.1, h1.2, h2.1, h2.2]

end Cascade.Form.Splits.ProfileTrees

namespace Cascade.Form.Splits.Closure

variable {ι A : Type} [Fintype ι] [AddCommGroup A] {W : Set A}

theorem prime_sum (h : W.Nonempty) (h' : Wᶜ.Nonempty) : Prime {x : ι → A | ∑ i, x i ∈ W} := by
  classical
  suffices key : ∀ V : Set A, ∀ s ∈ V, ∀ s' ∉ V, ∀ r : Setoid ι, SplitsS r {x : ι → A | ∑ i, x i ∈ V} → r = ⊤ by
    obtain ⟨⟨s, hs⟩, s', hs'⟩ := h, h'
    rintro (_ | _) r hr
    · rw [side_false] at hr
      exact key Wᶜ s' hs' s (not_not.2 hs) r hr
    · rw [side_true] at hr
      exact key W s hs s' hs' r hr
  intro V s hs s' hs' r hr
  by_contra hne
  obtain ⟨i, j, hij⟩ : ∃ i j, ¬ r i j := by
    by_contra! H; exact hne (Setoid.ext fun a b => ⟨fun _ => trivial, fun _ => H a b⟩)
  refine hs' ?_
  have := mem_of_agree hr (x := Pi.single i s') fun k => ?_
  · simpa using this
  by_cases hk : k = Quotient.mk r i
  · refine ⟨Pi.single i s' + Pi.single j (s - s'), by simpa [Finset.sum_add_distrib] using hs, fun l hl => ?_⟩
    have : l ≠ j := by rintro rfl; exact hij (r.symm (Quotient.exact (hl.trans hk)))
    simp [this]
  · refine ⟨Pi.single i s, by simpa using hs, fun l hl => ?_⟩
    have : l ≠ i := by rintro rfl; exact hk hl.symm
    simp [this]

theorem xorSplits_sum {r : Setoid ι} (hr : r ≠ ⊤) (h : XorSplits r {x : ι → A | ∑ i, x i ∈ W}) (s u v : A) :
    (s ∈ W ↔ s + u ∈ W) ↔ (s + v ∈ W ↔ s + v + u ∈ W) := by
  classical
  obtain ⟨i, j, hij⟩ : ∃ i j, ¬ r i j := by
    by_contra! H; exact hr (Setoid.ext fun a b => ⟨fun _ => trivial, fun _ => H a b⟩)
  have : Nonempty ι := ⟨i⟩
  have hne : ∀ l, r i l → l ≠ j := by rintro l hl rfl; exact hij hl
  have hne' : ∀ l, ¬ r i l → l ≠ i := by rintro l hl rfl; exact hl (r.refl _)
  have hs (a b : A) : Pi.single i a + Pi.single j b ∈ {x : ι → A | ∑ i, x i ∈ W} ↔ a + b ∈ W := by
    simp [Finset.sum_add_distrib]
  have := xorSplits_iff.1 h i (Pi.single i s + Pi.single j 0) (Pi.single i (s + u) + Pi.single j 0)
    (Pi.single i s + Pi.single j v) (Pi.single i (s + u) + Pi.single j v)
    (fun l hl => by simp [hne' l hl]) fun l hl => by simp [hne l hl]
  rwa [hs, hs, hs, hs, add_zero, add_zero, add_right_comm] at this

theorem tolerance_prime {t ε : ℝ} (hε : 0 ≤ ε) : Prime {x : ι → ℝ | |∑ i, x i - t| ≤ ε} ∧
    ∀ r : Setoid ι, r ≠ ⊤ → ¬ XorSplits r {x : ι → ℝ | |∑ i, x i - t| ≤ ε} := by
  have h0 : t ∈ {s : ℝ | |s - t| ≤ ε} := by simpa
  have h1 (n : ℝ) (hn : 1 ≤ n) : t + n * (ε + 1) ∉ {s : ℝ | |s - t| ≤ ε} := by
    rw [Set.mem_setOf_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    nlinarith
  refine ⟨prime_sum (W := {s | |s - t| ≤ ε}) ⟨t, h0⟩ ⟨_, h1 1 le_rfl⟩, fun r hr h => ?_⟩
  have := xorSplits_sum (W := {s | |s - t| ≤ ε}) hr h t (1 * (ε + 1)) (1 * (ε + 1))
  have h2 : t + 1 * (ε + 1) + 1 * (ε + 1) ∉ {s : ℝ | |s - t| ≤ ε} := by
    rw [show t + 1 * (ε + 1) + 1 * (ε + 1) = t + 2 * (ε + 1) by ring]
    exact h1 2 one_le_two
  simp only [h0, h1 1 le_rfl, h2] at this
  simp at this

theorem bits_balance : ∀ x y : Bool, x.toNat + y.toNat = 1 ↔ xor x y = true := by decide

end Cascade.Form.Splits.Closure
