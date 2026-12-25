import CascadeMemory.Records.Determination.InclusionExclusion

/-!
# What a part adds on the occasions where it is critical

With the weights of success with the part forced to fail and of its being critical held fixed, the second positive,
replacing the part improves a monotone installation exactly when the replacement is more reliable on the occasions where
the part is critical (`improves_iff_critical`); both weights are read from the record on the other parts
(`forced_and_critical_eq_of_rest`).  For a standby
these are the demands on which the first part fails (`standby_improves_iff`).  The part's reliability over all
demands does not fix what it adds, and neither does its reliability on the demands where the first part works
(`increment_not_of_reliability`, `increment_not_of_conditional`); both figures together with the reliability of the
first part do (`or_increment_eq`).  When a substitution changes the law of the other parts, not even the part's
reliability on its critical occasions fixes the result (`reliability_not_of_part`).

Under independent parts, the weight of one monotone event holding while another fails is at most the product of the
weights (`standby_le_of_monotone`); under other laws it can be more (`standby_le_needs_independence`).  With
independent parts, if pumps `1` and `2` each run when they and one shared supply `0` work, the second is strictly less
reliable where the first fails, apart from the degenerate cases (`shared_supply_lt_iff`).
-/

set_option autoImplicit false

namespace Cascade.Records.Determination

open Finset
open Reliability (P critical setPart critical_decomposition or_increment)

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma P_eq_of_record_eq {w w' : (ι → Bool) → ℚ} {R : Finset ι} {E : (ι → Bool) → Bool}
    (hE : DependsOn (qv E) R) (h : record w R = record w' R) : P w E = P w' E := by
  rw [P_eq_sum_mul, P_eq_sum_mul, sum_of_dependsOn w R _ hE, sum_of_dependsOn w' R _ hE, h]

theorem forced_and_critical_eq_of_rest (Q : (ι → Bool) → Bool) (i : ι) {w w' : (ι → Bool) → ℚ}
    (h : record w (univ.erase i) = record w' (univ.erase i)) :
    P w (fun ω => Q (setPart i false ω)) = P w' (fun ω => Q (setPart i false ω)) ∧
      P w (critical Q i) = P w' (critical Q i) := by
  have hs : ∀ (b : Bool) (ω ω' : ι → Bool), (∀ j ∈ univ.erase i, ω j = ω' j) →
      setPart i b ω = setPart i b ω' := by
    intro b ω ω' hω; funext j
    by_cases hj : j = i
    · subst hj; simp [setPart]
    · simp [setPart, Function.update_of_ne hj, hω j (by simp [hj])]
  exact ⟨P_eq_of_record_eq (fun ω ω' hω => by simp only [qv, hs false ω ω' hω]) h,
    P_eq_of_record_eq (fun ω ω' hω => by
      have : critical Q i ω = critical Q i ω' := by
        simp only [critical, hs true ω ω' hω, hs false ω ω' hω]
      simp only [qv, this]) h⟩

theorem improves_iff_critical (Q : (ι → Bool) → Bool) (hQ : Monotone Q) (i : ι)
    {w w' : (ι → Bool) → ℚ}
    (hforced : P w (fun ω => Q (setPart i false ω)) = P w' (fun ω => Q (setPart i false ω)))
    (hcrit : P w (critical Q i) = P w' (critical Q i)) (hpos : 0 < P w (critical Q i)) :
    P w Q < P w' Q ↔ P w (fun ω => ω i && critical Q i ω) / P w (critical Q i) <
      P w' (fun ω => ω i && critical Q i ω) / P w' (critical Q i) := by
  rw [critical_decomposition w Q hQ i, critical_decomposition w' Q hQ i, hforced, ← hcrit,
    add_lt_add_iff_left, div_lt_div_iff_of_pos_right hpos]

theorem standby_improves_iff {a b : ι} (hab : a ≠ b) {w w' : (ι → Bool) → ℚ}
    (hw : w ∈ stdSimplex ℚ (ι → Bool)) (hw' : w' ∈ stdSimplex ℚ (ι → Bool))
    (h : P w (fun ω => ω a) = P w' fun ω => ω a) (hpos : 0 < P w fun ω => !ω a) :
    P w (fun ω => ω a || ω b) < P w' (fun ω => ω a || ω b) ↔
      P w (fun ω => ω b && !ω a) / P w (fun ω => !ω a) <
        P w' (fun ω => ω b && !ω a) / P w' fun ω => !ω a := by
  have h1 : P w (fun ω => !ω a) = P w' fun ω => !ω a := by
    rw [P_not w fun ω => ω a, P_not w' fun ω => ω a, h]
    simp [P, hw.2, hw'.2]
  rw [← h1, div_lt_div_iff_of_pos_right hpos, ← or_increment w hab, ← or_increment w' hab, h,
    sub_lt_sub_iff_right]

theorem or_increment_eq (w : (ι → Bool) → ℚ) {a b : ι} (hab : a ≠ b)
    (ha : P w (fun ω => ω a) ≠ 0) :
    P w (fun ω => ω a || ω b) - P w (fun ω => ω a) =
      P w (fun ω => ω b) - P w (fun ω => ω a && ω b) / P w (fun ω => ω a) * P w fun ω => ω a := by
  rw [or_increment w hab, div_mul_cancel₀ _ ha, P, P, P, ← sum_sub_distrib]
  exact sum_congr rfl fun ω _ => by cases ω a <;> cases ω b <;> simp

/-- The law under which part `i` works with probability `q i`, independently of the others. -/
def independentLaw (q : ι → ℚ) (ω : ι → Bool) : ℚ := ∏ i, if ω i then q i else 1 - q i

theorem standby_le_of_monotone {q : ι → ℚ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1)
    {A B : (ι → Bool) → Bool} (hA : Monotone A) (hB : Monotone B) :
    P (independentLaw q) (fun ω => B ω && !A ω) ≤
      P (independentLaw q) B * P (independentLaw q) fun ω => !A ω := by
  have hq : ∀ {E : (ι → Bool) → Bool}, Monotone E → Monotone (qv E) := by
    intro E hE ω ω' h
    have := hE h
    unfold qv
    revert this
    cases E ω <;> cases E ω' <;> simp
  have hqn : ∀ E : (ι → Bool) → Bool, 0 ≤ qv E := fun E ω => by
    unfold qv; split_ifs <;> simp
  have hfkg := fkg (μ := independentLaw q) (f := qv A) (g := qv B)
    (fun ω => prod_nonneg fun i _ => by split_ifs <;> linarith [h0 i, h1 i]) (hqn A) (hqn B)
    (hq hA) (hq hB) fun ω ω' => by
      simp only [independentLaw, ← prod_mul_distrib]
      refine le_of_eq (prod_congr rfl fun i _ => ?_)
      have key : ∀ x y : Bool, ((if x then q i else 1 - q i) * if y then q i else 1 - q i) =
          (if x ⊓ y then q i else 1 - q i) * if x ⊔ y then q i else 1 - q i := by
        rintro (_ | _) (_ | _) <;> simp [mul_comm]
      exact key (ω i) (ω' i)
  have htot : ∑ ω, independentLaw q ω = 1 := by
    have := prod_univ_sum (fun _ : ι => (univ : Finset Bool)) fun i b => if b then q i else 1 - q i
    rw [Fintype.piFinset_univ] at this
    unfold independentLaw
    rw [← this]
    simp
  have hAB : ∑ ω, independentLaw q ω * (qv A ω * qv B ω) =
      P (independentLaw q) B - P (independentLaw q) fun ω => B ω && !A ω := by
    rw [P_eq_sum_mul, P_eq_sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases h : A ω with _ | _ <;> rcases h' : B ω with _ | _ <;> simp [qv, h, h']
  rw [← P_eq_sum_mul, ← P_eq_sum_mul, hAB, htot, one_mul] at hfkg
  have hnot := P_not (independentLaw q) A
  have h1' : P (independentLaw q) (fun _ => true) = 1 := by simpa [P] using htot
  rw [hnot, h1']
  linarith

end General

section Pair

private def agree (ω : Fin 2 → Bool) : ℚ := if ω 0 = ω 1 then 1/2 else 0
private def oppose (ω : Fin 2 → Bool) : ℚ := if ω 0 = ω 1 then 0 else 1/2
private def always (ω : Fin 2 → Bool) : ℚ := if ω 1 then 1/2 else 0
private def even (_ : Fin 2 → Bool) : ℚ := 1/4
private def raised (ω : Fin 2 → Bool) : ℚ := if ω 0 then 3/8 else 1/8

theorem standby_le_needs_independence : ∃ w ∈ stdSimplex ℚ (Fin 2 → Bool),
    P w (fun ω => ω 1) * P w (fun ω => !ω 0) < P w fun ω => ω 1 && !ω 0 :=
  ⟨oppose, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

theorem increment_not_of_reliability :
    ¬ ∃ f : ℚ → ℚ → ℚ, ∀ w ∈ stdSimplex ℚ (Fin 2 → Bool),
      P w (fun ω => ω 0 || ω 1) - P w (fun ω => ω 0) = f (P w fun ω => ω 0) (P w fun ω => ω 1) := by
  rintro ⟨f, hf⟩
  have h1 := hf agree ⟨by decide +kernel, by decide +kernel⟩
  have h2 := hf oppose ⟨by decide +kernel, by decide +kernel⟩
  rw [show P agree (fun ω => ω 1) = P oppose fun ω => ω 1 by decide +kernel,
    show f (P agree fun ω => ω 0) = f (P oppose fun ω => ω 0) from
      congrArg f (by decide +kernel), ← h2] at h1
  exact absurd h1 (by decide +kernel)

theorem increment_not_of_conditional :
    ¬ ∃ f : ℚ → ℚ → ℚ, ∀ w ∈ stdSimplex ℚ (Fin 2 → Bool),
      P w (fun ω => ω 0 || ω 1) - P w (fun ω => ω 0) =
        f (P w fun ω => ω 0) (P w (fun ω => ω 0 && ω 1) / P w fun ω => ω 0) := by
  rintro ⟨f, hf⟩
  have h1 := hf agree ⟨by decide +kernel, by decide +kernel⟩
  have h2 := hf always ⟨by decide +kernel, by decide +kernel⟩
  have e1 : P agree (fun ω => ω 0) = P always fun ω => ω 0 := by decide +kernel
  have e2 : P agree (fun ω => ω 0 && ω 1) = P always fun ω => ω 0 && ω 1 := by decide +kernel
  have h3 := h1.trans ((congrArg₂ f e1 (congrArg₂ (· / ·) e2 e1)).trans h2.symm)
  exact absurd h3 (by decide +kernel)

theorem reliability_not_of_part :
    ¬ ∃ f : ((({1} : Finset (Fin 2)) → Bool) → ℚ) → ℚ → ℚ, ∀ w ∈ stdSimplex ℚ (Fin 2 → Bool),
      P w (fun ω => ω 0 || ω 1) =
        f (record w {1}) (P w (fun ω => ω 1 && !ω 0) / P w fun ω => !ω 0) := by
  rintro ⟨f, hf⟩
  have h1 := hf even ⟨by decide +kernel, by decide +kernel⟩
  have h2 := hf raised ⟨by decide +kernel, by decide +kernel⟩
  have e1 : record even {1} = record raised {1} := by decide +kernel
  have e2 : P even (fun ω => ω 1 && !ω 0) / P even (fun ω => !ω 0) =
      P raised (fun ω => ω 1 && !ω 0) / P raised fun ω => !ω 0 := by decide +kernel
  have h3 := h1.trans ((congrArg₂ f e1 e2).trans h2.symm)
  exact absurd h3 (by decide +kernel)

theorem shared_supply_lt_iff {q : Fin 3 → ℚ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1)
    (hlt : q 0 * q 1 < 1) :
    P (independentLaw q) (fun ω => ω 0 && ω 2 && !(ω 0 && ω 1)) /
        P (independentLaw q) (fun ω => !(ω 0 && ω 1)) <
      P (independentLaw q) (fun ω => ω 0 && ω 2) ↔ q 0 < 1 ∧ 0 < q 1 ∧ 0 < q 0 * q 2 := by
  have hu : (univ : Finset (Fin 3 → Bool)) = {![true, true, true], ![true, true, false],
    ![true, false, true], ![true, false, false], ![false, true, true], ![false, true, false],
    ![false, false, true], ![false, false, false]} := by decide
  have e1 : P (independentLaw q) (fun ω => ω 0 && ω 2 && !(ω 0 && ω 1)) = q 0 * q 2 * (1 - q 1) := by
    unfold P independentLaw; rw [hu]
    simp [Fin.prod_univ_three]; ring
  have e2 : P (independentLaw q) (fun ω => !(ω 0 && ω 1)) = 1 - q 0 * q 1 := by
    unfold P independentLaw; rw [hu]
    simp [Fin.prod_univ_three]; ring
  have e3 : P (independentLaw q) (fun ω => ω 0 && ω 2) = q 0 * q 2 := by
    unfold P independentLaw; rw [hu]
    simp [Fin.prod_univ_three]; ring
  rw [e1, e2, e3, div_lt_iff₀ (by linarith)]
  have h02 := mul_nonneg (h0 0) (h0 2)
  have h3 : q 0 * q 2 * (1 - q 1) < q 0 * q 2 * (1 - q 0 * q 1) ↔
      0 < q 0 * q 2 * (q 1 * (1 - q 0)) := by
    constructor <;> intro h <;> nlinarith
  rw [h3]
  constructor
  · intro h
    have h4 := pos_of_mul_pos_right h h02
    exact ⟨by linarith [pos_of_mul_pos_right h4 (h0 1)],
      pos_of_mul_pos_left h4 (by linarith [h1 0]), pos_of_mul_pos_left h h4.le⟩
  · rintro ⟨h4, h5, h6⟩
    exact mul_pos h6 (mul_pos h5 (by linarith))

end Pair

end Cascade.Records.Determination
