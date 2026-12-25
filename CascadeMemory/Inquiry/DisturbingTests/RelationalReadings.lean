import CascadeMemory.Inquiry.DisturbingTests.BoundedDisturbance

/-!
# Readings the law does not fix, and approximation

`R θ d o` says that the law `θ` admits the reading `o` at the disturbance `d`: a reading known to within an error, or
an operating point where a load meets a relational law. Readings at every allowed disturbance recover a target exactly
when any two admitted laws with a common reading at each of them agree on it (`recoverable_iff`), and no inquiry using
them tells two such laws apart (`exists_common_returns`). In the gentle family, however small the positive error, an
inquiry with currents in `[0,2]` answers only constant targets (`const_of_imprecise`), while a reading within `η` still
brackets the unloaded value, and at the strong current gives it to within `η` (`bracket_of_imprecise`). That value is
approximable by exact gentle readings in the usual metric (`Gentle.approx`), and not in one that separates distinct
answers uniformly (`not_approx_of_separated`). Exact answerability is unchanged when the answers are relabelled
injectively (`Tree.exists_answers_comp_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.BoundedDisturbance

namespace Tree
universe u v w x
variable {Θ : Type x} {D : Type u} {Ω : Type v} {Ans : Type w} {R : Θ → D → Ω → Prop} {F : Set Θ} {A : Set D}

/-- Some run of the inquiry on `θ`, with readings `θ` admits, returns `a`. -/
def Returns (R : Θ → D → Ω → Prop) : Tree D Ω Ans → Θ → Ans → Prop
  | done b, _, a => a = b
  | ask d k, θ, a => ∃ o, R θ d o ∧ Returns R (k o) θ a

theorem exists_common_returns {θ θ' : Θ} (h : ∀ d ∈ A, ∃ o, R θ d o ∧ R θ' d o) :
    ∀ {T : Tree D Ω Ans}, UsesOnly A T → ∃ a, Returns R T θ a ∧ Returns R T θ' a
  | done a, _ => ⟨a, rfl, rfl⟩
  | ask d _, hT =>
    let ⟨o, ho, ho'⟩ := h d hT.1
    let ⟨a, ha, ha'⟩ := exists_common_returns h (hT.2 o)
    ⟨a, ⟨o, ho, ha⟩, ⟨o, ho', ha'⟩⟩

theorem recoverable_iff [Nonempty Ans] {q : Θ → Ans} :
    (∃ g : (A → Ω) → Ans, ∀ θ ∈ F, ∀ o : A → Ω, (∀ d : A, R θ d (o d)) → g o = q θ) ↔
      ∀ θ ∈ F, ∀ θ' ∈ F, (∀ d ∈ A, ∃ o, R θ d o ∧ R θ' d o) → q θ = q θ' := by
  classical
  constructor
  · rintro ⟨g, hg⟩ θ hθ θ' hθ' h
    choose o ho using fun d : A => h d d.2
    rw [← hg θ hθ o fun d => (ho d).1, ← hg θ' hθ' o fun d => (ho d).2]
  · intro h
    refine ⟨fun o => if ho : ∃ θ ∈ F, ∀ d : A, R θ d (o d) then q ho.choose else Classical.arbitrary Ans,
      fun θ hθ o ho => ?_⟩
    have hex : ∃ θ ∈ F, ∀ d : A, R θ d (o d) := ⟨θ, hθ, ho⟩
    simp only [hex, dite_true]
    exact h _ hex.choose_spec.1 θ hθ fun d hd => ⟨_, hex.choose_spec.2 ⟨d, hd⟩, ho ⟨d, hd⟩⟩

end Tree

namespace Gentle
open Set BoundedDisturbance.Tree

theorem bracket_of_imprecise {θ η o : ℝ} (hθ : θ ∈ admitted) :
    (∀ i, 0 ≤ i → i ≤ 1 → |o - V θ i| ≤ η → o - η + i ≤ U θ ∧ U θ ≤ o + η + 2 * i) ∧
      (|o - V θ 2| ≤ η → |U θ - (10 - o)| ≤ η) := by
  refine ⟨fun i h0 h1 h => ?_, fun h => ?_⟩
  · have := bracket hθ.1 h0 h1
    constructor <;> linarith [abs_le.1 h]
  · rwa [U_eq_of_strong hθ.1 (by linarith [hθ.2]), show 10 - V θ 2 - (10 - o) = o - V θ 2 by ring]

theorem abs_V_sub_le {θ θ' d : ℝ} (hθ : θ ∈ admitted) (hθ' : θ' ∈ admitted) (hd : d ∈ Icc 0 2) :
    |V θ d - V θ' d| ≤ |θ - θ'| := by
  rcases le_total d 1 with h | h
  · rw [V_of_le_one h, V_of_le_one h]
    simpa using abs_max_sub_max_le_abs (θ - d) (θ' - d) 0
  · rw [V, V, max_eq_right (show θ - d ≤ 0 by linarith [hθ.2]), max_eq_right (show θ' - d ≤ 0 by linarith [hθ'.2]),
      max_eq_left (show 0 ≤ d - 1 by linarith),
      show 6 - d + 0 - θ * (d - 1) - (6 - d + 0 - θ' * (d - 1)) = -((θ - θ') * (d - 1)) by ring, abs_neg, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith [hd.2]⟩)

theorem const_of_imprecise {Ans : Type*} {q : ℝ → Ans} {η : ℝ} (hη : 0 < η) {T : Tree ℝ ℝ Ans}
    (hT : UsesOnly (Icc 0 2) T)
    (h : ∀ θ ∈ admitted, ∀ a, Returns (fun θ d o => |o - V θ d| ≤ η) T θ a → a = q θ) :
    ∀ θ ∈ admitted, ∀ θ' ∈ admitted, q θ = q θ' := by
  have hc : IsLocallyConstant fun θ : admitted => q θ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun θ => ?_
    filter_upwards [Metric.ball_mem_nhds θ (mul_pos two_pos hη)] with θ' hθ'
    have hθ' : |(θ' : ℝ) - θ| < 2 * η := hθ'
    obtain ⟨a, ha, ha'⟩ := exists_common_returns (R := fun θ d o => |o - V θ d| ≤ η) (θ := θ') (θ' := θ) (fun d hd => by
      have := abs_le.1 ((abs_V_sub_le θ'.2 θ.2 hd).trans hθ'.le)
      exact ⟨(V θ' d + V θ d) / 2, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩) hT
    exact (h θ' θ'.2 a ha).symm.trans (h θ θ.2 a ha')
  have : PreconnectedSpace admitted := Subtype.preconnectedSpace isPreconnected_Icc
  exact fun θ hθ θ' hθ' => hc.apply_eq_of_preconnectedSpace ⟨θ, hθ⟩ ⟨θ', hθ'⟩

theorem not_approx_of_separated {ρ : ℝ → ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hρ : ∀ x y, x ≠ y → c ≤ ρ x y) :
    ¬ ∀ ε > 0, ∃ i ∈ gentle, ∃ g : ℝ → ℝ, ∀ θ ∈ admitted, ρ (U θ) (g (V θ i)) ≤ ε := fun h => by
  obtain ⟨i, hi, g, hg⟩ := h (c / 2) (half_pos hc)
  refine U_not_answerable ((tree_iff_one_reading U).2 ⟨i, hi, g, fun θ hθ => ?_⟩)
  by_contra hne
  linarith [hg θ hθ, hρ _ _ (Ne.symm hne)]

end Gentle
end Cascade.Inquiry.DisturbingTests.BoundedDisturbance
