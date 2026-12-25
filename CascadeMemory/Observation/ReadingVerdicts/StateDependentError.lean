import CascadeMemory.Observation.ReadingVerdicts.Settlement
import CascadeMemory.Family.Expansion.ToleranceCompletion

/-!
# Confusion when the error depends on the state

For any relation between outputs and readings, two outputs are confused when some reading comes from both.  Every
reading settles a criterion iff the output resolves it up to that tolerance (`settled_all_iff_resolvesUpTo`).  When the
errors are balls the test compares the distance of the outputs with the sum of the two radii (`confusable_radii_iff`, in
`Observation.ReadingVerdicts.Settlement`), and for a relative error `η < 1` of positive outputs it is a bound on their
ratio (`confusable_relative_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.ReadingVerdicts

theorem settled_all_iff_resolvesUpTo {X Y W V : Type} {Γ : Set X} {O : X → Y} {R : Y → W → Prop} {f : X → V}
    {C : Set V} : (∀ w, SettledAt Γ (fun x w => R (O x) w) f C w) ↔
      Family.Expansion.Refinement.ResolvesUpTo Γ (fun a b => ∃ w, R a w ∧ R b w) O (fun x => f x ∈ C) := by
  rw [settled_all_iff_no_confusion]
  refine ⟨fun h x hx y hy ⟨w, hxw, hyw⟩ => propext ⟨fun hC => ?_, fun hC => ?_⟩,
    fun h x hx y hy hxC hyC hw => hyC ((h x hx y hy hw).mp hxC)⟩
  · exact by_contra fun hn => h x hx y hy hC hn ⟨w, hxw, hyw⟩
  · exact by_contra fun hn => h y hy x hx hC hn ⟨w, hyw, hxw⟩

theorem confusable_relative_iff {a b η : ℝ} (hb : 0 < b) (hab : b ≤ a) (h0 : 0 ≤ η) (h1 : η < 1) :
    (∃ w, |w - a| ≤ η * |a| ∧ |w - b| ≤ η * |b|) ↔ a / b ≤ (1 + η) / (1 - η) := by
  have := confusable_radii_iff (a := a) (b := b) (mul_nonneg h0 (abs_nonneg a)) (mul_nonneg h0 (abs_nonneg b))
  simp only [Real.norm_eq_abs] at this
  rw [this, abs_of_nonneg (sub_nonneg.2 hab), abs_of_pos hb, abs_of_pos (hb.trans_le hab),
    div_le_div_iff₀ hb (sub_pos.2 h1)]
  constructor <;> intro h <;> linarith

theorem confusable_not_transitive :
    ¬ ∀ a b c : ℝ, (∃ w, |w - a| ≤ 1 ∧ |w - b| ≤ 1) → (∃ w, |w - b| ≤ 1 ∧ |w - c| ≤ 1) →
      ∃ w, |w - a| ≤ 1 ∧ |w - c| ≤ 1 := by
  intro h
  obtain ⟨w, h1, h2⟩ := h 0 2 4 ⟨1, by norm_num, by norm_num⟩ ⟨3, by norm_num, by norm_num⟩
  linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]

end Cascade.Observation.ReadingVerdicts
