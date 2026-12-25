import CascadeMemory.Family.Expansion.ConsequentialRefinement
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# How much confusion a reading leaves

A nonnegative weight `w` on finitely many situations grades what a reading leaves open: by the mass of the confused
pairs (`confusedMass`) and by the uncertainty about `q` that remains given the reading (`condEntropy`).  The family is
where the weight is not zero, and on it each grade is zero exactly when the reading resolves `q`
(`confusedMass_eq_zero_iff`, `condEntropy_eq_zero_iff`).  What a further observation takes off the first grade is the
mass of the confused pairs it separates (`confusedMass_eq_add`).  Conditioning on a subfamily restricts the family
(`support_given`), so completion is kept, while whether `o` is needed can change either way, as it does under
restriction (`Examples.Conditioned.need_not_monotone`).
-/

set_option autoImplicit false

namespace Cascade.Family.Expansion.Mass

open Cascade.Observation Finset Classical

variable {M A B C : Type} [Fintype M]

/-- The weight of the situations that `X` does not tell from `m`. -/
noncomputable def mass (w : M → ℝ) (X : M → A) (m : M) : ℝ := ∑ n, if X n = X m then w n else 0

/-- The mass of the ordered pairs that `s` confuses for `q`. -/
noncomputable def confusedMass (w : M → ℝ) (s : M → B) (q : M → A) : ℝ :=
  ∑ x, ∑ y, if s x = s y ∧ q x ≠ q y then w x * w y else 0

/-- The conditional entropy of `q` given `s`, in natural units, for a weight of total one. -/
noncomputable def condEntropy (w : M → ℝ) (s : M → B) (q : M → A) : ℝ :=
  ∑ m, w m * Real.log (mass w s m / mass w (fun n => (s n, q n)) m)

/-- The weight conditioned on the situations of `Δ`. -/
noncomputable def given (w : M → ℝ) (Δ : Set M) (m : M) : ℝ := Δ.indicator w m / ∑ n, Δ.indicator w n

variable {w : M → ℝ} (hw : ∀ m, 0 ≤ w m) {s : M → B} {o : M → C} {q : M → A}
include hw

theorem mass_pos (X : M → A) {m : M} (hm : w m ≠ 0) : 0 < mass w X m :=
  lt_of_lt_of_le ((hw m).lt_of_ne' hm) <| by
    simpa [mass] using single_le_sum (f := fun n => if X n = X m then w n else 0)
      (fun n _ => by split_ifs <;> simp [hw]) (mem_univ m)

theorem confusedMass_eq_zero_iff : confusedMass w s q = 0 ↔ Resolves (Function.support w) s q := by
  have h : ∀ x y, 0 ≤ if s x = s y ∧ q x ≠ q y then w x * w y else 0 := fun x y => by
    split_ifs <;> simp [mul_nonneg, hw]
  rw [confusedMass, sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun y _ => h x y]
  simp only [sum_eq_zero_iff_of_nonneg fun y _ => h _ y, mem_univ, true_implies, Resolves,
    Function.mem_support, ite_eq_right_iff, mul_eq_zero]
  exact ⟨fun h x hx y hy hs => by_contra fun hq => (h x y ⟨hs, hq⟩).elim hx hy,
    fun h x y ⟨hs, hq⟩ => by_contra fun hn => hq (h x (fun e => hn (.inl e)) y (fun e => hn (.inr e)) hs)⟩

theorem condEntropy_eq_zero_iff : condEntropy w s q = 0 ↔ Resolves (Function.support w) s q := by
  have hle : ∀ m, mass w (fun n => (s n, q n)) m ≤ mass w s m := fun m =>
    sum_le_sum fun n _ => by split_ifs <;> simp_all
  have h1 : ∀ m, w m ≠ 0 → 1 ≤ mass w s m / mass w (fun n => (s n, q n)) m := fun m hm =>
    (one_le_div (mass_pos hw _ hm)).2 (hle m)
  rw [condEntropy, sum_eq_zero_iff_of_nonneg fun m _ => ?_]
  · constructor
    · intro h x hx y hy hs
      by_contra hq
      have he := (mul_eq_zero.1 (h x (mem_univ x))).resolve_left hx
      have he := (div_eq_one_iff_eq (mass_pos hw _ hx).ne').1
        (Real.eq_one_of_pos_of_log_eq_zero (by linarith [h1 x hx]) he)
      refine he.not_gt (sum_lt_sum (fun n _ => by split_ifs <;> simp_all) ⟨y, mem_univ y, ?_⟩)
      simpa [hs, Ne.symm hq] using (hw y).lt_of_ne' hy
    · intro h m _
      by_cases hm : w m = 0
      · simp [hm]
      have : mass w (fun n => (s n, q n)) m = mass w s m := sum_congr rfl fun n _ => by
        by_cases hn : w n = 0
        · simp [hn]
        · simp only [Prod.mk.injEq]
          exact if_congr ⟨And.left, fun e => ⟨e, h n hn m hm e⟩⟩ rfl rfl
      simp [this, (mass_pos hw s hm).ne']
  · by_cases hm : w m = 0
    · simp [hm]
    · exact mul_nonneg (hw m) (Real.log_nonneg (h1 m hm))

theorem support_given (Δ : Set M) : Function.support (given w Δ) = Function.support w ∩ Δ := by
  ext m
  have h0 : ∀ n, 0 ≤ Δ.indicator w n := fun n => Set.indicator_nonneg (fun n _ => hw n) n
  have : Δ.indicator w m ≠ 0 → ∑ n, Δ.indicator w n ≠ 0 := fun hm h =>
    hm ((sum_eq_zero_iff_of_nonneg fun n _ => h0 n).1 h m (mem_univ m))
  simp only [given, Function.mem_support, div_ne_zero_iff, Set.mem_inter_iff]
  rw [and_iff_left_of_imp this, ← Function.mem_support, Set.support_indicator, Set.inter_comm]; rfl

omit hw in
theorem confusedMass_eq_add :
    confusedMass w s q = confusedMass w (fun m => (s m, o m)) q +
      ∑ x, ∑ y, if (s x = s y ∧ q x ≠ q y) ∧ o x ≠ o y then w x * w y else 0 := by
  simp only [confusedMass, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : o x = o y <;> simp [h]

theorem separatedMass_pos_iff :
    0 < ∑ x, ∑ y, (if (s x = s y ∧ q x ≠ q y) ∧ o x ≠ o y then w x * w y else 0) ↔
      ∃ x y, Refinement.Confused (Function.support w) s q x y ∧ o x ≠ o y := by
  have h : ∀ x y, 0 ≤ if (s x = s y ∧ q x ≠ q y) ∧ o x ≠ o y then w x * w y else 0 := fun x y => by
    split_ifs <;> simp [mul_nonneg, hw]
  rw [sum_pos_iff_of_nonneg fun x _ => sum_nonneg fun y _ => h x y]
  simp only [sum_pos_iff_of_nonneg fun y _ => h _ y, mem_univ, true_and]
  refine exists_congr fun x => exists_congr fun y => ?_
  rw [(h x y).lt_iff_ne', Ne, ite_eq_right_iff]
  simp only [Refinement.Confused, Function.mem_support, mul_eq_zero, not_forall, not_or]
  tauto

end Cascade.Family.Expansion.Mass

namespace Cascade.Family.Expansion.Examples.Conditioned

open Mass

/-! Situations `(b₁, b₂, m)` of three bits, read as in `Differential`: the sample shows `b₂ + m`, the control
shows `b₁`, and the question is `m`. -/

theorem need_not_monotone {w : Fin 2 × Fin 2 × Fin 2 → ℝ} (hw : ∀ m, 0 < w m) :
    let s : Fin 2 × Fin 2 × Fin 2 → ℕ := fun m => m.2.1.val + m.2.2.val
    let both := fun m => (s m, m.1)
    let q := fun m : Fin 2 × Fin 2 × Fin 2 => m.2.2
    let shared := given w {m | m.1 = m.2.1}
    condEntropy w both q ≠ 0 ∧ (condEntropy shared s q ≠ 0 ∧ condEntropy shared both q = 0) ∧
      condEntropy (given shared {m | m.1 = 0}) s q = 0 := by
  have h0 := fun m => (hw m).le
  have hs : ∀ (v : Fin 2 × Fin 2 × Fin 2 → ℝ), (∀ m, 0 ≤ v m) → ∀ Δ m, 0 ≤ given v Δ m := fun v hv Δ m =>
    div_nonneg (Set.indicator_nonneg (fun n _ => hv n) m)
      (Finset.sum_nonneg fun n _ => Set.indicator_nonneg (fun n _ => hv n) n)
  have h1 := hs w h0 {m | m.1 = m.2.1}
  have hu : Function.support w = Set.univ := Set.eq_univ_of_forall fun m => (hw m).ne'
  simp only [ne_eq, condEntropy_eq_zero_iff h0, condEntropy_eq_zero_iff h1,
    condEntropy_eq_zero_iff (hs _ h1 _), support_given h1, support_given h0, hu, Observation.Resolves,
    Set.univ_inter, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, true_implies]
  exact ⟨by decide, ⟨by decide, by decide⟩, by decide⟩

end Cascade.Family.Expansion.Examples.Conditioned
