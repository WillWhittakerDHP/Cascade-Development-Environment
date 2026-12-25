import CascadeMemory.Answer.Field.Repricing.Overwrites

/-!
# Several reports at one common price

At given prices of the other reports, the finite common prices of a set of reports are cut into intervals on which the
field is constant, by at most as many cuts as there are ordered pairs of explanations (`common_price_intervals`).  A
field can return after a cut, so the common prices that give a fixed field need not form an interval: in
`Overwrites.Diag` they give the same field at 1 and at 4 (`Overwrites.Diag_one_eq_four`) and another at 2
(`Overwrites.Diag_not_interval`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Repricing.Field
open Finset

theorem common_price_intervals {ι E α : Type*} [DecidableEq ι] [Fintype E] (P : Repricing.Field ι E α) (S : Finset ι)
    (w : ι → ℕ∞) : ∃ C : Finset ℕ, #C ≤ Fintype.card E ^ 2 ∧ ∀ a b : ℕ, a ≤ b → (∀ c ∈ C, ¬ (a < c ∧ c ≤ b)) →
      P.F (S.piecewise (fun _ => a) w) = P.F (S.piecewise (fun _ => b) w) := by
  let r (e : E) : ℕ∞ := P.c e + ∑ i ∈ P.D e \ S, w i
  have cost (t : ℕ) (e : E) : P.K (S.piecewise (fun _ => t) w) e = r e + ((#(P.D e ∩ S) * t : ℕ) : ℕ∞) := by
    rw [K, ← Finset.sum_inter_add_sum_sdiff (P.D e) S,
      Finset.sum_congr rfl (g := fun _ => (t : ℕ∞)) fun i hi => S.piecewise_eq_of_mem _ _ (Finset.mem_inter.1 hi).2,
      Finset.sum_congr rfl (s₁ := P.D e \ S) (g := w) fun i hi =>
        S.piecewise_eq_of_notMem _ _ (Finset.mem_sdiff.1 hi).2]
    simp [r, add_comm, add_left_comm]
  -- each comparison of two costs changes at most once
  have mono (p : ℕ → Prop) (h : Monotone p) : ∃ c, ∀ a b, a ≤ b → ¬ (a < c ∧ c ≤ b) → (p a ↔ p b) := by
    classical
    by_cases hp : ∃ n, p n
    · refine ⟨Nat.find hp, fun a b hab hc => ⟨h hab, fun hb => h ?_ (Nat.find_spec hp)⟩⟩
      exact not_lt.1 fun ha => hc ⟨ha, Nat.find_min' hp hb⟩
    · exact ⟨0, fun a b _ _ => iff_of_false (fun h => hp ⟨a, h⟩) fun h => hp ⟨b, h⟩⟩
  have once (x : E × E) : ∃ c, ∀ a b : ℕ, a ≤ b → ¬ (a < c ∧ c ≤ b) →
      (r x.1 + ((#(P.D x.1 ∩ S) * a : ℕ) : ℕ∞) ≤ r x.2 + ((#(P.D x.2 ∩ S) * a : ℕ) : ℕ∞) ↔
        r x.1 + ((#(P.D x.1 ∩ S) * b : ℕ) : ℕ∞) ≤ r x.2 + ((#(P.D x.2 ∩ S) * b : ℕ) : ℕ∞)) := by
    generalize r x.1 = u, r x.2 = v, #(P.D x.1 ∩ S) = m, #(P.D x.2 ∩ S) = n
    induction u using ENat.recTopCoe with
    | top => exact ⟨0, fun a b _ _ => by generalize n * a = p, n * b = q; simp⟩
    | coe u =>
      induction v using ENat.recTopCoe with
      | top => exact ⟨0, fun a b _ _ => by simp⟩
      | coe v =>
        norm_cast
        rcases le_total m n with h | h
        · exact mono _ fun a b hab hle => by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
            have := Nat.mul_le_mul_right d h
            change u + m * a ≤ v + n * a at hle; change u + m * (a + d) ≤ v + n * (a + d); linarith
        · obtain ⟨c, hc⟩ := mono (fun t => ¬ u + m * t ≤ v + n * t) fun a b hab hle hb => hle (by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
            have := Nat.mul_le_mul_right d h
            linarith)
          exact ⟨c, fun a b hab h => not_iff_not.1 (hc a b hab h)⟩
  choose c hc using once
  refine ⟨univ.image c, Finset.card_image_le.trans (by simp [sq]), fun a b hab h => Set.ext fun x => ?_⟩
  refine exists_congr fun e => and_congr_left fun _ => and_congr ?_ (forall_congr' fun f => ?_)
  · have lt (n : ℕ) : r e + n < ⊤ ↔ r e < ⊤ := WithTop.add_lt_top.trans (and_iff_left (ENat.natCast_lt_top n))
    change P.K _ e < ⊤ ↔ P.K _ e < ⊤
    rw [cost, cost, lt, lt]
  · rw [cost, cost, cost, cost]
    exact hc (e, f) a b hab (h _ (mem_image_of_mem c (mem_univ _)))

end Cascade.Answer.Field.Repricing.Field
