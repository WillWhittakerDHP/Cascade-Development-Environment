import CascadeMemory.Family.Expansion.ResidualMass

/-!
# The synergy of two readings

The information two readings give about `q` can be divided into four nonnegative parts: what both give, what only one
or only the other gives, and what they give only together, their synergy (`Decomposes`).  Synergy implies that `o`
separates a confused pair of `s` (`confused_of_synergy`), and if `o` alone gives no information every division agrees
on the four parts (`parts_of_info_eq_zero`).  With equally likely situations, the second coordinate in
`Examples.XorAxis` has one bit of synergy and nothing else (`Examples.XorAxis.parts`), and in the difference model
with two backgrounds and two samples the part of the control is all synergy (`Examples.Differential.parts`).

An independent `o` can separate confused pairs and have no synergy (`Examples.independent_no_synergy`), and there can
be synergy where an outcome of `o` alone settles `q` (`Examples.and_synergy`).  For noisy copies of two bits, where
every pair of readings leaves every answer possible, the rule `minInfo` for the shared part gives synergy and the
division with no shared part gives none (`Examples.rules_disagree`).  The second division is that of the rule
`I_BROJA`, which takes as synergy what the pair gives beyond the least it gives in any law with the same joint laws of
each reading with the question; `copies` attains that least (`Examples.copies_info_least`).
-/

set_option autoImplicit false

namespace Cascade.Family.Expansion.Mass

open Finset Classical

variable {M A B C : Type} [Fintype M]

/-- The mutual information of `s` and `q`, in natural units, for a weight of total one. -/
noncomputable def info (w : M → ℝ) (s : M → B) (q : M → A) : ℝ :=
  condEntropy w (fun _ => ()) q - condEntropy w s q

/-- `r`, `u`, `v`, `y` divide the information of `s` and `o` about `q` into nonnegative parts: shared, only in
`s`, only in `o`, and synergy. -/
def Decomposes (w : M → ℝ) (s : M → B) (o : M → C) (q : M → A) (r u v y : ℝ) : Prop :=
  (0 ≤ r ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ y) ∧ r + u = info w s q ∧ r + v = info w o q ∧
    r + u + v + y = info w (fun m => (s m, o m)) q

/-- One rule for the shared part (`I_min`): the expected value, over the answers, of the smaller of the
informations that `s` and `o` give about that answer. -/
noncomputable def minInfo (w : M → ℝ) (s : M → B) (o : M → C) (q : M → A) : ℝ :=
  let about {D : Type} (X : M → D) (m : M) : ℝ := ∑ n, if q n = q m then
    w n / mass w q m * Real.log (mass w (fun n => (X n, q n)) n / (mass w X n * mass w q n)) else 0
  ∑ m, w m * min (about s m) (about o m)

variable {w : M → ℝ} {s : M → B} {o : M → C} {q : M → A} {r u v y : ℝ}

theorem condEntropy_pair_eq (hw : ∀ m, 0 ≤ w m)
    (h : ¬ ∃ x y, Refinement.Confused (Function.support w) s q x y ∧ o x ≠ o y) :
    condEntropy w (fun m => (s m, o m)) q = condEntropy w s q := by
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : w m = 0
  · simp [hm]
  have ho : ∀ {x y}, w x ≠ 0 → w y ≠ 0 → s x = s y → q x ≠ q y → o x = o y := fun hx hy hs hq =>
    by_contra fun hn => h ⟨_, _, ⟨hx, hy, hs, hq⟩, hn⟩
  have eq : ∀ {D E : Type} {X : M → D} {Y : M → E}, (∀ n, w n ≠ 0 → (X n = X m ↔ Y n = Y m)) →
      mass w X m = mass w Y m := fun hXY => sum_congr rfl fun n _ => by
    by_cases hn : w n = 0
    · simp [hn]
    · simp only [hXY n hn]
  by_cases hk : ∃ k, w k ≠ 0 ∧ s k = s m ∧ q k ≠ q m
  · obtain ⟨k, hk, hks, hkq⟩ := hk
    have hc : ∀ n, w n ≠ 0 → s n = s m → o n = o m := fun n hn hs => by
      by_cases hq : q n = q m
      · exact (ho hn hk (hs.trans hks.symm) (hq ▸ hkq.symm)).trans (ho hk hm hks hkq)
      · exact ho hn hm hs hq
    rw [eq (X := fun m => (s m, o m)) (Y := s) fun n hn => by simpa using hc n hn,
      eq (X := fun n => ((s n, o n), q n)) (Y := fun n => (s n, q n)) fun n hn => by
        simpa using fun _ hs => hc n hn hs]
  · push Not at hk
    rw [eq (X := fun n => ((s n, o n), q n)) (Y := fun n => (s n, o n)) fun n hn => by
        simpa using fun hs _ => hk n hn hs,
      eq (X := fun n => (s n, q n)) (Y := s) fun n hn => by simpa using hk n hn]
    simp [(mass_pos hw _ hm).ne']

theorem confused_of_synergy (hw : ∀ m, 0 ≤ w m) (h : Decomposes w s o q r u v y) (hy : 0 < y) :
    ∃ x y, Refinement.Confused (Function.support w) s q x y ∧ o x ≠ o y := by
  by_contra hn
  obtain ⟨⟨-, -, hv, -⟩, h1, -, h2⟩ := h
  rw [info, condEntropy_pair_eq hw hn, ← info] at h2
  linarith

theorem parts_of_info_eq_zero (h : Decomposes w s o q r u v y) (ho : info w o q = 0) :
    r = 0 ∧ u = info w s q ∧ v = 0 ∧ y = info w (fun m => (s m, o m)) q - info w s q := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem sum_mul_eq_of_mass_eq {p : M → ℝ} {X : M → A} (h : ∀ m, mass p X m = mass w X m) (g : A → ℝ) :
    ∑ m, p m * g (X m) = ∑ m, w m * g (X m) := by
  have key : ∀ p : M → ℝ, ∑ m, p m * g (X m) = ∑ a ∈ univ.image X, (∑ m, if X m = a then p m else 0) * g a :=
    fun p => by
      rw [← sum_fiberwise_of_maps_to (fun m _ => mem_image_of_mem X (mem_univ m))]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul, sum_filter]
      exact sum_congr rfl fun m _ => by split_ifs with e <;> simp [e]
  rw [key, key]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨m, -, rfl⟩ := mem_image.1 ha
  exact congrArg (· * _) (h m)

end Cascade.Family.Expansion.Mass

namespace Cascade.Family.Expansion.Examples

open Mass Finset

/-! In the first examples a situation is a pair of bits, and the four are equally likely. -/

private theorem log_two_three (a b c d : ℕ) :
    Real.log (2 ^ a * 3 ^ b / (2 ^ c * 3 ^ d)) = (a - c) * Real.log 2 + (b - d) * Real.log 3 := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]; ring

private theorem log_gap : 0 < 3 / 4 * Real.log 3 - Real.log 2 := by
  have h := Real.log_lt_log (by norm_num) (show (2 ^ 4 : ℝ) < 3 ^ 3 by norm_num)
  simp only [Real.log_pow] at h; push_cast at h; linarith

theorem XorAxis.parts (r u v y : ℝ) :
    (Decomposes (fun _ => 1 / 4) s o₁ q r u v y ↔ r = 0 ∧ u = 0 ∧ v = 0 ∧ y = Real.log 2) ∧
    (Decomposes (fun _ => 1 / 4) s q q r u v y ↔ r = 0 ∧ u = 0 ∧ v = Real.log 2 ∧ y = 0) := by
  have h2 := Real.log_pos one_lt_two
  have hl := log_two_three 0 0 1 0
  have h1 : info (fun _ => 1 / 4) s q = 0 ∧ info (fun _ => 1 / 4) o₁ q = 0 ∧
      info (fun _ => 1 / 4) q q = Real.log 2 ∧ info (fun _ => 1 / 4) (fun m => (s m, o₁ m)) q = Real.log 2 ∧
      info (fun _ => 1 / 4) (fun m => (s m, q m)) q = Real.log 2 := by
    norm_num at hl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [info, condEntropy, mass, Fintype.sum_prod_type, s, q, o₁, hl] <;> ring
  simp only [Decomposes, h1]
  constructor <;> constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first | linarith | exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Differential.parts (r u v y : ℝ) :
    Decomposes (fun _ => 1 / 4) (fun m : Bool × Bool => m.1.toNat + m.2.toNat) Prod.fst Prod.snd r u v y ↔
      r = 0 ∧ u = Real.log 2 / 2 ∧ v = 0 ∧ y = Real.log 2 / 2 := by
  have h2 := Real.log_pos one_lt_two
  have hl := log_two_three 0 0 1 0
  have h1 : info (fun _ => 1 / 4) (fun m : Bool × Bool => m.1.toNat + m.2.toNat) Prod.snd = Real.log 2 / 2 ∧
      info (fun _ => 1 / 4) (Prod.fst : Bool × Bool → Bool) Prod.snd = 0 ∧
      info (fun _ => 1 / 4) (fun m : Bool × Bool => (m.1.toNat + m.2.toNat, m.1)) Prod.snd = Real.log 2 := by
    norm_num at hl
    refine ⟨?_, ?_, ?_⟩ <;>
      norm_num [info, condEntropy, mass, Fintype.sum_prod_type, hl] <;> ring
  simp only [Decomposes, h1]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first | linarith | exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem independent_no_synergy :
    let s : Bool × Bool → Unit := fun _ => ()
    (∃ x y, Refinement.Confused Set.univ s Prod.fst x y ∧ x.2 ≠ y.2) ∧
      (∀ c a, ∃ m : Bool × Bool, m.2 = c ∧ m.1 = a) ∧
      ∀ r u v y, Decomposes (fun _ => 1 / 4) s Prod.snd Prod.fst r u v y ↔ r = 0 ∧ u = 0 ∧ v = 0 ∧ y = 0 := by
  refine ⟨⟨(false, false), (true, true), ⟨trivial, trivial, rfl, by decide⟩, by decide⟩, by decide, fun r u v y => ?_⟩
  have hl := log_two_three 0 0 1 0
  have h1 : info (fun _ => 1 / 4) (fun _ : Bool × Bool => ()) Prod.fst = 0 ∧
      info (fun _ => 1 / 4) (Prod.snd : Bool × Bool → Bool) Prod.fst = 0 ∧
      info (fun _ => 1 / 4) (fun m : Bool × Bool => ((), m.2)) Prod.fst = 0 := by
    norm_num at hl
    refine ⟨?_, ?_, ?_⟩ <;>
      norm_num [info, condEntropy, mass, Fintype.sum_prod_type, hl] <;> ring
  simp only [Decomposes, h1]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first | linarith | exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem and_synergy :
    let q : Bool × Bool → Bool := fun m => m.1 && m.2
    (∀ m, m.2 = false → q m = false) ∧ (∃ r u v y, Decomposes (fun _ => 1 / 4) Prod.fst Prod.snd q r u v y) ∧
      ∀ r u v y, Decomposes (fun _ => 1 / 4) Prod.fst Prod.snd q r u v y → 0 < y := by
  have hc := log_gap
  have h2 := Real.log_pos one_lt_two
  have h34 := log_two_three 0 1 2 0
  have h14 := log_two_three 0 0 2 0
  have hlt := Real.log_lt_log (by norm_num) (show (3 : ℝ) < 2 ^ 2 by norm_num)
  rw [Real.log_pow] at hlt
  norm_num at h34 h14 hlt
  have h1 : info (fun _ => 1 / 4) Prod.fst (fun m : Bool × Bool => m.1 && m.2) =
        3 / 2 * Real.log 2 - 3 / 4 * Real.log 3 ∧
      info (fun _ => 1 / 4) Prod.snd (fun m : Bool × Bool => m.1 && m.2) =
        3 / 2 * Real.log 2 - 3 / 4 * Real.log 3 ∧
      info (fun _ => 1 / 4) (fun m => (m.1, m.2)) (fun m : Bool × Bool => m.1 && m.2) =
        2 * Real.log 2 - 3 / 4 * Real.log 3 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      norm_num [info, condEntropy, mass, Fintype.sum_prod_type, h34, h14] <;> ring
  simp only [Decomposes, h1]
  refine ⟨by decide, ⟨0, _, _, 3 / 4 * Real.log 3 - Real.log 2, ⟨le_rfl, ?_, ?_, hc.le⟩, zero_add _, zero_add _, ?_⟩,
    fun r u v y h => ?_⟩ <;> linarith

/-- The probability that a noisy copy of the bit `a` shows `x`. -/
noncomputable def copy (a x : Bool) : ℝ := if a = x then 3 / 4 else 1 / 4

/-- Two independent bits, and a noisy copy of each. -/
noncomputable def copies (m : (Bool × Bool) × Bool × Bool) : ℝ := copy m.1.1 m.2.1 * copy m.1.2 m.2.2 / 4

/-- The copy of the first bit. -/
def left (m : (Bool × Bool) × Bool × Bool) : Bool := m.2.1

/-- The copy of the second bit. -/
def right (m : (Bool × Bool) × Bool × Bool) : Bool := m.2.2

private theorem copy_pos (a x : Bool) : 0 < copy a x := by unfold copy; split_ifs <;> norm_num

private theorem copies_info : info copies left Prod.fst = 3 / 4 * Real.log 3 - Real.log 2 ∧
    info copies right Prod.fst = 3 / 4 * Real.log 3 - Real.log 2 ∧
    info copies (fun m => (left m, right m)) Prod.fst = 2 * (3 / 4 * Real.log 3 - Real.log 2) ∧
    minInfo copies left right Prod.fst = 3 / 4 * Real.log 3 - Real.log 2 := by
  have a := log_two_three 0 0 2 0
  have b := log_two_three 3 0 0 1
  have c := log_two_three 3 0 0 0
  have d := log_two_three 4 0 0 2
  have e := log_two_three 4 0 0 1
  have f := log_two_three 4 0 0 0
  have g := log_two_three 0 1 1 0
  have h := log_two_three 0 0 1 0
  norm_num at a b c d e f g h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [left, right, minInfo, info, condEntropy, copies, copy, mass, Fintype.sum_prod_type,
      a, b, c, d, e, f, g, h] <;>
    ring_nf
  simp

theorem rules_disagree :
    (∀ m, 0 < copies m) ∧ ∃ c, 0 < c ∧ minInfo copies left right Prod.fst = c ∧
      Decomposes copies left right Prod.fst c 0 0 c ∧ Decomposes copies left right Prod.fst 0 c c 0 := by
  have hc := log_gap
  refine ⟨fun m => by have := copy_pos m.1.1 m.2.1; have := copy_pos m.1.2 m.2.2; unfold copies; positivity,
    _, hc, copies_info.2.2.2, ?_, ?_⟩ <;> simp only [Decomposes, copies_info]
  · refine ⟨⟨hc.le, le_rfl, le_rfl, hc.le⟩, ?_, ?_, ?_⟩ <;> ring
  · refine ⟨⟨le_rfl, hc.le, hc.le, le_rfl⟩, ?_, ?_, ?_⟩ <;> ring

theorem copies_info_least (p : (Bool × Bool) × Bool × Bool → ℝ) (hp : ∀ m, 0 ≤ p m)
    (hs : ∀ m, mass p (fun m => (left m, m.1)) m = mass copies (fun m => (left m, m.1)) m)
    (ho : ∀ m, mass p (fun m => (right m, m.1)) m = mass copies (fun m => (right m, m.1)) m) :
    info copies (fun m => (left m, right m)) Prod.fst ≤ info p (fun m => (left m, right m)) Prod.fst := by
  have E1 := sum_mul_eq_of_mass_eq hs
  have E2 := sum_mul_eq_of_mass_eq ho
  have one : ∑ m, p m = 1 := by
    simpa [copies, copy, Fintype.sum_prod_type] using (E1 fun _ => 1).trans (by
      norm_num [copies, copy, Fintype.sum_prod_type])
  have quarter : ∀ m, mass p (fun n => ((), n.1)) m = 1 / 4 := fun m => by
    have h := E1 fun a => if a.2 = m.1 then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at h
    simp only [mass, Prod.mk.injEq, true_and]
    rw [h]; obtain ⟨⟨a, b⟩, -⟩ := m
    cases a <;> cases b <;> norm_num [copies, copy, Fintype.sum_prod_type]
  have h34 := log_two_three 0 1 2 0
  have h14 := log_two_three 0 0 2 0
  have h4 := log_two_three 2 0 0 0
  norm_num at h34 h14 h4
  have hprior : condEntropy p (fun _ => ()) Prod.fst = 2 * Real.log 2 := by
    simp only [condEntropy, quarter]
    simp [mass, one, h4, ← sum_mul]
  -- the pair's conditional law of the answer under `copies` bounds the uncertainty it leaves under `p`
  let l : Bool × Bool × Bool → ℝ := fun a => -Real.log (copy a.2.1 a.1)
  let l' : Bool × Bool × Bool → ℝ := fun a => -Real.log (copy a.2.2 a.1)
  have hr : ∀ m : (Bool × Bool) × Bool × Bool, 0 < copy m.1.1 m.2.1 * copy m.1.2 m.2.2 := fun m =>
    mul_pos (copy_pos _ _) (copy_pos _ _)
  have hinj : ∀ m, mass p (fun n => ((left n, right n), n.1)) m = p m := fun m => by
    have : ∀ n, ((left n, right n), n.1) = ((left m, right m), m.1) ↔ n = m := fun n => by
      simp only [left, right, Prod.ext_iff]; tauto
    simp [mass, this]
  have hterm : ∀ m, p m * Real.log (mass p (fun n => (left n, right n)) m / p m) ≤
      p m * l (left m, m.1) + p m * l' (right m, m.1) +
        (mass p (fun n => (left n, right n)) m * (copy m.1.1 m.2.1 * copy m.1.2 m.2.2) - p m) := fun m => by
    by_cases hm : p m = 0
    · simpa [hm, mass] using mul_nonneg (sum_nonneg fun n _ => by split_ifs <;> simp [hp]) (hr m).le
    have hm' := (hp m).lt_of_ne' hm
    have hP := mass_pos hp (fun n => (left n, right n)) hm
    have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hP (hr m)) hm')
    rw [mul_div_right_comm, Real.log_mul (div_pos hP hm').ne' (hr m).ne',
      Real.log_mul (copy_pos _ _).ne' (copy_pos _ _).ne'] at h
    have h := mul_le_mul_of_nonneg_left h hm'.le
    have e : p m * (mass p (fun n => (left n, right n)) m / p m * (copy m.1.1 m.2.1 * copy m.1.2 m.2.2) - 1) =
        mass p (fun n => (left n, right n)) m * (copy m.1.1 m.2.1 * copy m.1.2 m.2.2) - p m := by field_simp
    simp only [l, l', left, right] at *
    linarith
  have hsum : ∑ m, mass p (fun n => (left n, right n)) m * (copy m.1.1 m.2.1 * copy m.1.2 m.2.2) = 1 := by
    simp only [mass, sum_mul]
    rw [sum_comm, ← one]
    refine sum_congr rfl fun n _ => ?_
    obtain ⟨-, x, y⟩ := n
    cases x <;> cases y <;> simp [left, right, copy, Fintype.sum_prod_type] <;> ring
  have hpost : condEntropy p (fun m => (left m, right m)) Prod.fst ≤ 4 * Real.log 2 - 3 / 2 * Real.log 3 := by
    simp only [condEntropy, hinj]
    refine (sum_le_sum fun m _ => hterm m).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, E1 l, E2 l', hsum, one]
    norm_num [l, l', left, right, copies, copy, Fintype.sum_prod_type, h34, h14]
    ring
  rw [copies_info.2.2.1, info, hprior]
  linarith

end Cascade.Family.Expansion.Examples
