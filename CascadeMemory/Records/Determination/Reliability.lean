import Mathlib

/-!
# Record-determined questions and critical decomposition

A *law* (weight) on a finite type is a function into `ℚ`; the probability of an event `E` is the sum of the weight
over `E`.

1. `split_iff_records_determine_mass`: a Boolean question `Q x s y` on `X × S × Y` is
   *record-determined* (its mass is fixed by the `XS`-marginal and the `SY`-marginal, over all
   nonnegative laws) iff for every `s` the slice `Q (·) s (·)` ignores `x` or ignores `y`
   (`SplitCondition`).  The same holds for signed
   weights: `mass_eq_of_split` needs no nonnegativity, and the converse needs agreement on
   nonnegative laws only.
2. `critical_decomposition`: for monotone `Q` on configurations `ι → Bool`,
   `P(Q) = P(Q ∘ set i false) + P(ω i ∧ critical i ω)`; for two parts, `P(A∨B) − P(A) = P(B ∧ ¬A)` (`or_increment`).
3. On four parts, `Q1 = AB ∨ CD ∨ CB` satisfies `SplitCondition` over the records on `ABC` and `BCD` (`split_Q1`), and
   `Q0 = AB ∨ CD` does not (`not_split_Q0`).
-/

namespace Cascade.Records.Determination.Reliability

open Finset

/-! ## 1. Overlap coupling criterion -/

section Criterion

variable {X S Y : Type*} [Fintype X] [Fintype S] [Fintype Y]

/-- The `XS`-record (marginal) of a weight on `X × S × Y`. -/
def xsMarg (μ : X → S → Y → ℚ) (x : X) (s : S) : ℚ := ∑ y, μ x s y

/-- The `SY`-record (marginal) of a weight on `X × S × Y`. -/
def syMarg (μ : X → S → Y → ℚ) (s : S) (y : Y) : ℚ := ∑ x, μ x s y

/-- The weight of the event `Q`. -/
def mass (Q : X → S → Y → Bool) (μ : X → S → Y → ℚ) : ℚ :=
  ∑ x, ∑ s, ∑ y, if Q x s y then μ x s y else 0

/-- For every `s`, the slice of `Q` at `s` does not depend on `x`, or does not depend on `y`. -/
def SplitCondition (Q : X → S → Y → Bool) : Prop :=
  ∀ s, (∀ x x' y, Q x s y = Q x' s y) ∨ (∀ x y y', Q x s y = Q x s y')

lemma mass_eq_sum_slices (Q : X → S → Y → Bool) (μ : X → S → Y → ℚ) :
    mass Q μ = ∑ s, ∑ x, ∑ y, if Q x s y then μ x s y else 0 := by
  unfold mass; exact Finset.sum_comm

lemma slice_of_indepY (Q : X → S → Y → Bool) (μ : X → S → Y → ℚ) (s : S)
    (h : ∀ x y y', Q x s y = Q x s y') :
    (∑ x, ∑ y, if Q x s y then μ x s y else 0) =
      ∑ x, if (∃ y, Q x s y = true) then xsMarg μ x s else 0 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · obtain ⟨y0, hy0⟩ := hx
    unfold xsMarg
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [h x y y0, hy0]; simp
  · push_neg at hx
    simp [hx]

lemma slice_of_indepX (Q : X → S → Y → Bool) (μ : X → S → Y → ℚ) (s : S)
    (h : ∀ x x' y, Q x s y = Q x' s y) :
    (∑ x, ∑ y, if Q x s y then μ x s y else 0) =
      ∑ y, if (∃ x, Q x s y = true) then syMarg μ s y else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · obtain ⟨x0, hx0⟩ := hy
    unfold syMarg
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h x x0 y, hx0]; simp
  · push_neg at hy
    simp [hy]

theorem mass_eq_of_split (Q : X → S → Y → Bool) (h : SplitCondition Q) (μ ν : X → S → Y → ℚ)
    (hxs : xsMarg μ = xsMarg ν) (hsy : syMarg μ = syMarg ν) : mass Q μ = mass Q ν := by
  rw [mass_eq_sum_slices, mass_eq_sum_slices]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases h s with h | h
  · rw [slice_of_indepX Q μ s h, slice_of_indepX Q ν s h, hsy]
  · rw [slice_of_indepY Q μ s h, slice_of_indepY Q ν s h, hxs]

lemma bool_core : ∀ (xy x'y xy1 x'y1 xy2 x'y2 x0y1 x0y2 : Bool), xy ≠ x'y → x0y1 ≠ x0y2 →
    xy.toNat + x'y1.toNat = xy1.toNat + x'y.toNat →
    xy.toNat + x'y2.toNat = xy2.toNat + x'y.toNat →
    x0y1.toNat + xy2.toNat = x0y2.toNat + xy1.toNat → False := by
  decide

lemma swap_witness (Q : X → S → Y → Bool) (s : S) {x x' y x0 y1 y2}
    (hx : Q x s y ≠ Q x' s y) (hy : Q x0 s y1 ≠ Q x0 s y2) :
    ∃ a b c d, (Q a s c).toNat + (Q b s d).toNat ≠ (Q a s d).toNat + (Q b s c).toNat := by
  by_contra hne
  push_neg at hne
  exact bool_core _ _ _ _ _ _ _ _ hx hy (hne x x' y y1) (hne x x' y y2) (hne x0 x y1 y2)

variable [DecidableEq X] [DecidableEq S] [DecidableEq Y]

/-- Unit mass at `(a, t, c)`. -/
def delta (a : X) (t : S) (c : Y) : X → S → Y → ℚ :=
  fun x s y => if x = a ∧ s = t ∧ y = c then 1 else 0

lemma xsMarg_delta (a : X) (t : S) (c : Y) (x : X) (s : S) :
    xsMarg (delta a t c) x s = if x = a ∧ s = t then 1 else 0 := by
  unfold xsMarg delta
  by_cases h : x = a ∧ s = t
  · simp [h]
  · simp only [h, if_false]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg]; tauto

lemma syMarg_delta (a : X) (t : S) (c : Y) (s : S) (y : Y) :
    syMarg (delta a t c) s y = if s = t ∧ y = c then 1 else 0 := by
  unfold syMarg delta
  by_cases h : s = t ∧ y = c
  · simp [h]
  · simp only [h, if_false]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg]; tauto

lemma mass_delta (Q : X → S → Y → Bool) (a : X) (t : S) (c : Y) :
    mass Q (delta a t c) = if Q a t c then 1 else 0 := by
  unfold mass delta
  rw [Finset.sum_eq_single a, Finset.sum_eq_single t, Finset.sum_eq_single c]
  · simp
  · intro y _ hy; simp [hy]
  · simp
  · intro s _ hs; refine Finset.sum_eq_zero fun y _ => ?_; simp [hs]
  · simp
  · intro x _ hx; refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun y _ => ?_
    simp [hx]
  · simp

lemma mass_add (Q : X → S → Y → Bool) (μ ν : X → S → Y → ℚ) :
    mass Q (fun x s y => μ x s y + ν x s y) = mass Q μ + mass Q ν := by
  simp only [mass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

lemma xsMarg_add (μ ν : X → S → Y → ℚ) :
    xsMarg (fun x s y => μ x s y + ν x s y) = fun x s => xsMarg μ x s + xsMarg ν x s := by
  funext x s; simp [xsMarg, Finset.sum_add_distrib]

lemma syMarg_add (μ ν : X → S → Y → ℚ) :
    syMarg (fun x s y => μ x s y + ν x s y) = fun s y => syMarg μ s y + syMarg ν s y := by
  funext s y; simp [syMarg, Finset.sum_add_distrib]

lemma swap_same_records (a b : X) (s : S) (c d : Y) :
    xsMarg (fun x t y => delta a s c x t y + delta b s d x t y) =
      xsMarg (fun x t y => delta a s d x t y + delta b s c x t y) ∧
    syMarg (fun x t y => delta a s c x t y + delta b s d x t y) =
      syMarg (fun x t y => delta a s d x t y + delta b s c x t y) := by
  constructor
  · rw [xsMarg_add, xsMarg_add]; funext x t; simp only [xsMarg_delta]
  · rw [syMarg_add, syMarg_add]; funext t y; simp only [syMarg_delta]; ring

lemma delta_nonneg (a : X) (t : S) (c : Y) (x : X) (s : S) (y : Y) : 0 ≤ delta a t c x s y := by
  unfold delta; split_ifs <;> norm_num

theorem split_iff_records_determine_mass (Q : X → S → Y → Bool) :
    SplitCondition Q ↔
      ∀ μ ν : X → S → Y → ℚ, (∀ x s y, 0 ≤ μ x s y) → (∀ x s y, 0 ≤ ν x s y) →
        xsMarg μ = xsMarg ν → syMarg μ = syMarg ν → mass Q μ = mass Q ν := by
  refine ⟨fun h μ ν _ _ => mass_eq_of_split Q h μ ν, fun h => ?_⟩
  by_contra hns
  simp only [SplitCondition, not_forall, not_or] at hns
  obtain ⟨s, ⟨x, x', y, hx⟩, ⟨x0, y1, y2, hy⟩⟩ := hns
  obtain ⟨a, b, c, d, hne⟩ := swap_witness Q s hx hy
  obtain ⟨hxs, hsy⟩ := swap_same_records a b s c d
  have heq := h _ _ (fun x t y => add_nonneg (delta_nonneg _ _ _ _ _ _) (delta_nonneg _ _ _ _ _ _))
    (fun x t y => add_nonneg (delta_nonneg _ _ _ _ _ _) (delta_nonneg _ _ _ _ _ _)) hxs hsy
  rw [mass_add, mass_add, mass_delta, mass_delta, mass_delta, mass_delta] at heq
  apply hne
  revert heq
  cases Q a s c <;> cases Q b s d <;> cases Q a s d <;> cases Q b s c <;> norm_num

end Criterion

/-! ## 2. Monotone critical decomposition -/

section Critical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weight of an event on configurations.  A configuration is what one demand produces, and `w` is the joint law of
the parts; nothing assumes them independent.  With `E` a success question, `P w E` is the reliability. -/
def P (w : (ι → Bool) → ℚ) (E : (ι → Bool) → Bool) : ℚ := ∑ ω, if E ω then w ω else 0

/-- Set part `i` to `b`. -/
def setPart (i : ι) (b : Bool) (ω : ι → Bool) : ι → Bool := Function.update ω i b

/-- Part `i` is critical for `Q` at `ω`: `Q` holds with `i` working and fails without it, the other parts as in `ω`. -/
def critical (Q : (ι → Bool) → Bool) (i : ι) (ω : ι → Bool) : Bool :=
  Q (setPart i true ω) && !Q (setPart i false ω)

lemma setPart_self {i : ι} {ω : ι → Bool} {b : Bool} (h : ω i = b) : setPart i b ω = ω := by
  subst h; exact Function.update_eq_self i ω

lemma setPart_false_le (i : ι) (ω : ι → Bool) : setPart i false ω ≤ ω := by
  intro j
  by_cases hj : j = i
  · subst hj; simp [setPart]
  · simp [setPart, Function.update_of_ne hj]

theorem critical_decomposition (w : (ι → Bool) → ℚ) (Q : (ι → Bool) → Bool) (hQ : Monotone Q)
    (i : ι) :
    P w Q = P w (fun ω => Q (setPart i false ω)) + P w (fun ω => ω i && critical Q i ω) := by
  unfold P
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  dsimp only
  rcases Bool.eq_false_or_eq_true (ω i) with hω | hω
  swap
  · simp only [setPart_self hω, hω, Bool.false_and]; simp
  · have hmono : Q (setPart i false ω) ≤ Q ω := hQ (setPart_false_le i ω)
    simp only [critical, setPart_self hω, Bool.true_and]
    rcases Bool.eq_false_or_eq_true (Q (setPart i false ω)) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (Q ω) with h2 | h2 <;> simp [h1, h2, hω] at hmono ⊢ <;>
        exact absurd hmono (by decide)

theorem or_increment (w : (ι → Bool) → ℚ) {a b : ι} (hab : a ≠ b) :
    P w (fun ω => ω a || ω b) - P w (fun ω => ω a) = P w (fun ω => ω b && !ω a) := by
  have hmono : Monotone (fun ω : ι → Bool => ω a || ω b) := by
    intro ω ω' h
    have ha := h a; have hb := h b
    simp only
    cases h1 : ω a <;> cases h2 : ω' a <;> cases h3 : ω b <;> cases h4 : ω' b <;> simp_all
  have hd := critical_decomposition w _ hmono b
  have h1 : (fun ω : ι → Bool => (setPart b false ω) a || (setPart b false ω) b) =
      fun ω => ω a := by
    funext ω; simp [setPart, Function.update_of_ne hab]
  have h2 : (fun ω : ι → Bool => ω b && critical (fun ω => ω a || ω b) b ω) =
      fun ω => ω b && !ω a := by
    funext ω; simp [critical, setPart, Function.update_of_ne hab]
  rw [h1, h2] at hd
  linarith

end Critical

/-! ## 3. Two questions on four parts: `X = A`, `S = (B, C)`, `Y = D` -/

section Example

/-- `Q1 = AB ∨ CD ∨ CB`, with `s = (B, C)`. -/
def Q1 (a : Bool) (s : Bool × Bool) (d : Bool) : Bool := a && s.1 || s.2 && d || s.2 && s.1

/-- `Q0 = AB ∨ CD`, with `s = (B, C)`. -/
def Q0 (a : Bool) (s : Bool × Bool) (d : Bool) : Bool := a && s.1 || s.2 && d

theorem split_Q1 : SplitCondition Reliability.Q1 := by
  rintro ⟨b, c⟩
  cases b <;> cases c <;> decide

theorem not_split_Q0 : ¬ SplitCondition Reliability.Q0 := by
  intro h
  rcases h (true, true) with h | h
  · exact absurd (h false true false) (by decide)
  · exact absurd (h false false true) (by decide)

end Example

end Cascade.Records.Determination.Reliability
