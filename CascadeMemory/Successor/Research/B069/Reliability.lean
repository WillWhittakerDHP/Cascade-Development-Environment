import Mathlib

/-!
# B069: record-determined questions, critical decomposition, a separating example

Finite and elementary throughout.  A *law* (weight) on a finite type is a function into `ℚ`;
the probability of an event `E` is the sum of the weight over `E`.

1. `split_iff_records_determine_mass`: a Boolean question `Q x s y` on `X × S × Y` is
   *record-determined* (its mass is fixed by the `XS`-marginal and the `SY`-marginal, over all
   nonnegative laws) iff for every `s` the slice `Q (·) s (·)` ignores `x` or ignores `y`
   (`SplitCondition`, the one predicate kept for this notion).  The same holds for signed
   weights: `mass_eq_of_split` needs no nonnegativity, and the converse needs agreement on
   nonnegative laws only.
2. `critical_decomposition`: for monotone `Q` on configurations `ι → Bool`,
   `P(Q) = P(Q ∘ set i false) + P(ω i ∧ critical i ω)`; corollary `P(A∨B) − P(A) = P(B ∧ ¬A)`.
3. The four-part parity example `n k`, its marginals and counts, and the instantiation of 1.
-/

namespace B069.Reliability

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

/-- For every `s`, the slice of `Q` at `s` does not depend on `x`, or does not depend on `y`.

This is the one predicate for a *record-determined* question, one whose weight is fixed by the
`XS`- and `SY`-records.  What it says about laws is stated as theorems: under it any two weights,
signed or not, with the same two records give `Q` the same weight (`mass_eq_of_split`), and it
holds as soon as that is so for **nonnegative** laws (`split_iff_records_determine_mass`). -/
def SplitCondition (Q : X → S → Y → Bool) : Prop :=
  ∀ s, (∀ x x' y, Q x s y = Q x' s y) ∨ (∀ x y y', Q x s y = Q x s y')

lemma mass_eq_sum_slices (Q : X → S → Y → Bool) (μ : X → S → Y → ℚ) :
    mass Q μ = ∑ s, ∑ x, ∑ y, if Q x s y then μ x s y else 0 := by
  unfold mass; exact Finset.sum_comm

/-- A slice ignoring `y` is read off the `XS`-record. -/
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

/-- A slice ignoring `x` is read off the `SY`-record. -/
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

/-- Under the split condition the two records determine the weight of `Q`, in the stronger signed
form: no nonnegativity is required of the two weights. -/
theorem mass_eq_of_split (Q : X → S → Y → Bool) (h : SplitCondition Q) (μ ν : X → S → Y → ℚ)
    (hxs : xsMarg μ = xsMarg ν) (hsy : syMarg μ = syMarg ν) : mass Q μ = mass Q ν := by
  rw [mass_eq_sum_slices, mass_eq_sum_slices]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases h s with h | h
  · rw [slice_of_indepX Q μ s h, slice_of_indepX Q ν s h, hsy]
  · rw [slice_of_indepY Q μ s h, slice_of_indepY Q ν s h, hxs]

/-- The Boolean core: if rows `x, x'` differ at column `y` and row `x0` differs between columns
`y1, y2`, then the three additivity equations below cannot all hold. -/
lemma bool_core : ∀ (xy x'y xy1 x'y1 xy2 x'y2 x0y1 x0y2 : Bool), xy ≠ x'y → x0y1 ≠ x0y2 →
    xy.toNat + x'y1.toNat = xy1.toNat + x'y.toNat →
    xy.toNat + x'y2.toNat = xy2.toNat + x'y.toNat →
    x0y1.toNat + xy2.toNat = x0y2.toNat + xy1.toNat → False := by
  decide

/-- Witnesses for the swap: a slice depending on both `x` and `y` has a `2 × 2` minor on which the
two diagonals carry different numbers of `true`s. -/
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

/-- The `2 × 2` swap: `δ(a,s,c) + δ(b,s,d)` and `δ(a,s,d) + δ(b,s,c)` have the same `XS`- and
`SY`-marginals (both nonnegative). -/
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

/-- **Overlap coupling criterion.**  `Q` satisfies the split condition iff it is record-determined:
any two **nonnegative** laws with the same `XS`- and `SY`-marginals give `Q` the same weight.

Each direction is stated in its stronger form.  (⇒) is `mass_eq_of_split`, which holds for signed
weights too.  (⇐) asks for agreement over nonnegative laws only: a slice depending on both `x` and
`y` has a `2 × 2` swap of unit masses that keeps both records and changes the weight.  So the
criterion for signed weights is the same condition. -/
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

/-- Weight of an event on configurations. -/
def P (w : (ι → Bool) → ℚ) (E : (ι → Bool) → Bool) : ℚ := ∑ ω, if E ω then w ω else 0

/-- Set part `i` to `b`. -/
def setPart (i : ι) (b : Bool) (ω : ι → Bool) : ι → Bool := Function.update ω i b

/-- Part `i` is critical for `Q` at `ω`. -/
def critical (Q : (ι → Bool) → Bool) (i : ι) (ω : ι → Bool) : Bool :=
  Q (setPart i true ω) && !Q (setPart i false ω)

lemma setPart_self {i : ι} {ω : ι → Bool} {b : Bool} (h : ω i = b) : setPart i b ω = ω := by
  subst h; exact Function.update_eq_self i ω

lemma setPart_false_le (i : ι) (ω : ι → Bool) : setPart i false ω ≤ ω := by
  intro j
  by_cases hj : j = i
  · subst hj; simp [setPart]
  · simp [setPart, Function.update_of_ne hj]

/-- **Critical decomposition** (any signed weights; `Q` monotone). -/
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
      rcases Bool.eq_false_or_eq_true (Q ω) with h2 | h2 <;> simp [h1, h2, hω] at hmono ⊢ <;> exact absurd hmono (by decide)

/-- Corollary for a two-part disjunction `A ∨ B` (parts `a ≠ b`). -/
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

/-! ## 3. The separating example -/

section Example

/-- The count of demands on configuration `(A,B,C,D)`: `k` on even parity, `10 - k` on odd. -/
def n (k : ℕ) (a b c d : Bool) : ℕ :=
  if (a.toNat + b.toNat + c.toNat + d.toNat) % 2 = 0 then k else 10 - k

/-- The count of an event. -/
def count (k : ℕ) (E : Bool → Bool → Bool → Bool → Bool) : ℕ :=
  ∑ a, ∑ b, ∑ c, ∑ d, if E a b c d then n k a b c d else 0

theorem count_total (k : ℕ) (hk : k ≤ 10) : count k (fun _ _ _ _ => true) = 80 := by
  simp [count, n, Fintype.sum_bool]; omega

/-- (a) Every 3-coordinate marginal is the constant 10. -/
theorem marginal_ABC (k : ℕ) (hk : k ≤ 10) (a b c : Bool) : ∑ d, n k a b c d = 10 := by
  cases a <;> cases b <;> cases c <;> simp [n, Fintype.sum_bool] <;> omega

theorem marginal_ABD (k : ℕ) (hk : k ≤ 10) (a b d : Bool) : ∑ c, n k a b c d = 10 := by
  cases a <;> cases b <;> cases d <;> simp [n, Fintype.sum_bool] <;> omega

theorem marginal_ACD (k : ℕ) (hk : k ≤ 10) (a c d : Bool) : ∑ b, n k a b c d = 10 := by
  cases a <;> cases c <;> cases d <;> simp [n, Fintype.sum_bool] <;> omega

theorem marginal_BCD (k : ℕ) (hk : k ≤ 10) (b c d : Bool) : ∑ a, n k a b c d = 10 := by
  cases b <;> cases c <;> cases d <;> simp [n, Fintype.sum_bool] <;> omega

/-- (b) -/
theorem count_AB_or_CD (k : ℕ) (hk : k ≤ 10) :
    count k (fun a b c d => a && b || c && d) = 40 - k := by
  simp [count, n, Fintype.sum_bool]; omega

/-- (c) -/
theorem count_AB_or_CD_or_CB (k : ℕ) (hk : k ≤ 10) :
    count k (fun a b c d => a && b || c && d || c && b) = 40 := by
  simp [count, n, Fintype.sum_bool]; omega

/-- (d) -/
theorem count_AB_and_CD (k : ℕ) :
    count k (fun a b c d => a && b && (c && d)) = k := by
  simp [count, n, Fintype.sum_bool]

theorem count_CB_only (k : ℕ) :
    count k (fun a b c d => c && b && !(a && b) && !(c && d)) = k := by
  simp [count, n, Fintype.sum_bool]

/-! ### Instantiating the criterion: `X = A`, `S = (B, C)`, `Y = D`. -/

/-- `Q1 = AB ∨ CD ∨ CB`, with `s = (B, C)`. -/
def Q1 (a : Bool) (s : Bool × Bool) (d : Bool) : Bool := a && s.1 || s.2 && d || s.2 && s.1

/-- `Q0 = AB ∨ CD`, with `s = (B, C)`. -/
def Q0 (a : Bool) (s : Bool × Bool) (d : Bool) : Bool := a && s.1 || s.2 && d

/-- `Q1` is record-determined: by `mass_eq_of_split`, the `ABC`- and `BCD`-records fix its
weight. -/
theorem split_Q1 : SplitCondition Q1 := by
  rintro ⟨b, c⟩
  cases b <;> cases c <;> decide

/-- `Q0` is not record-determined; `Q0_separated` exhibits two laws with the same records and
different weights. -/
theorem not_split_Q0 : ¬ SplitCondition Q0 := by
  intro h
  rcases h (true, true) with h | h
  · exact absurd (h false true false) (by decide)
  · exact absurd (h false false true) (by decide)

/-- The parity example as a law on `X × S × Y`. -/
def nLaw (k : ℕ) (a : Bool) (s : Bool × Bool) (d : Bool) : ℚ := (n k a s.1 s.2 d : ℚ)

theorem nLaw_xsMarg (k : ℕ) (hk : k ≤ 10) : xsMarg (nLaw k) = fun _ _ => 10 := by
  funext a s
  have := marginal_ABC k hk a s.1 s.2
  simp only [xsMarg, nLaw]
  exact_mod_cast this

theorem nLaw_syMarg (k : ℕ) (hk : k ≤ 10) : syMarg (nLaw k) = fun _ _ => 10 := by
  funext s d
  have := marginal_BCD k hk s.1 s.2 d
  simp only [syMarg, nLaw]
  exact_mod_cast this

theorem nLaw_mass_Q0 (k : ℕ) (hk : k ≤ 10) : mass Q0 (nLaw k) = 40 - k := by
  have h := count_AB_or_CD k hk
  have : mass Q0 (nLaw k) = (count k (fun a b c d => a && b || c && d) : ℚ) := by
    simp [mass, nLaw, count, Q0, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [this, h]; push_cast [Nat.cast_sub (by omega : k ≤ 40)]; ring

theorem nLaw_mass_Q1 (k : ℕ) (hk : k ≤ 10) : mass Q1 (nLaw k) = 40 := by
  have h := count_AB_or_CD_or_CB k hk
  have : mass Q1 (nLaw k) = (count k (fun a b c d => a && b || c && d || c && b) : ℚ) := by
    simp [mass, nLaw, count, Q1, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [this, h]; norm_num

/-- Concrete witness: `nLaw 0` and `nLaw 10` share both records but give `Q0` weights 40 and 30. -/
theorem Q0_separated :
    xsMarg (nLaw 0) = xsMarg (nLaw 10) ∧ syMarg (nLaw 0) = syMarg (nLaw 10) ∧
      mass Q0 (nLaw 0) ≠ mass Q0 (nLaw 10) := by
  refine ⟨by rw [nLaw_xsMarg 0 (by norm_num), nLaw_xsMarg 10 le_rfl],
    by rw [nLaw_syMarg 0 (by norm_num), nLaw_syMarg 10 le_rfl], ?_⟩
  rw [nLaw_mass_Q0 0 (by norm_num), nLaw_mass_Q0 10 le_rfl]; norm_num

end Example

end B069.Reliability
