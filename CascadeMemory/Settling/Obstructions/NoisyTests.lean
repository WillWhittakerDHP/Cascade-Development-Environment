import CascadeMemory.Settling.Obstructions.Inseparability

/-!
# Obstructions to settling with noisy tests

A test gives each outcome with a chance that depends on the case, and repeated readings are independent.  With
finitely many cases and outcomes and some response available, strategies using the accessible tests can make the chance
of an unacceptable response as small as one likes in every case iff every nonempty set of cases on which the accessible
tests have the same chances has a common acceptable response (`exists_error_le_iff`).  It is also enough to have, for
each case `x` and each `δ > 0`, a strategy that may decline to respond, and that in every case, except with chance at
most `δ`, declines or responds acceptably, and does not decline in the case `x` (`exists_error_le_iff_pointwise`).  If
every outcome has a positive chance and the cases have no common acceptable response, no strategy avoids error
altogether (`exists_error_pos`).  If also the cases and the accessible tests are finitely many, then for each `n` some
`ε > 0` bounds from below the greatest error of every strategy within `n` readings (`exists_error_bound`).
-/

set_option autoImplicit false

namespace Cascade.Settling

open _root_.Inquiry.Resolution Finset
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type} [Fintype O] {R : X → Y → Prop} {K : ι → X → O → ℝ} {A : Set ι}

open Classical in
/-- The chance that `σ` ends in a response unacceptable at `x`, when test `i` gives outcome `o` with chance `K i x o`,
independently at each reading. -/
noncomputable def _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.error (R : X → Y → Prop)
    (K : ι → X → O → ℝ) : Tree ι O Y → X → ℝ
  | .done y, x => if R x y then 0 else 1
  | .ask i k, x => ∑ o, K i x o * (k o).error R K x

theorem _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.error_nonneg (h0 : ∀ i x o, 0 ≤ K i x o)
    (x : X) : ∀ σ : Tree ι O Y, 0 ≤ σ.error R K x
  | .done y => by rw [Tree.error]; split_ifs <;> simp
  | .ask i k => sum_nonneg fun o _ => mul_nonneg (h0 i x o) ((k o).error_nonneg h0 x)

theorem one_le_sum_error (h0 : ∀ i x o, 0 ≤ K i x o) (h1 : ∀ i x, ∑ o, K i x o = 1) {Δ : Finset X} (hne : Δ.Nonempty)
    (hsep : Inseparable K A Δ) (hno : (Δ : Set X) ∉ mentionSome R) :
    ∀ (σ : Tree ι O Y) (n : ℕ), σ.Within A n → 1 ≤ ∑ x ∈ Δ, σ.error R K x
  | .done y, _, _ => by
    obtain ⟨x, hx, hy⟩ : ∃ x ∈ Δ, ¬ R x y := by
      by_contra! h
      exact hno ⟨y, h⟩
    calc (1 : ℝ) = Tree.error R K (.done y) x := by simp [Tree.error, hy]
      _ ≤ _ := single_le_sum (fun x _ => Tree.error_nonneg h0 x _) hx
  | .ask i k, 0, hw => hw.elim
  | .ask i k, n + 1, hw => by
    obtain ⟨d, hd⟩ := hne
    calc (1 : ℝ) = ∑ o, K i d o * 1 := by simp [h1]
      _ ≤ ∑ o, K i d o * ∑ x ∈ Δ, Tree.error R K (k o) x := sum_le_sum fun o _ =>
        mul_le_mul_of_nonneg_left (one_le_sum_error h0 h1 ⟨d, hd⟩ hsep hno (k o) n (hw.2 o)) (h0 i d o)
      _ = _ := by
        simp only [mul_sum, Tree.error]
        rw [sum_comm]
        exact sum_congr rfl fun x hx => sum_congr rfl fun o _ => by rw [hsep i hw.1 d hd x hx]

/-- The affinity of the chances test `i` has at two cases. -/
noncomputable def affinity (K : ι → X → O → ℝ) (x x' : X) (i : ι) : ℝ := ∑ o, √(K i x o) * √(K i x' o)

theorem affinity_nonneg (x x' : X) (i : ι) : 0 ≤ affinity K x x' i := sum_nonneg fun _ _ => by positivity

theorem affinity_le_one (h0 : ∀ i x o, 0 ≤ K i x o) (h1 : ∀ i x, ∑ o, K i x o = 1) (x x' : X) (i : ι) :
    affinity K x x' i ≤ 1 ∧ (affinity K x x' i = 1 → K i x = K i x') := by
  have h : ∑ o, (√(K i x o) - √(K i x' o)) ^ 2 = 2 - 2 * affinity K x x' i := by
    simp only [sub_sq, Real.sq_sqrt (h0 _ _ _), sum_add_distrib, sum_sub_distrib, h1, affinity, mul_sum]
    ring_nf
  have hn := sum_nonneg fun o (_ : o ∈ univ) => sq_nonneg (√(K i x o) - √(K i x' o))
  refine ⟨by linarith, fun ha => funext fun o => ?_⟩
  have := (sum_eq_zero_iff_of_nonneg fun o _ => sq_nonneg _).1 (h.trans (by rw [ha]; ring)) o (mem_univ o)
  exact (Real.sqrt_inj (h0 _ _ _) (h0 _ _ _)).1 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

theorem exists_sum_error_le [Fintype X] [Nonempty X] (h0 : ∀ i x o, 0 ≤ K i x o) {c : X → X → ℝ}
    (hc : ∀ x x', 0 ≤ c x x')
    {y : X → Y} (hy : ∀ x x', ¬ R x (y x') → c x x' = 1) :
    ∀ (l : List ι), (∀ i ∈ l, i ∈ A) → ∀ w : X → ℝ, (∀ x, 0 ≤ w x) →
      ∃ σ : Tree ι O Y, σ.Within A l.length ∧
        ∑ x, w x * σ.error R K x ≤ ∑ x, ∑ x', c x x' * (√(w x) * √(w x')) * (l.map (affinity K x x')).prod
  | [], _, w, hw => by
    -- respond for a case of greatest likelihood
    obtain ⟨m, hm⟩ := Finite.exists_max w
    refine ⟨.done (y m), trivial, sum_le_sum fun x _ => le_trans ?_ (single_le_sum (fun x' _ => ?_) (mem_univ m))⟩
    · by_cases h : R x (y m)
      · simpa [Tree.error, h] using mul_nonneg (hc x m) (by positivity)
      · simpa [Tree.error, h, hy x m h] using
          (Real.mul_self_sqrt (hw x)).symm.le.trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hm x)) (Real.sqrt_nonneg _))
    · simpa using mul_nonneg (hc x x') (by positivity)
  | i :: l, hl, w, hw => by
    choose k hk hs using fun o => exists_sum_error_le h0 hc hy l (fun j hj => hl j (by simp [hj]))
        (fun x => w x * K i x o)
      fun x => mul_nonneg (hw x) (h0 i x o)
    refine ⟨.ask i k, ⟨hl i (by simp), hk⟩, ?_⟩
    calc _ = ∑ o, ∑ x, w x * K i x o * Tree.error R K (k o) x := by
          rw [sum_comm]; simp only [Tree.error, mul_sum, mul_assoc]
      _ ≤ _ := sum_le_sum fun o _ => hs o
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun x' _ => ?_
        simp only [Real.sqrt_mul (hw _), List.map_cons, List.prod_cons]
        rw [affinity, sum_mul, mul_sum]
        exact sum_congr rfl fun o _ => by ring

theorem exists_error_le_iff [Finite X] [Nonempty Y] (h0 : ∀ i x o, 0 ≤ K i x o) (h1 : ∀ i x, ∑ o, K i x o = 1) :
    (∀ δ > 0, ∃ (σ : Tree ι O Y) (n : ℕ), σ.Within A n ∧ ∀ x, σ.error R K x ≤ δ) ↔
      ∀ Δ : Set X, Δ.Nonempty → Inseparable K A Δ → Δ ∈ mentionSome R := by
  classical
  have := Fintype.ofFinite X
  refine ⟨fun h Δ hne hsep => ?_, fun h δ hδ => ?_⟩
  · by_contra hno
    obtain ⟨σ, n, hw, hs⟩ := h (1 / (Fintype.card X + 1)) (by positivity)
    have h2 := one_le_sum_error (Δ := Δ.toFinset) h0 h1 (by simpa) (by simpa) (by simpa) σ n hw
    have h3 := h2.trans ((sum_le_univ_sum_of_nonneg fun x => Tree.error_nonneg h0 x σ).trans
        (sum_le_sum fun x _ => hs x))
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, le_div_iff₀ (by positivity)] at h3
    linarith
  · obtain hX | hX := isEmpty_or_nonempty X
    · exact ⟨.done (Classical.arbitrary Y), 0, trivial, fun x => hX.elim x⟩
    choose y hy using fun x : X => h {x' | ∀ i ∈ A, K i x' = K i x} ⟨x, fun _ _ => rfl⟩
      fun i hi a ha b hb => (ha i hi).trans (hb i hi).symm
    let c : X → X → ℝ := fun x x' => if ∀ i ∈ A, K i x = K i x' then 0 else 1
    choose f hfA hf using fun p : {p : X × X // ¬ ∀ i ∈ A, K i p.1 = K i p.2} => by simpa using p.2
    let l := univ.toList.map f
    have hP (x x' : X) : Filter.Tendsto (fun m : ℕ => c x x' * (l.map (affinity K x x')).prod ^ m) .atTop (nhds 0) := by
      by_cases hx : ∀ i ∈ A, K i x = K i x'
      · simp [c, if_pos hx]
      · rw [← mul_zero (c x x')]
        refine (tendsto_pow_atTop_nhds_zero_of_lt_one (List.prod_nonneg ?_) ?_).const_mul _
        · simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact affinity_nonneg x x' i
        · have := (affinity_le_one h0 h1 x x' (f ⟨(x, x'), hx⟩))
          simp only [l, List.map_map, prod_map_toList]
          rw [← mul_prod_erase _ _ (mem_univ ⟨(x, x'), hx⟩)]
          exact mul_lt_one_of_nonneg_of_lt_one_left (affinity_nonneg ..) (this.1.lt_of_ne fun e => hf _ (this.2 e))
            (prod_le_one₀ (fun _ _ => affinity_nonneg ..) fun _ _ => (affinity_le_one h0 h1 ..).1)
    have := tendsto_finsetSum univ fun x _ => tendsto_finsetSum univ fun x' _ => hP x x'
    simp only [sum_const_zero] at this
    obtain ⟨m, hm⟩ := (this.eventually_lt_const hδ).exists
    obtain ⟨σ, hw, hs⟩ := exists_sum_error_le (A := A) (R := R) (y := y) h0 (c := c)
      (fun x x' => by dsimp only [c]; split_ifs <;> simp) (fun x x' hR => if_neg fun hx => hR (hy x' x hx))
      (List.replicate m l).flatten (by simp only [List.mem_flatten, List.mem_replicate, l]; rintro i ⟨_, ⟨-, rfl⟩, hi⟩
                                       obtain ⟨p, -, rfl⟩ := List.mem_map.1 hi; exact hfA p) (fun _ => 1) (by simp)
    refine ⟨σ, _, hw, fun x => ?_⟩
    simp only [one_mul, Real.sqrt_one, mul_one, List.map_flatten, List.map_replicate, List.prod_flatten,
      List.prod_replicate] at hs
    exact (single_le_sum (fun x _ => Tree.error_nonneg h0 x σ) (mem_univ x)).trans (hs.trans hm.le)

/-- The demand on a strategy for the case `x`: the response `none` declines, and is acceptable except at `x`. -/
def orDecline (R : X → Y → Prop) (x x' : X) (o : Option Y) : Prop := o.elim (x' ≠ x) (R x')

theorem exists_error_le_iff_pointwise [Finite X] [Nonempty Y] (h0 : ∀ i x o, 0 ≤ K i x o)
    (h1 : ∀ i x, ∑ o, K i x o = 1) :
    (∀ δ > 0, ∃ (σ : Tree ι O Y) (n : ℕ), σ.Within A n ∧ ∀ x, σ.error R K x ≤ δ) ↔
      ∀ x, ∀ δ > 0, ∃ (σ : Tree ι O (Option Y)) (n : ℕ), σ.Within A n ∧ ∀ x', σ.error (orDecline R x) K x' ≤ δ := by
  simp only [exists_error_le_iff h0 h1]
  refine ⟨fun h x Δ hne hs => (h Δ hne hs).imp' some fun _ hy => hy, fun h Δ ⟨x, hx⟩ hs => ?_⟩
  obtain ⟨_ | y, hy⟩ := h x Δ ⟨x, hx⟩ hs
  exacts [(hy x hx rfl).elim, ⟨y, hy⟩]

theorem exists_error_pos [Nonempty O] (h0 : ∀ i x o, 0 ≤ K i x o) (hK : ∀ i ∈ A, ∀ x o, 0 < K i x o) {Γ : Set X}
    (hΓ : Γ ∉ mentionSome R) : ∀ (σ : Tree ι O Y) (n : ℕ), σ.Within A n → ∃ x ∈ Γ, 0 < σ.error R K x
  | .done y, _, _ => by
    obtain ⟨x, hx, hy⟩ : ∃ x ∈ Γ, ¬ R x y := by
      by_contra! h
      exact hΓ ⟨y, h⟩
    exact ⟨x, hx, by simp [Tree.error, hy]⟩
  | .ask _ _, 0, h => h.elim
  | .ask i k, n + 1, ⟨hi, hk⟩ => by
    obtain ⟨o⟩ := ‹Nonempty O›
    obtain ⟨x, hx, he⟩ := exists_error_pos h0 hK hΓ (k o) n (hk o)
    exact ⟨x, hx, (mul_pos (hK i hi x o) he).trans_le
      (single_le_sum (f := fun o => K i x o * Tree.error R K (k o) x)
        (fun o _ => mul_nonneg (h0 i x o) (Tree.error_nonneg h0 x (k o))) (mem_univ o))⟩

theorem exists_error_bound [Finite X] [Nonempty O] (hA : A.Finite) (h0 : ∀ i x o, 0 ≤ K i x o)
    (hK : ∀ i ∈ A, ∀ x o, 0 < K i x o) {Γ : Set X} (hΓ : Γ ∉ mentionSome R) (n : ℕ) :
    ∃ ε > (0 : ℝ), ∀ σ : Tree ι O Y, σ.Within A n → ∃ x ∈ Γ, ε ≤ σ.error R K x := by
  -- a lower bound `c` of the chances; the error is at least `c ^ n`
  obtain ⟨c, hc, hc1, hcK⟩ : ∃ c > (0 : ℝ), c ≤ 1 ∧ ∀ i ∈ A, ∀ x o, c ≤ K i x o := by
    have := hA.to_subtype
    obtain ⟨p, hp⟩ := Finite.exists_min fun p : Option (A × X × O) => p.elim 1 fun p => K p.1 p.2.1 p.2.2
    refine ⟨_, ?_, hp none, fun i hi x o => hp (some (⟨i, hi⟩, x, o))⟩
    obtain _ | p := p
    · exact one_pos
    · exact hK _ p.1.2 _ _
  refine ⟨c ^ n, pow_pos hc n, fun σ => ?_⟩
  induction σ generalizing n with
  | done y =>
    intro _
    obtain ⟨x, hx, hy⟩ : ∃ x ∈ Γ, ¬ R x y := by
      by_contra! h
      exact hΓ ⟨y, h⟩
    exact ⟨x, hx, by simpa [Tree.error, hy] using pow_le_one₀ hc.le hc1⟩
  | ask i k ih =>
    intro hw
    obtain _ | n := n
    · exact hw.elim
    obtain ⟨o⟩ := ‹Nonempty O›
    obtain ⟨x, hx, he⟩ := ih o n (hw.2 o)
    refine ⟨x, hx, ?_⟩
    rw [pow_succ']
    exact (mul_le_mul (hcK i hw.1 x o) he (by positivity) (h0 i x o)).trans
      (single_le_sum (f := fun o => K i x o * Tree.error R K (k o) x)
        (fun o _ => mul_nonneg (h0 i x o) (Tree.error_nonneg h0 x (k o))) (mem_univ o))

end Cascade.Settling
