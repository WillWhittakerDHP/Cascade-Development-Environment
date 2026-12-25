import CascadeMemory.Answer.Field.Repricing.JointInstructions

/-!
# A bound on the states withdrawal needs

Two price lists show the same field after every withdrawal when they have the same infinite prices and, for every two
explanations `e` and `f`, the same comparisons of `c e` and prices of reports that `e` alone rejects with `c f` and
prices of reports that `f` alone rejects (`withdrawal_record_eq`).  This is sufficient and not necessary: two
explanations with one answer may compare differently and leave the field as it is
(`withdrawal_comparisons_not_necessary`).

`card_signs_le` bounds the number of sign patterns that finitely many affine functions take on a real space of finite
dimension.  So with `n` reports and `m` explanations the record of `withdrawals_iff` takes at most
`2 ^ n * (2 * (m ^ 2 * 2 ^ n) + 1) ^ n` values, whatever the fixed costs (`card_withdrawal_records_le`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Repricing.Overwrites
open Finset Function Module

section Signs
variable {V κ : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq κ]

/-- The signs at `x` of the functions with index in `s`. -/
noncomputable def signs (f : κ → V →ᵃ[ℝ] ℝ) (s : Finset κ) (x : V) : κ → SignType :=
  fun k => if k ∈ s then SignType.sign (f k x) else 0

theorem signs_insert (f : κ → V →ᵃ[ℝ] ℝ) {s : Finset κ} {k : κ} (x : V) :
    signs f (insert k s) x = update (signs f s x) k (SignType.sign (f k x)) := by
  funext j; by_cases hj : j = k
  · subst hj; simp [signs]
  · simp [signs, hj]

theorem exists_zero_between (f : κ → V →ᵃ[ℝ] ℝ) {s : Finset κ} {k : κ} (A : AffineSubspace ℝ V) {x y : V} (hx : x ∈ A)
    (hy : y ∈ A) (h : signs f s x = signs f s y) (h1 : 0 < f k x) (h2 : f k y < 0) :
    ∃ z ∈ A, f k z = 0 ∧ signs f s z = signs f s x := by
  have hd : 0 < f k x - f k y := by linarith
  let t := f k x / (f k x - f k y)
  have ht0 : 0 < t := div_pos h1 hd
  have ht1 : 0 < 1 - t := by
    have : 1 - t = - f k y / (f k x - f k y) := by simp only [t]; field_simp; ring
    rw [this]; exact div_pos (by linarith) hd
  have val (j : κ) : f j (AffineMap.lineMap x y t) = (1 - t) * f j x + t * f j y := by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]; simp
  refine ⟨AffineMap.lineMap x y t, AffineMap.lineMap_mem t hx hy, ?_, funext fun j => ?_⟩
  · rw [val]; simp only [t]; field_simp; ring
  · have := congrFun h j
    simp only [signs] at this ⊢
    split_ifs with hj
    · rw [if_pos hj, if_pos hj] at this
      rw [val]
      rcases lt_trichotomy (f j x) 0 with h0 | h0 | h0
      · rw [sign_neg h0] at this ⊢
        have := sign_eq_neg_one_iff.1 this.symm
        exact sign_neg (by nlinarith)
      · rw [h0, sign_zero] at this ⊢
        simp [sign_eq_zero_iff.1 this.symm]
      · rw [sign_pos h0] at this ⊢
        have := sign_eq_one_iff.1 this.symm
        exact sign_pos (by positivity)
    · rfl

theorem card_signs_le [Finite κ] [FiniteDimensional ℝ V] (f : κ → V →ᵃ[ℝ] ℝ) (s : Finset κ) (A : AffineSubspace ℝ V)
    (d : ℕ) (hd : finrank ℝ A.direction ≤ d) : (signs f s '' A).ncard ≤ (2 * #s + 1) ^ d := by
  induction s using Finset.induction_on generalizing A d with
  | empty =>
    have : signs f ∅ '' A ⊆ {0} := by rintro _ ⟨x, -, rfl⟩; funext k; simp [signs]
    simpa using Set.ncard_le_ncard this
  | insert k s hk ih =>
    classical
    let H : AffineSubspace ℝ V := (AffineSubspace.mk' (0 : ℝ) ⊥).comap (f k)
    have hH (x : V) : x ∈ H ↔ f k x = 0 := by simp [H, AffineSubspace.mem_mk']
    let T := signs f s '' A
    let T0 := signs f s '' (A ⊓ H : AffineSubspace ℝ V)
    let g (τ : κ → SignType) : κ → SignType :=
      update τ k (if τ ∈ T0 then 0 else if h : ∃ x ∈ A, signs f s x = τ then SignType.sign (f k h.choose) else 0)
    have cover : signs f (insert k s) '' A ⊆ g '' T ∪ ((update · k 1) '' T0 ∪ (update · k (-1)) '' T0) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [signs_insert]
      by_cases hT : signs f s x ∈ T0
      · rcases h : SignType.sign (f k x) with _ | _ | _
        · exact .inl ⟨_, ⟨x, hx, rfl⟩, by simp only [g, if_pos hT]; rfl⟩
        · exact .inr (.inr ⟨_, hT, rfl⟩)
        · exact .inr (.inl ⟨_, hT, rfl⟩)
      · refine .inl ⟨_, ⟨x, hx, rfl⟩, ?_⟩
        have hex : ∃ y ∈ A, signs f s y = signs f s x := ⟨x, hx, rfl⟩
        simp only [g, if_neg hT, dif_pos hex]
        obtain ⟨hy, hs⟩ := hex.choose_spec
        generalize hex.choose = y at hy hs
        have ne {z : V} (hz : z ∈ A) (h : signs f s z = signs f s x) : f k z ≠ 0 := fun h0 =>
          hT ⟨z, ⟨hz, (hH z).2 h0⟩, h⟩
        congr 1
        rcases (ne hx rfl).lt_or_gt with h1 | h1 <;> rcases (ne hy hs).lt_or_gt with h2 | h2
        · rw [sign_neg h1, sign_neg h2]
        · obtain ⟨z, hz, h0, h⟩ := exists_zero_between f A hy hx hs h2 h1
          exact (ne hz (h.trans hs) h0).elim
        · obtain ⟨z, hz, h0, h⟩ := exists_zero_between f A hx hy hs.symm h1 h2
          exact (ne hz h h0).elim
        · rw [sign_pos h1, sign_pos h2]
    have bound : (signs f (insert k s) '' A).ncard ≤ T.ncard + (T0.ncard + T0.ncard) :=
      (Set.ncard_le_ncard cover).trans <| (Set.ncard_union_le _ _).trans <| add_le_add (Set.ncard_image_le) <|
        (Set.ncard_union_le _ _).trans <| add_le_add (Set.ncard_image_le) (Set.ncard_image_le)
    have hT := ih A d hd
    have grow : (2 * #s + 1) ^ d ≤ (2 * #(insert k s) + 1) ^ d :=
      Nat.pow_le_pow_left (by rw [Finset.card_insert_of_notMem hk]; omega) d
    by_cases hA : A ≤ H
    · refine (Set.ncard_le_ncard (t := (update · k 0) '' T) ?_).trans ((Set.ncard_image_le).trans (hT.trans grow))
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by rw [signs_insert, (hH x).1 (hA hx), sign_zero]⟩
    · rcases (A ⊓ H : AffineSubspace ℝ V).eq_bot_or_nonempty with h0 | h0
      · have : T0 = ∅ := by simp [T0, h0]
        rw [this] at bound; simp only [Set.ncard_empty, add_zero] at bound
        exact bound.trans (hT.trans grow)
      · have hlt := Submodule.finrank_lt_finrank_of_lt (AffineSubspace.direction_lt_of_nonempty (inf_lt_left.2 hA) h0)
        obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        have h1 := ih (A ⊓ H) d (by omega)
        refine bound.trans ((add_le_add hT (add_le_add h1 h1)).trans ?_)
        rw [Finset.card_insert_of_notMem hk]
        calc _ = (2 * #s + 1 + 2) * (2 * #s + 1) ^ d := by ring
          _ ≤ (2 * #s + 1 + 2) * (2 * #s + 1 + 2) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
          _ = _ := by ring

end Signs

theorem withdrawal_record_eq {ι E α : Type*} [DecidableEq ι] (P : Repricing.Field ι E α) {w w' : ι → ℕ∞}
    (top : ∀ i, w i = ⊤ ↔ w' i = ⊤)
    (le : ∀ e f, ∀ A ⊆ P.D e \ P.D f, ∀ B ⊆ P.D f \ P.D e,
      (P.c e + ∑ i ∈ A, w i ≤ P.c f + ∑ i ∈ B, w i ↔ P.c e + ∑ i ∈ A, w' i ≤ P.c f + ∑ i ∈ B, w' i))
    (T : Finset ι) : P.F (T.piecewise 0 w) = P.F (T.piecewise 0 w') := by
  have cost (u : ι → ℕ∞) (e f : E) : P.K (T.piecewise 0 u) e =
      P.c e + ∑ i ∈ (P.D e \ P.D f) \ T, u i + ∑ i ∈ (P.D e ∩ P.D f) \ T, u i := by
    rw [← K_pullBack, add_assoc, ← Finset.sum_union (by
      rw [Finset.disjoint_left]; intro i; simp; tauto)]
    simp only [Field.K, pullBack, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    congr 2; ext i; simp; tauto
  have sumTop (S : Finset ι) : ∑ i ∈ S, w i = ⊤ ↔ ∑ i ∈ S, w' i = ⊤ := by
    refine (WithTop.sum_eq_top (M := ℕ)).trans (Iff.trans ?_ (WithTop.sum_eq_top (M := ℕ)).symm)
    exact exists_congr fun i => and_congr_right fun _ => top i
  have fin (e : E) : P.K (T.piecewise 0 w) e < ⊤ ↔ P.K (T.piecewise 0 w') e < ⊤ := by
    rw [cost w e e, cost w' e e]
    simp only [lt_top_iff_ne_top, ne_eq, ENat.add_eq_top, sumTop]
  have cmp (e f : E) : P.K (T.piecewise 0 w) e ≤ P.K (T.piecewise 0 w) f ↔
      P.K (T.piecewise 0 w') e ≤ P.K (T.piecewise 0 w') f := by
    rw [cost w e f, cost w f e, cost w' e f, cost w' f e, inter_comm (P.D f)]
    by_cases h : ∑ i ∈ (P.D e ∩ P.D f) \ T, w i = ⊤
    · rw [h, (sumTop _).1 h]; simp
    · exact (WithTop.add_le_add_iff_right h).trans <| (le e f _ sdiff_subset _ sdiff_subset).trans
        (WithTop.add_le_add_iff_right (mt (sumTop _).2 h)).symm
  ext y
  exact exists_congr fun e => and_congr_left fun _ => and_congr (fin e) (forall_congr' fun f => cmp e f)

theorem withdrawal_comparisons_not_necessary : ∃ (P : Repricing.Field Unit Bool Unit) (w w' : Unit → ℕ∞),
    (∀ T : Finset Unit, P.F (T.piecewise 0 w) = P.F (T.piecewise 0 w')) ∧ (∀ i, w i = ⊤ ↔ w' i = ⊤) ∧
      ¬ ∀ e f, ∀ A ⊆ P.D e \ P.D f, ∀ B ⊆ P.D f \ P.D e,
        (P.c e + ∑ i ∈ A, w i ≤ P.c f + ∑ i ∈ B, w i ↔ P.c e + ∑ i ∈ A, w' i ≤ P.c f + ∑ i ∈ B, w' i) := by
  let P : Repricing.Field Unit Bool Unit := ⟨0, fun e => if e then {()} else ∅, fun _ => ()⟩
  have one (w : Unit → ℕ∞) : P.F w = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨false, by simp [RankedRuns.Field.Best, RankedRuns.Field.Feasible, Field.K, P], rfl⟩
  refine ⟨P, 0, 1, fun T => by rw [one, one], by simp, fun h => ?_⟩
  simpa [P] using h true false {()} (by simp [P]) ∅ (by simp)

theorem card_withdrawal_records_le {ι E α : Type*} [DecidableEq ι] [Fintype ι] [Fintype E] (P : Repricing.Field ι E α) :
    (Set.range fun (w : ι → ℕ∞) (T : Finset ι) => P.F (T.piecewise 0 w)).ncard ≤
      2 ^ Fintype.card ι * (2 * (Fintype.card E ^ 2 * 2 ^ Fintype.card ι) + 1) ^ Fintype.card ι := by
  classical
  let r (T : Finset ι) (e : E) : (ι → ℝ) →ᵃ[ℝ] ℝ :=
    (∑ i ∈ P.D e \ T, LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).toAffineMap +
      AffineMap.const ℝ _ ((P.c e).toNat : ℝ)
  let f (k : E × E × Finset ι) := r k.2.2 k.1 - r k.2.2 k.2.1
  let x (w : ι → ℕ∞) : ι → ℝ := fun i => (w i).toNat
  let key (w : ι → ℕ∞) := (({i | w i = ⊤} : Finset ι), signs f univ (x w))
  have cost (w : ι → ℕ∞) (T : Finset ι) (e : E) :
      P.K (T.piecewise 0 w) e = P.c e + ∑ i ∈ P.D e \ T, w i := by
    rw [← K_pullBack]; simp [Field.K, pullBack]
  have top (w : ι → ℕ∞) (T : Finset ι) (e : E) :
      P.K (T.piecewise 0 w) e = ⊤ ↔ P.c e = ⊤ ∨ ∃ i ∈ P.D e \ T, i ∈ (key w).1 := by
    rw [cost]
    refine (WithTop.add_eq_top (α := ℕ)).trans (or_congr_right ((WithTop.sum_eq_top (M := ℕ)).trans ?_))
    simp [key]; rfl
  have val (w : ι → ℕ∞) (T : Finset ι) (e : E) (h : P.K (T.piecewise 0 w) e ≠ ⊤) :
      ∃ n : ℕ, P.K (T.piecewise 0 w) e = n ∧ r T e (x w) = n := by
    rw [Ne, top, not_or] at h
    refine ⟨∑ i ∈ P.D e \ T, (w i).toNat + (P.c e).toNat, ?_, by simp [r, x]⟩
    rw [cost, add_comm, Nat.cast_add, Nat.cast_sum, ENat.coe_toNat h.1]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i hi =>
      (ENat.coe_toNat fun h1 => h.2 ⟨i, hi, by simpa [key] using h1⟩).symm)
  have le (w : ι → ℕ∞) (T : Finset ι) (e g : E) :
      P.K (T.piecewise 0 w) e ≤ P.K (T.piecewise 0 w) g ↔ P.K (T.piecewise 0 w) g = ⊤ ∨
        P.K (T.piecewise 0 w) e ≠ ⊤ ∧ (key w).2 (e, g, T) ≠ 1 := by
    by_cases hg : P.K (T.piecewise 0 w) g = ⊤
    · simp [hg]
    by_cases he : P.K (T.piecewise 0 w) e = ⊤
    · simp [he, hg]
    obtain ⟨m, hm, hm'⟩ := val w T e he
    obtain ⟨n, hn, hn'⟩ := val w T g hg
    simp [key, signs, f, hm, hn, hm', hn', sign_eq_one_iff]
  have fac : (fun (w : ι → ℕ∞) (T : Finset ι) => P.F (T.piecewise 0 w)).FactorsThrough key := by
    intro w w' h
    funext T; ext y
    simp only [Field.F, RankedRuns.Field.mem_field_iff_exists, lt_top_iff_ne_top, Ne, le, top, h]
  obtain ⟨g, hg⟩ := (factorsThrough_iff _).1 fac
  rw [hg, Set.range_comp]
  have sub : Set.range key ⊆ Set.univ ×ˢ (signs f univ '' (⊤ : AffineSubspace ℝ (ι → ℝ))) := by
    rintro _ ⟨w, rfl⟩; exact ⟨trivial, x w, trivial, rfl⟩
  refine (Set.ncard_image_le (Set.toFinite _)).trans ((Set.ncard_le_ncard sub (Set.toFinite _)).trans ?_)
  rw [Set.ncard_prod]
  have := card_signs_le f univ ⊤ (Fintype.card ι)
    (by rw [AffineSubspace.direction_top, finrank_top, finrank_fintype_fun_eq_card])
  simpa [sq, mul_assoc] using Nat.mul_le_mul_left (2 ^ Fintype.card ι) this

end Cascade.Answer.Field.Repricing.Overwrites
