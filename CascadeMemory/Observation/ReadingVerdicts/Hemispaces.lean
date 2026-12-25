import CascadeMemory.Observation.ReadingVerdicts.EnlargementTests

/-!
# Criteria convex on both sides

On the line, a set and its complement are both convex only for the empty set, the line and the rays
(`convex_both_iff_ray`).  In a power over a finite nonempty index, a set and its complement are both closed under mixing
coordinates only when the set reads one coordinate (`mixClosed_both_iff`).  Hence the product of the convex hulls of the
marginals keeps both verdicts exactly of the criteria that ask of a single coordinate whether it lies in a set that is
convex with its complement (`hullBox_both_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.ReadingVerdicts.Hemispaces

open Set PartialClassification.Marginals EnlargementTests

theorem ordConnected_both_iff {α : Type*} [LinearOrder α] {C : Set α} :
    C.OrdConnected ∧ Cᶜ.OrdConnected ↔ IsLowerSet C ∨ IsUpperSet C := by
  refine ⟨fun ⟨h, h'⟩ => ?_, ?_⟩
  · by_contra hc
    simp only [IsLowerSet, IsUpperSet, not_or, not_forall] at hc
    obtain ⟨⟨x, y, hyx, hx, hy⟩, x', y', hxy', hx', hy'⟩ := hc
    rcases le_total x y' with hl | hl
    · exact h'.out hy hy' ⟨hyx, hl⟩ hx
    · exact hy' (h.out hx' hx ⟨hxy', hl⟩)
  · rintro (h | h)
    · exact ⟨h.ordConnected, h.compl.ordConnected⟩
    · exact ⟨h.ordConnected, h.compl.ordConnected⟩

theorem convex_both_iff_ray {C : Set ℝ} : Convex ℝ C ∧ Convex ℝ Cᶜ ↔
    C = ∅ ∨ C = univ ∨ ∃ a, C = Iic a ∨ C = Iio a ∨ C = Ici a ∨ C = Ioi a := by
  have lower : ∀ D : Set ℝ, IsLowerSet D → D = ∅ ∨ D = univ ∨ ∃ a, D = Iic a ∨ D = Iio a := by
    intro D hD
    rcases D.eq_empty_or_nonempty with h | hne
    · exact .inl h
    by_cases hb : BddAbove D
    · refine .inr (.inr ⟨sSup D, ?_⟩)
      have hlt : Iio (sSup D) ⊆ D := fun x hx =>
        let ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hne hx; hD hxy.le hy
      by_cases hs : sSup D ∈ D
      · exact .inl (Subset.antisymm (fun x hx => le_csSup hb hx) fun x hx => hD hx hs)
      · exact .inr (Subset.antisymm
          (fun x hx => (le_csSup hb hx).lt_of_ne fun e => hs (e ▸ hx)) hlt)
    · exact .inr (.inl (eq_univ_of_forall fun x =>
        let ⟨y, hy, hxy⟩ := not_bddAbove_iff.1 hb x; hD hxy.le hy))
  rw [convex_iff_ordConnected, convex_iff_ordConnected, ordConnected_both_iff]
  constructor
  · rintro (h | h)
    · rcases lower C h with h | h | ⟨a, h | h⟩
      exacts [.inl h, .inr (.inl h), .inr (.inr ⟨a, .inl h⟩), .inr (.inr ⟨a, .inr (.inl h)⟩)]
    · rcases lower _ h.compl with h | h | ⟨a, h | h⟩
      · exact .inr (.inl (compl_empty_iff.1 h))
      · exact .inl (compl_univ_iff.1 h)
      · exact .inr (.inr ⟨a, .inr (.inr (.inr (by rw [← compl_Iic, ← h, compl_compl])))⟩)
      · exact .inr (.inr ⟨a, .inr (.inr (.inl (by rw [← compl_Iio, ← h, compl_compl])))⟩)
  · rintro (rfl | rfl | ⟨a, rfl | rfl | rfl | rfl⟩)
    exacts [.inl isLowerSet_empty, .inl isLowerSet_univ, .inl (isLowerSet_Iic a),
      .inl (isLowerSet_Iio a), .inr (isUpperSet_Ici a), .inr (isUpperSet_Ioi a)]

variable {ι : Type*} [Finite ι] [Nonempty ι]

theorem mixClosed_both_iff {α : Type*} {C : Set (ι → α)} :
    MixClosed C ∧ MixClosed Cᶜ ↔ ∃ i, ∃ R : Set α, C = {x | x i ∈ R} := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨h, h'⟩
    rcases (mixClosed_iff_pi C).1 h with rfl | ⟨T, rfl⟩
    · exact ⟨Classical.arbitrary ι, ∅, by simp⟩
    rcases (Set.pi univ T).eq_empty_or_nonempty with he | ⟨y, hy⟩
    · exact ⟨Classical.arbitrary ι, ∅, by simp [he]⟩
    by_cases hT : ∀ i, T i = univ
    · exact ⟨Classical.arbitrary ι, univ, by simp [funext hT]⟩
    obtain ⟨i, hi⟩ := not_forall.1 hT
    obtain ⟨v, hv⟩ := (ne_univ_iff_exists_notMem _).1 hi
    refine ⟨i, T i, Subset.antisymm (fun x hx => hx i trivial) fun x hx => ?_⟩
    -- outside `C`, `x` and `y` with `v` at `i` would mix to `y` with `x i` at `i`, which is in `C`
    by_contra hxC
    refine h' x (Function.update y i v) (Function.update y i (x i)) hxC
      (fun hc => hv (by simpa using hc i trivial)) (fun j => ?_) fun j _ => ?_
    · by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    · by_cases hj : j = i
      · subst hj; simpa using hx
      · simpa [hj] using hy j trivial
  · rintro ⟨i, R, rfl⟩
    constructor <;> intro x y z hx hy hz <;> rcases hz i with e | e <;> simp_all

theorem hullBox_both_iff {W : Type*} [AddCommGroup W] [Module ℝ W] {C : Set (ι → W)} :
    (Keeps (fun S => univ.pi fun i => convexHull ℝ (marg S i)) {S | S.Nonempty} C ∧
      Keeps (fun S => univ.pi fun i => convexHull ℝ (marg S i)) {S | S.Nonempty} Cᶜ) ↔
      ∃ i, ∃ R : Set W, (Convex ℝ R ∧ Convex ℝ Rᶜ) ∧ C = {x | x i ∈ R} := by
  classical
  constructor
  · intro h
    have mix : ∀ D : Set (ι → W), Keeps (fun S => univ.pi fun i => convexHull ℝ (marg S i))
        {S | S.Nonempty} D → MixClosed D := fun D hD =>
      (keeps_prodHull_iff (K := {S | S.Nonempty})
        (by rintro _ ⟨x, y, rfl⟩; exact insert_nonempty _ _) fun _ => id).1
        fun S hS hSD x hx => hD S hS hSD fun i _ => subset_convexHull ℝ _ (hx i)
    obtain ⟨i, R, rfl⟩ := mixClosed_both_iff.1 ⟨mix _ h.1, mix _ h.2⟩
    have cvx : ∀ Q : Set W, Keeps (fun S => univ.pi fun i => convexHull ℝ (marg S i))
        {S | S.Nonempty} {x : ι → W | x i ∈ Q} → Convex ℝ Q := fun Q hQ =>
      convex_iff_segment_subset.2 fun a ha b hb c hc => by
        refine hQ {fun _ => a, fun _ => b} (insert_nonempty _ _) (pair_subset ha hb)
          (show (fun _ => c) ∈ _ from fun j _ => ?_)
        simpa [marg, image_pair, convexHull_pair] using hc
    exact ⟨i, R, ⟨cvx R h.1, cvx Rᶜ h.2⟩, rfl⟩
  · rintro ⟨i, R, hR, rfl⟩
    have : ∀ Q : Set W, Convex ℝ Q → Keeps (fun S => univ.pi fun i => convexHull ℝ (marg S i))
        {S | S.Nonempty} {x : ι → W | x i ∈ Q} := fun Q hQ S _ hS x hx =>
      convexHull_min (image_subset_iff.2 hS) hQ (hx i trivial)
    exact ⟨this R hR.1, this Rᶜ hR.2⟩

end Cascade.Observation.ReadingVerdicts.Hemispaces
