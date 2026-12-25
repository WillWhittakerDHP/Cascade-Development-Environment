import CascadeMemory.Reference.Evaluator.HeightRounds

/-!
# The class check decides the supported class

`Ops.classB` accepts a request of the recognized shape exactly when some array of heights puts it in `Ops.ClassOK`
(`classB_iff`).  The rank flag passes exactly when some array decreases along the containment pairs with values at most
`n` (`rankOKC_iff`).
-/

set_option autoImplicit false

namespace Cascade.Ops.ClassCompleteness

open _root_.Ops

theorem rankOKC_iff (n : ℕ) (ps : List (ℕ × ℕ)) (hps : ∀ p ∈ ps, p.1 < n ∧ p.2 < n) :
    (rankOKC n ps (rankC n ps).val).val = true ↔
      ∃ h : Array ℕ, (∀ p ∈ ps, h.getD p.2 0 < h.getD p.1 0) ∧ ∀ a < n, h.getD a 0 ≤ n := by
  refine ⟨fun h => ⟨_, rankOKC_sound h⟩, fun ⟨h, h1, h2⟩ => ?_⟩
  let H : ℕ → Array ℕ := fun k => (fun g => (rankRoundC n ps g).val)^[k] (Array.replicate n 0)
  have hH k : H (k + 1) = (rankRoundC n ps (H k)).val := Function.iterate_succ_apply' _ _ _
  have it (k : ℕ) (g : Array ℕ) : (Costed.iterC (rankRoundC n ps) k g).val =
      (fun g => (rankRoundC n ps g).val)^[k] g := by
    induction k generalizing g with
    | zero => rfl
    | succ k ih => exact ih _
  have hn : (rankC n ps).val = H n := it n _
  have h0 a : (H 0).getD a 0 = 0 := by simp [H, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
  have le k : ∀ a < n, (H k).getD a 0 ≤ h.getD a 0 := by
    induction k with
    | zero => intro a _; simp [h0]
    | succ k ih =>
      intro a ha
      rw [hH, Reference.HeightRounds.capped_le_iff ha]
      exact fun y hy => (min_le_right _ _).trans ((ih y (hps _ hy).2).trans_lt (h1 _ hy))
  have stable k : ∀ a < n, h.getD a 0 ≤ k → (H (k + 1)).getD a 0 = (H k).getD a 0 := by
    induction k with
    | zero =>
      intro a ha hk
      rw [h0, ← Nat.le_zero, hH, Reference.HeightRounds.capped_le_iff ha]
      exact fun y hy => absurd (h1 _ hy) (by simp only; omega)
    | succ k ih =>
      intro a ha hk
      refine eq_of_forall_ge_iff fun c => ?_
      rw [hH (k + 1), hH k, Reference.HeightRounds.capped_le_iff ha, Reference.HeightRounds.capped_le_iff ha]
      refine forall₂_congr fun y hy => ?_
      rw [← hH k, ih y (hps _ hy).2 (by have := h1 _ hy; simp only at this; omega)]
  have lt : ∀ p ∈ ps, (H n).getD p.2 0 < (H n).getD p.1 0 := fun p hp => by
    obtain ⟨ha, hy⟩ := hps p hp
    have := (Reference.HeightRounds.capped_le_iff ha ps (H n) _).1 le_rfl p.2 hp
    rw [← hH, stable n _ ha (h2 _ ha)] at this
    have := le n _ hy
    have := h1 p hp
    have := h2 _ ha
    omega
  have bound : ∀ a < n, (H n).getD a 0 ≤ n := fun a ha => (le n a ha).trans (h2 a ha)
  rw [hn]
  simp only [rankOKC, Costed.val_mk, Bool.and_eq_true, Bool.not_eq_true', Costed.anyC_val, List.any_eq_false]
  refine ⟨fun p hp => by simpa using lt p hp, Bool.eq_false_iff.2 fun e => ?_⟩
  obtain ⟨a, ha, h'⟩ := (Costed.anyNatC_val _ n).1 e
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h'
  exact h' (bound a ha)

theorem classB_iff (I : Input) (sh : Shape) (CT : ℕ) {S : Prep.Catalogue} {r : Prep.Request}
    (hsh : shapeOf S r = some sh) : classB (rdOf I sh CT) = true ↔ ∃ h, ClassOK S I r sh h := by
  refine ⟨fun h => ⟨_, classB_sound I sh CT hsh h⟩, fun ⟨h, hc⟩ => ?_⟩
  simp only [classB, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · change (!(Costed.anyC (fun c => (⟨!(litConjC c).val, (litConjC c).work⟩ : Costed Bool)) I.constraints).val) = true
    simpa [litConjC_val] using hc.cons
  · refine (rankOKC_iff _ _ fun p hp => ?_).2 ⟨h, hc.rank1, hc.rank2⟩
    obtain ⟨a, y, -, rfl⟩ := (mem_subPairs _ p).1 hp
    exact ⟨a.2, y.2⟩
  · change (rdOf I sh CT).es2.all (fun e => e.gate.descs.all fun d => (fbT I I.cands.toArray d).isSome) = true
    rw [rd_es2, fbT_fun]
    simpa only [List.all_eq_true] using hc.fixed
  · change isoB I I.cands.toArray (rdOf I sh CT).K (rdOf I sh CT).ld (rdOf I sh CT).fbs = true
    rw [rd_K, rd_ld, rd_fbs]
    simp only [isoB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, cbT_eq,
      litDs, isFreeLitT_eq, List.contains_eq_mem, decide_eq_false_iff_not, or_iff_not_imp_left, Bool.not_eq_false]
    intro l _ hl
    refine ⟨(hc.iso _ hl).1, fun l' _ hl' => ?_⟩
    rw [Classical.not_imp] at hl'
    exact (hc.iso _ hl).2 _ hl'.1 hl'.2

end Cascade.Ops.ClassCompleteness
