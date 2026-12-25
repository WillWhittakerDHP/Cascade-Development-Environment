import Combined.OrgCheck

/-!
# The capped and the uncapped height round

One round of the certified route caps heights at `n`; one round of the public route does not. On the same children the
first is the second cut off at `n` (`rankRound_eq_min`), so the two agree at each blob whose uncapped value is at
most `n`, in particular when every incoming height is below `n`. A capped entry never exceeds `n`; an uncapped one can.
-/

set_option autoImplicit false

namespace Cascade.Reference.HeightRounds

theorem capped_le_iff {n a : ℕ} (ha : a < n) (ps : List (ℕ × ℕ)) (h : Array ℕ) (k : ℕ) :
    (Ops.rankRoundC n ps h).val.getD a 0 ≤ k ↔ ∀ y, (a, y) ∈ ps → min n (h.getD y 0 + 1) ≤ k := by
  suffices ∀ acc : Array ℕ, acc.size = n → ((ps.foldl (fun acc p => acc.setIfInBounds p.1
      (max (acc.getD p.1 0) (min n (h.getD p.2 0 + 1)))) acc).getD a 0 ≤ k ↔
      acc.getD a 0 ≤ k ∧ ∀ y, (a, y) ∈ ps → min n (h.getD y 0 + 1) ≤ k) by
    simpa [Ops.rankRoundC, ha] using this (Array.replicate n 0) (by simp)
  induction ps with
  | nil => simp
  | cons p ps ih =>
    intro acc hs
    obtain ⟨x, y⟩ := p
    rw [List.foldl_cons, ih _ (by simpa using hs)]
    by_cases hx : x = a
    · subst hx
      simp [Array.getD_eq_getD_getElem?, hs, ha, or_imp, forall_and, and_assoc]
    · simp [Array.getD_eq_getD_getElem?, hx, Ne.symm hx]

theorem rankRound_eq_min {n a : ℕ} (ha : a < n) {ps : List (ℕ × ℕ)} {t : Ops.Tab}
    (hp : ∀ y, (a, y) ∈ ps ↔ y ∈ t.sub.getD a []) (h : Array ℕ) :
    (Ops.rankRoundC n ps h).val.getD a 0 = min n ((Combined.Public.rankRoundC n t h).val.getD a 0) := by
  refine eq_of_forall_ge_iff fun k => ?_
  have (l : List ℕ) : l.foldr (fun y m => max m (h.getD y 0 + 1)) 0 ≤ k ↔ ∀ y ∈ l, h.getD y 0 + 1 ≤ k := by
    induction l with
    | nil => simp
    | cons y l ih => simp only [List.foldr_cons, max_le_iff, ih, List.forall_mem_cons, and_comm]
  rw [capped_le_iff ha, Combined.Public.rankRoundC_val, Combined.Public.rankRound,
    Combined.Public.getD_ofFn_nat _ (⟨a, ha⟩ : Fin n), min_le_iff, this]
  simp only [hp, min_le_iff]
  by_cases hk : n ≤ k <;> simp [hk]

theorem uncapped_exceeds (t : Ops.Tab) (ht : t.sub = #[[0]]) :
    (Combined.Public.rankRoundC 1 t #[1]).val.getD 0 0 = 2 := by
  simp [Combined.Public.rankRoundC_val, Combined.Public.rankRound, ht]

end Cascade.Reference.HeightRounds
