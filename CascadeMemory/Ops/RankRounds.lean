import CascadeMemory.Reference.Evaluator.HeightRounds

/-!
# Two height rounds on the containment pairs

`Ops.rankRoundC` relaxes heights over a list of (parent, child) pairs and caps each value at `n`;
`Combined.Public.rankRoundC` reads the tabulated children and does not cap.  Entrywise the first is the second cut off
at `n` (`Cascade.Reference.HeightRounds.rankRound_eq_min`).  When the pairs list exactly the tabulated children of each
blob below `n` and every height read there is below `n`, the cut is inert and the two rounds compute the same array
(`rankRoundC_val_eq`).
-/

set_option autoImplicit false

namespace Cascade.Ops.RankRounds

theorem rankRoundC_val_eq (n : Nat) (ps : List (Nat × Nat)) (t : Ops.Tab) (h : Array Nat)
    (hps : ∀ x < n, ∀ y, (x, y) ∈ ps ↔ y ∈ t.sub.getD x [])
    (hh : ∀ x < n, ∀ y ∈ t.sub.getD x [], h.getD y 0 < n) :
    (Ops.rankRoundC n ps h).val = (Combined.Public.rankRoundC n t h).val := by
  have hsz : ∀ (l : List (Nat × Nat)) (acc : Array Nat), (l.foldl (fun acc p =>
      acc.setIfInBounds p.1 (max (acc.getD p.1 0) (min n (h.getD p.2 0 + 1)))) acc).size = acc.size := by
    intro l; induction l with
    | nil => simp
    | cons p l ih => intro acc; rw [List.foldl_cons, ih]; simp
  have s1 : (Ops.rankRoundC n ps h).val.size = n := by
    simp only [Ops.rankRoundC, Ops.Costed.foldlC_val]; rw [hsz]; simp
  have s2 : (Combined.Public.rankRoundC n t h).val.size = n := by
    simp [Combined.Public.rankRoundC_val, Combined.Public.rankRound]
  refine Array.ext (s1.trans s2.symm) fun x hx hx2 => ?_
  have hxn : x < n := s1 ▸ hx
  have e := Cascade.Reference.HeightRounds.rankRound_eq_min hxn (hps x hxn) h
  have le : (Combined.Public.rankRoundC n t h).val.getD x 0 ≤ n := by
    rw [Combined.Public.rankRoundC_val, Combined.Public.rankRound,
      Combined.Public.getD_ofFn_nat _ (⟨x, hxn⟩ : Fin n)]
    have (l : List Nat) (hl : ∀ y ∈ l, h.getD y 0 < n) : l.foldr (fun y m => max m (h.getD y 0 + 1)) 0 ≤ n := by
      induction l with
      | nil => simp
      | cons y l ih =>
          simp only [List.foldr_cons, max_le_iff]; exact ⟨ih fun z hz => hl z (by simp [hz]), hl y (by simp)⟩
    exact this _ (hh x hxn)
  rw [min_eq_right le] at e
  rwa [Array.getD, Array.getD, dif_pos hx, dif_pos hx2] at e

end Cascade.Ops.RankRounds
