import Research.A007.TwoNode
import Research.A007.Triangle

/-!
# A007: the starred triangle with `e13` withdrawn, derived by the path theorem (item 4)

The triangle with `e13` withdrawn is the path `x1 – x2 – x3` with `E12 = E23 = {01, 10, ★★}`.
The field on `(x1, x3)` is derived from `Research.A007.TwoNode.path_field_all`, not by
enumerating triples; the result agrees with the enumerated `Triangle.field_e13_J_e13`.
-/

namespace Research.A007.TwoNode.TriangleCheck

open Research.A007 Research.A007.TwoNode Research.A007.Triangle Research.A007.Triangle.Val
  Research.A007.Triangle.Edge

/-- The untwisted window relation `{01, 10, ★★}` (every triangle edge carries it). -/
abbrev odd : Set Pair := win e12

/-- A triple as a path assignment on `ℕ` (coordinates `≥ 2` copy `x3`). -/
def toPath (t : Triple) : ℕ → Val
  | 0 => t.1
  | 1 => t.2.1
  | _ + 2 => t.2.2

/-- The triangle's field on `e13 = (x1, x3)` after withdrawing `e13` is the path field on
`(x 0, x 2)` of the two-window path with windows `odd, odd`. -/
theorem triangle_e13_eq_path :
    proj e13 '' J Set.univ proj win {e13} =
      (fun x : ℕ → Val => (x 0, x 2)) '' J Set.univ pathπ (fun _ => odd) {k | 2 ≤ k} := by
  ext ⟨u, w⟩
  constructor
  · rintro ⟨t, ⟨-, ht⟩, he⟩
    refine ⟨toPath t, ⟨trivial, fun i hi => ?_⟩, he⟩
    rcases i with _ | _ | i
    · exact ht e12 (by simp)
    · exact ht e23 (by simp)
    · exact absurd (show 2 ≤ i + 2 by omega) hi
  · rintro ⟨x, ⟨-, hx⟩, he⟩
    refine ⟨(x 0, x 1, x 2), ⟨trivial, fun i hi => ?_⟩, he⟩
    cases i
    · exact hx 0 (by simp)
    · exact hx 1 (by simp)
    · exact absurd rfl hi

/-- `E12 ; E23 = {00, 11, ★★}` for `E12 = E23 = {01, 10, ★★}` (with the trailing diagonal). -/
theorem chain_odd_odd : chain 2 (fun _ => odd) = {(z, z), (o, o), (s, s)} := by
  ext ⟨u, w⟩
  simp only [chain, rcomp, odd, win_eq, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨v, h1, v', h2, rfl⟩
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> cases h <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨o, by simp, z, by simp, rfl⟩
    · exact ⟨z, by simp, o, by simp, rfl⟩
    · exact ⟨s, by simp, s, by simp, rfl⟩

/-- **Item 4.** The triangle's field on `e13` after withdrawing `e13`, derived by the path theorem:
`{00, 11, ★★}`.  This is the statement of `Triangle.field_e13_J_e13`, which is proved there by
enumerating triples; the derivation is kept here as a second proof of that one statement. -/
example :
    proj e13 '' J Set.univ proj win {e13} = {(z, z), (o, o), (s, s)} := by
  rw [triangle_e13_eq_path, path_field_all, chain_odd_odd]

/-- The derived field agrees with the enumerated one (`Triangle.field_e13_J_e13`): the composition
`E12 ; E23` is the enumerated field. -/
theorem chain_eq_enumerated :
    chain 2 (fun _ => odd) = proj e13 '' J Set.univ proj win {e13} := by
  rw [chain_odd_odd, field_e13_J_e13]

/-- Same instance through the withdrawal form: on the three-coordinate path with nothing
withdrawn, `relax` changes nothing. -/
theorem path_with_empty_withdrawal :
    (fun x : ℕ → Val => (x 0, x 2)) '' J Set.univ pathπ (fun _ => odd) (∅ ∪ {k | 2 ≤ k}) =
      {(z, z), (o, o), (s, s)} := by
  rw [Set.empty_union, path_field_all, chain_odd_odd]

/-- Boundary case: withdrawing window `0` (`e12`) relaxes it to the full relation, and the field
becomes `univ ; E23 = Val × Val` (every pair). -/
theorem path_withdraw_first :
    (fun x : ℕ → Val => (x 0, x 2)) '' J Set.univ pathπ (fun _ => odd) ({0} ∪ {k | 2 ≤ k}) =
      Set.univ := by
  rw [path_field]
  ext ⟨u, w⟩
  simp only [Set.mem_univ, iff_true]
  -- pick the middle value to make the second window hold
  have h2 : ∃ v, (v, w) ∈ odd := by
    cases w
    · exact ⟨o, by simp [odd, win_eq]⟩
    · exact ⟨z, by simp [odd, win_eq]⟩
    · exact ⟨s, by simp [odd, win_eq]⟩
  obtain ⟨v, hv⟩ := h2
  exact ⟨v, fun h => absurd rfl h, w, fun _ => hv, rfl⟩

end Research.A007.TwoNode.TriangleCheck
