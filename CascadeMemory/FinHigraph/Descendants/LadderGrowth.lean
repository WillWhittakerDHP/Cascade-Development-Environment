import CascadeMemory.FinHigraph.Descendants.LadderCheck
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# The descendant list of a ladder is exponentially long

`Cascade.FinHigraph.descF` lists a blob once for each containment path to it.  On the ladder of depth `d`, which passes
the acyclicity check and the check of the strict disjointness clause (`ladder_checks`), blob `0` has `2 * d` strict
descendants (`card_desc_ladder`) and a list of length `2 ^ (d + 1) - 2` (`descLen_eq`).
-/

set_option autoImplicit false

namespace Cascade.FinHigraph.Descendants

theorem ladder_descF (d : ℕ) : ∀ (m k : ℕ) (x : Fin (2 * d + 4)), x.val / 2 + m = d → m ≤ k →
    ((ladder d).descF k x).length = 2 ^ (m + 1) - 2 ∧
      ∀ y, y ∈ (ladder d).descF k x ↔ 2 * (x.val / 2 + 1) ≤ y.val ∧ y.val < 2 * d + 2
  | 0, k, x, h, _ => by
    have hs : (ladder d).sub x = [] := by
      simp only [ladder]; rw [dif_neg (by omega), if_neg (by omega)]
    have : (ladder d).descF k x = [] := by cases k <;> simp [descF, hs]
    rw [this]
    exact ⟨rfl, fun y => by simp; omega⟩
  | m + 1, k + 1, x, h, hk => by
    have hs : (ladder d).sub x = [⟨2 * (x.val / 2 + 1), by omega⟩, ⟨2 * (x.val / 2 + 1) + 1, by omega⟩] := by
      simp only [ladder]; rw [dif_pos (by omega)]
    have h₁ := ladder_descF d m k ⟨2 * (x.val / 2 + 1), by omega⟩ (by simp only; omega) (by omega)
    have h₂ := ladder_descF d m k ⟨2 * (x.val / 2 + 1) + 1, by omega⟩ (by simp only; omega) (by omega)
    have := Nat.one_lt_two_pow (n := m + 1) (by omega)
    refine ⟨?_, fun y => ?_⟩
    · simp only [descF, hs, List.flatMap_cons, List.flatMap_nil, List.length_append, h₁.1, h₂.1, List.length_cons,
        List.length_nil, pow_succ] at this ⊢
      omega
    · simp only [descF, hs, List.flatMap_cons, List.flatMap_nil, List.mem_append, List.mem_cons, h₁.2, h₂.2,
        List.not_mem_nil, Fin.ext_iff, or_false]
      constructor <;> intro h' <;> omega

theorem descLen_eq (d : ℕ) : descLen d = 2 ^ (d + 1) - 2 :=
  (ladder_descF d d _ _ (by simp) (by omega)).1

theorem card_desc_ladder (d : ℕ) : ((ladder d).desc ⟨0, by omega⟩).toFinset.card = 2 * d := by
  have : ((ladder d).desc ⟨0, by omega⟩).toFinset.map Fin.valEmbedding = Finset.Ico 2 (2 * d + 2) := by
    ext y
    have h := (ladder_descF d d (2 * d + 4) ⟨0, by omega⟩ (by simp) (by omega)).2
    simp only [Finset.mem_map, List.mem_toFinset, desc, h, Fin.valEmbedding_apply, Finset.mem_Ico]
    exact ⟨by rintro ⟨y, h, rfl⟩; simpa using h, fun h => ⟨⟨y, by omega⟩, by simpa using h, rfl⟩⟩
  rw [← Finset.card_map, this, Nat.card_Ico]; omega

theorem ladder_checks (d : ℕ) : (ladder d).acyclicCheck = true ∧ (ladder d).disjointSource = true := by
  constructor
  · refine (ladder d).check_of_acyclic ((ladder d).acyclic_of_rank
      (r := fun x => if x.val = 2 * d + 3 then 2 * d + 5 else 2 * d + 4 - x.val) fun x y hy => ?_)
    simp only [ladder] at hy
    split_ifs at hy <;> simp at hy
    all_goals rcases hy with rfl | rfl <;> simp <;> split_ifs <;> omega
  · have he : (ladder d).desc ⟨2 * d + 2, by omega⟩ = [] := by
      have : (ladder d).sub ⟨2 * d + 2, by omega⟩ = [] := by simp [ladder]
      simp [desc, descF, this]
    simp only [disjointSource, decide_eq_true_eq]
    intro x y hy z hz hne a ha ha'
    by_cases h : y.val = 2 * d + 2
    · rw [show y = ⟨2 * d + 2, by omega⟩ from Fin.ext h, he] at ha
      cases ha
    · by_cases h' : z.val = 2 * d + 2
      · rw [show z = ⟨2 * d + 2, by omega⟩ from Fin.ext h', he] at ha'
        cases ha'
      · exact hne (by simp [ladder, h, h'])

end Cascade.FinHigraph.Descendants
