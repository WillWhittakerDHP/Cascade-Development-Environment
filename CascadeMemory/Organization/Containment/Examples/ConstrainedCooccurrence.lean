import CascadeMemory.Organization.Containment.Counterexamples

/-!
# Bounds under which separately realizable negations conflict

For four pairwise incomparable names on four points, with `a ⊆ b ∪ c` accepted, the negations of `a ⊆ b ∪ d` and of
`c ⊆ a ∪ b ∪ d` are each realizable and not together (`carrier_bound_fails`), although both one-member deciders
survive there (`exists_carrier_deciders`). With at most two points in each fibre, three negated inclusions among five
pairwise incomparable names conflict in the same way, whatever the carrier (`fibre_bound_fails`); there some realization
satisfies exactly the forced inclusions (`necessity_decider_fibre`) and none exactly the possible ones
(`possibility_decider_fibre_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Containment.Examples.ConstrainedCooccurrence

inductive N4 | a | b | c | d
  deriving DecidableEq

instance : Fintype N4 := ⟨{.a, .b, .c, .d}, by intro x; cases x <;> simp⟩

instance : PartialOrder N4 where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h _ := h

instance : DecidableRel (α := N4) (· ≤ ·) := fun x y => inferInstanceAs (Decidable (x = y))

open N4 in
theorem carrier_bound_fails :
    (∃ F : N4 → Set (Fin 4), Faithful F ∧ unionF F {a} ⊆ unionF F {b, c} ∧ ¬ unionF F {a} ⊆ unionF F {b, d}) ∧
    (∃ F : N4 → Set (Fin 4), Faithful F ∧ unionF F {a} ⊆ unionF F {b, c} ∧ ¬ unionF F {c} ⊆ unionF F {a, b, d}) ∧
    ¬ ∃ F : N4 → Set (Fin 4), Faithful F ∧ unionF F {a} ⊆ unionF F {b, c} ∧
      ¬ unionF F {a} ⊆ unionF F {b, d} ∧ ¬ unionF F {c} ⊆ unionF F {a, b, d} := by
  refine ⟨?_, ?_, ?_⟩
  · let X : N4 → Finset (Fin 4) := fun | a => {0, 1} | b => {1, 3} | c => {0, 2} | d => {2, 3}
    refine ⟨fun g => X g, fun g h => by rw [Finset.coe_subset]; revert g h; decide, ?_⟩
    simp only [Set.subset_def, mem_unionF, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, Finset.mem_coe]
    decide
  · let X : N4 → Finset (Fin 4) := fun | a => {1, 2} | b => {2, 3} | c => {0, 1} | d => {1, 3}
    refine ⟨fun g => X g, fun g h => by rw [Finset.coe_subset]; revert g h; decide, ?_⟩
    simp only [Set.subset_def, mem_unionF, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, Finset.mem_coe]
    decide
  · rintro ⟨F, hF, hT, h₁, h₂⟩
    have hs (g h : N4) (hgh : g ≠ h) : ∃ x ∈ F g, x ∉ F h := Set.not_subset.1 fun hs => hgh ((hF g h).2 hs)
    simp only [Set.subset_def, mem_unionF, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, not_forall, not_or] at hT h₁ h₂
    obtain ⟨x, hxa, hxb, hxd⟩ := h₁
    obtain ⟨y, hyc, hya, hyb, hyd⟩ := h₂
    obtain ⟨z, hza, hzc⟩ := hs a c (by decide)
    obtain ⟨w, hwb, hwa⟩ := hs b a (by decide)
    obtain ⟨v, hvd, hvb⟩ := hs d b (by decide)
    have hxc := (hT x hxa).resolve_left hxb
    have hzb := (hT z hza).resolve_right hzc
    have : [x, y, z, w, v].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> rintro rfl <;> contradiction
    simpa using this.length_le_card

open Counterexamples.JointUnderLaw N5

theorem fibre_bound_fails :
    (∀ g ∈ ({A, B, D} : Set N5), ∃ (U : Type) (F : N5 → Set U), Faithful F ∧ (∀ k, (F k).encard ≤ 2) ∧
      unionF F {T} ⊆ unionF F {A, B, D} ∧ ¬ unionF F {T} ⊆ unionF F ({A, B, D} \ {g})) ∧
    ¬ ∃ (U : Type) (F : N5 → Set U), (∀ k, (F k).encard ≤ 2) ∧ unionF F {T} ⊆ unionF F {A, B, D} ∧
      ∀ g ∈ ({A, B, D} : Set N5), ¬ unionF F {T} ⊆ unionF F ({A, B, D} \ {g}) := by
  constructor
  · intro g hg
    let X : N5 → Finset (Fin 6) := fun k =>
      if k = T then {0, 1} else if k = g then {0, 2} else if k = E then {5} else
        if k = A ∨ k = B ∧ g = A then {1, 3} else {4}
    refine ⟨Fin 6, fun k => X k, fun k h => ?_, fun k => ?_, ?_⟩
    · rw [Finset.coe_subset]; rcases hg with rfl | rfl | rfl <;> revert k h <;> decide
    · rw [Set.encard_coe_eq_coe_finsetCard]
      have : (X k).card ≤ 2 := by rcases hg with rfl | rfl | rfl <;> revert k <;> decide
      exact_mod_cast this
    · simp only [Set.subset_def, mem_unionF, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_diff,
        exists_eq_left, Finset.mem_coe]
      rcases hg with rfl | rfl | rfl <;> decide
  · rintro ⟨U, F, hc, hT, h⟩
    have hp (g : N5) (hg : g ∈ ({A, B, D} : Set N5)) :
        ∃ x ∈ F T, ∀ k ∈ ({A, B, D} : Set N5), x ∈ F k ↔ k = g := by
      obtain ⟨x, hx, hn⟩ := Set.not_subset.1 (h g hg)
      obtain ⟨k, hk, hxk⟩ := mem_unionF.1 (hT hx)
      have hn' : ∀ k ∈ ({A, B, D} : Set N5), x ∈ F k → k = g := fun k hk hxk =>
        by_contra fun hkg => hn (mem_unionF.2 ⟨k, ⟨hk, hkg⟩, hxk⟩)
      refine ⟨x, by simpa [mem_unionF] using hx, fun l hl => ⟨hn' l hl, ?_⟩⟩
      rintro rfl
      exact hn' k hk hxk ▸ hxk
    obtain ⟨a, ha, ha'⟩ := hp A (by simp)
    obtain ⟨b, hb, hb'⟩ := hp B (by simp)
    obtain ⟨d, hd, hd'⟩ := hp D (by simp)
    have hab : a ≠ b := by rintro rfl; simpa using (ha' B (by simp)).symm.trans (hb' B (by simp))
    have had : a ≠ d := by rintro rfl; simpa using (ha' D (by simp)).symm.trans (hd' D (by simp))
    have hbd : b ≠ d := by rintro rfl; simpa using (hb' D (by simp)).symm.trans (hd' D (by simp))
    have := (Set.encard_le_encard (s := {a, b, d}) (t := F T)
      (by rintro _ (rfl | rfl | rfl) <;> assumption)).trans (hc T)
    rw [Set.encard_eq_three.2 ⟨a, b, d, hab, had, hbd, rfl⟩] at this
    exact absurd this (by decide)

end Cascade.Organization.Containment.Examples.ConstrainedCooccurrence
