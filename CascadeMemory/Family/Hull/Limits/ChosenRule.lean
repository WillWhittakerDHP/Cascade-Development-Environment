import CascadeMemory.Family.Hull.ResponseSets

/-!
# The hull's withdrawal rule and what the hull determines

`HullDecides` asks that one rule decide every withdrawal: the exclusion survives exactly when no premise common to
all supports is withdrawn.
Over a nonempty premise type, if it holds of a finite catalogue, every finite catalogue with the same hull of
supports agrees with that one on every withdrawal (`agree_of_hullDecides`).  The converse fails: on two premises equal
hulls always give agreement (`agree_of_hull_eq_two`), and the rule fails there for two alternative supports
(`alternatives_not_hullDecides`). On four premises equal hulls no longer give agreement
(`Cascade.Withdrawal.Survival.Realize.hull_forgets`).
-/

set_option autoImplicit false

namespace Cascade.Family.Hull.Limits.ChosenRule
open Cascade.Support ResponseSets

variable {M A M' A' P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}
  {base' : Set M'} {prem' : P → M' → Prop} {q' : M' → A'} {X' : Set A'}

theorem agree_of_hullDecides [DecidableEq P] [Nonempty P] {C C' : Finset P} (h : HullDecides base prem q X ↑C)
    (he : hull (supportFam base prem q X ↑C) = hull (supportFam base' prem' q' X' ↑C')) (Y : Set P) :
    Excludes base prem q X (↑C \ Y) ↔ Excludes base' prem' q' X' (↑C' \ Y) := by
  have hu := (hullDecides_iff_unique C).1 h
  obtain ⟨S, hS⟩ := (supportFam_singleton_iff _).2 hu
  have hI : ⋂₀ supportFam base prem q X ↑C = ⋂₀ supportFam base' prem' q' X' ↑C' := congrArg Prod.fst he
  have hJ : ⋃₀ supportFam base prem q X ↑C = ⋃₀ supportFam base' prem' q' X' ↑C' := congrArg Prod.snd he
  refine withdrawals_agree_of_unique C C' hu ?_ hI Y
  rw [hS, Set.sInter_singleton] at hI
  rw [hS, Set.sUnion_singleton] at hJ
  have hall : ∀ T ∈ supportFam base' prem' q' X' ↑C', T = S := fun T hT =>
    (hJ ▸ Set.subset_sUnion_of_mem hT).antisymm (hI ▸ Set.sInter_subset_of_mem hT)
  rcases (supportFam base' prem' q' X' ↑C').eq_empty_or_nonempty with h0 | ⟨T, hT⟩
  · rw [h0] at hI hJ
    simp only [Set.sInter_empty, Set.sUnion_empty] at hI hJ
    exact absurd (hI.symm.trans hJ) Set.univ_nonempty.ne_empty
  · exact ⟨T, hT, fun T' hT' => (hall T' hT').trans (hall T hT).symm⟩

theorem eq_of_hull_eq_two {F G : Set (Set (Fin 2))} (hF : IsAntichain (· ⊆ ·) F) (hG : IsAntichain (· ⊆ ·) G)
    (he : hull F = hull G) : F = G := by
  have hall : ∀ p : Set (Fin 2) → Prop, (∀ S, p S) ↔ p ∅ ∧ p {0} ∧ p {1} ∧ p Set.univ := fun p => by
    refine ⟨fun h => ⟨h _, h _, h _, h _⟩, fun ⟨h0, h1, h2, h3⟩ S => ?_⟩
    by_cases hf : 0 ∈ S <;> by_cases ht : 1 ∈ S
    · rwa [show S = Set.univ by ext b; fin_cases b <;> simp [hf, ht]]
    · rwa [show S = {0} by ext b; fin_cases b <;> simp [hf, ht]]
    · rwa [show S = {1} by ext b; fin_cases b <;> simp [hf, ht]]
    · rwa [show S = ∅ by ext b; fin_cases b <;> simp [hf, ht]]
  have ha : ∀ {F : Set (Set (Fin 2))}, IsAntichain (· ⊆ ·) F →
      (∅ ∈ F → {0} ∉ F ∧ {1} ∉ F ∧ Set.univ ∉ F) ∧ (Set.univ ∈ F → {0} ∉ F ∧ {1} ∉ F) := fun h =>
    ⟨fun h0 => ⟨fun h1 => h h0 h1 (by simp) (by simp), fun h1 => h h0 h1 (by simp) (by simp),
      fun h1 => h h0 h1 Set.empty_ne_univ (by simp)⟩,
     fun h1 => ⟨fun h0 => h h0 h1 (fun e => by simpa using e.symm.subset (Set.mem_univ 1)) (Set.subset_univ _),
      fun h0 => h h0 h1 (fun e => by simpa using e.symm.subset (Set.mem_univ 0)) (Set.subset_univ _)⟩⟩
  have hI : ∀ b, (∀ S, S ∈ F → b ∈ S) ↔ ∀ S, S ∈ G → b ∈ S := Set.ext_iff.1 (congrArg Prod.fst he : ⋂₀ F = ⋂₀ G)
  have hJ : ∀ b, (∀ S, S ∈ F → b ∉ S) ↔ ∀ S, S ∈ G → b ∉ S := fun b => by
    have e : ⋃₀ F = ⋃₀ G := congrArg Prod.snd he
    simpa using not_congr (Set.ext_iff.1 e b)
  have := ha hF; have := ha hG
  have := hI 0; have := hI 1; have := hJ 0; have := hJ 1
  rw [Set.ext_iff, hall]
  simp only [hall, Set.mem_univ, Set.mem_empty_iff_false, Set.mem_singleton_iff, zero_ne_one, one_ne_zero] at *
  clear he hF hG hI hJ ha hall
  grind

theorem agree_of_hull_eq_two {prem : Fin 2 → M → Prop} {prem' : Fin 2 → M' → Prop} {C C' : Set (Fin 2)}
    (he : hull (supportFam base prem q X C) = hull (supportFam base' prem' q' X' C')) (Y : Set (Fin 2)) :
    Excludes base prem q X (C \ Y) ↔ Excludes base' prem' q' X' (C' \ Y) := by
  rw [Withdrawal.exclusion_survives_iff_finite C.toFinite, Withdrawal.exclusion_survives_iff_finite C'.toFinite]
  exact exists_congr fun S => and_congr_left fun _ =>
    Set.ext_iff.1 (eq_of_hull_eq_two (supportFam_antichain C) (supportFam_antichain C') he) S

end Cascade.Family.Hull.Limits.ChosenRule
