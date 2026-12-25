import CascadeMemory.Language.Definability.FiniteFamilies

/-!
# Rounds over finite parts of an infinite vocabulary

Over arbitrary domains and any signature, the polarized formulas in the variables `X`, with quantifiers from `W` and of
depth at most `n`, are carried from one assignment to another iff `n` directed rounds are possible over all finite sets
`F` of their literals and finite `B` inside `W` with variables in `X` (`carries_bounded_iff_rounds`), and without a
bound on the depth iff every number of rounds is (`carries_withinVars_iff_rounds`).

A subset of a finite family of interpretations with assignments is defined by such a formula of depth at most `n` iff
some finite `F` and `B` serve for all members and non-members at once: `n` rounds over them lead from no member to a
non-member (`definable_bounded_iff_rounds`).  Equivalently, each pair has its own `F` and `B`
(`definable_bounded_iff_forall_rounds`).  Without a bound on the depth, each pair has also its own number of rounds
(`definable_withinVars_iff_rounds`).
-/

set_option autoImplicit false

namespace Cascade.Language.BoundedRounds

open Dynamics.Bisimulation Definability

variable {σ : Signature} {E E' : Type} {X : Set ℕ} {W : Set (ℕ × σ.sort)} {P N : Set σ.rel} {n : ℕ}

section Pair

variable {I : Interp σ E} {J : Interp σ E'} {ρ : Assign E} {ρ' : Assign E'}

theorem carries_bounded_iff_rounds : Carries (Bounded X W n P N) I ρ J ρ' ↔
    ∀ F ⊆ litsWithin X P N, ∀ B ⊆ (X ×ˢ Set.univ) ∩ W, F.Finite → B.Finite →
      PositiveModal.Rounds F B (assignments I) (val I) (assignments J) (val J) n ρ ρ' := by
  constructor
  · exact fun h F hF B hB hf hb => (carries_over_iff_rounds hf hb).1 fun φ hφ =>
      h φ ⟨over_iff_mem_withinVars.1 (hφ.1.mono hF hB), hφ.2⟩
  · intro h φ hφ
    obtain ⟨F, hF, B, hB, hf, hb, ho⟩ := PositiveModal.Formula.exists_finite_over (over_iff_mem_withinVars.2 hφ.1)
    exact (carries_over_iff_rounds hf hb).2 (h F hF B hB hf hb) φ ⟨ho, hφ.2⟩

theorem carries_withinVars_iff_rounds : Carries (WithinVars X W P N) I ρ J ρ' ↔
    ∀ n, ∀ F ⊆ litsWithin X P N, ∀ B ⊆ (X ×ˢ Set.univ) ∩ W, F.Finite → B.Finite →
      PositiveModal.Rounds F B (assignments I) (val I) (assignments J) (val J) n ρ ρ' := by
  simp only [carries_withinVars_iff_forall, carries_bounded_iff_rounds]

end Pair

/-! ## Definability on a finite family -/

variable {K : Type} [Finite K] {D : K → Type} {M : ∀ k, Interp σ (D k)} {ρ : ∀ k, Assign (D k)}

theorem definable_bounded_iff_forall_rounds (S : Set K) :
    (∃ φ ∈ Bounded X W n P N, ∀ k, sat (M k) (ρ k) φ ↔ k ∈ S) ↔
      ∀ k ∈ S, ∀ l ∉ S, ∃ F ⊆ litsWithin X P N, ∃ B ⊆ (X ×ˢ Set.univ) ∩ W, F.Finite ∧ B.Finite ∧
        ¬ PositiveModal.Rounds F B (assignments (M k)) (val (M k)) (assignments (M l)) (val (M l)) n (ρ k) (ρ l) := by
  rw [definable_iff_upClosed latticeClosed_bounded]
  refine forall₂_congr fun k _ => forall_congr' fun l => ?_
  rw [carries_bounded_iff_rounds, ← not_imp_not]
  push Not
  rfl

theorem definable_withinVars_iff_rounds (S : Set K) :
    (∃ φ ∈ WithinVars X W P N, ∀ k, sat (M k) (ρ k) φ ↔ k ∈ S) ↔
      ∀ k ∈ S, ∀ l ∉ S, ∃ n, ∃ F ⊆ litsWithin X P N, ∃ B ⊆ (X ×ˢ Set.univ) ∩ W, F.Finite ∧ B.Finite ∧
        ¬ PositiveModal.Rounds F B (assignments (M k)) (val (M k)) (assignments (M l)) (val (M l)) n (ρ k) (ρ l) := by
  rw [definable_iff_upClosed latticeClosed_withinVars]
  refine forall₂_congr fun k _ => forall_congr' fun l => ?_
  rw [carries_withinVars_iff_rounds, ← not_imp_not]
  push Not
  rfl

theorem definable_bounded_iff_rounds (S : Set K) :
    (∃ φ ∈ Bounded X W n P N, ∀ k, sat (M k) (ρ k) φ ↔ k ∈ S) ↔
      ∃ F ⊆ litsWithin X P N, ∃ B ⊆ (X ×ˢ Set.univ) ∩ W, F.Finite ∧ B.Finite ∧ ∀ k ∈ S, ∀ l ∉ S,
        ¬ PositiveModal.Rounds F B (assignments (M k)) (val (M k)) (assignments (M l)) (val (M l)) n (ρ k) (ρ l) := by
  constructor
  · rintro ⟨φ, hφ, h⟩
    obtain ⟨F, hF, B, hB, hf, hb, ho⟩ := PositiveModal.Formula.exists_finite_over (over_iff_mem_withinVars.2 hφ.1)
    exact ⟨F, hF, B, hB, hf, hb, fun k hk l hl hr =>
      hl ((h l).1 ((carries_over_iff_rounds hf hb).2 hr φ ⟨ho, hφ.2⟩ ((h k).2 hk)))⟩
  · rintro ⟨F, hF, B, hB, hf, hb, h⟩
    exact (definable_bounded_iff_forall_rounds S).2 fun k hk l hl => ⟨F, hF, B, hB, hf, hb, h k hk l hl⟩

end Cascade.Language.BoundedRounds
